"""PHP CLI and nikic PHP-Parser replay in a fresh Linux directory."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

PACKAGES = {
    "php-parser_5.7.0-2ubuntu1_all.deb":"c69c99f6c1e5052012ee2bfd8f26ea19aa09431985c6f929aa50f0d4ac75908d",
    "php8.5-cli_8.5.4-0ubuntu1.8_amd64.deb":"0d6f08ea6484ef4bf0e0b47cb7d3193738444423fa3adab3389923e079a01f50",
    "php8.5-common_8.5.4-0ubuntu1.8_amd64.deb":"d8e3366fde5b0fff202f266f11f741798d3c3b662d87bac7ab9be6f01c8a0971",
    "libargon2-1_0~20190702+dfsg-5_amd64.deb":"292eafc54c6cb528263d7f3600c5d6f3df7314440c13b1fa8ab7e0c7401f026a"
}


def execute(argv, stdin=""):
    p = subprocess.run(argv, input=stdin, capture_output=True, env=env, timeout=12, encoding="utf-8")
    if p.returncode or p.stderr:
        raise ValueError((p.returncode, p.stdout[:300], p.stderr[:300]))
    return p.stdout


def process(batch):
    for name,expected in PACKAGES.items():
        pkg = Path(batch["packages"])/name
        if hashlib.sha256(pkg.read_bytes()).hexdigest() != expected:
            raise ValueError(name)
        execute(["dpkg-deb","-x",str(pkg),str(work)])
    env["LD_LIBRARY_PATH"] = str(work/"usr/lib/x86_64-linux-gnu")
    php = [str(work/"usr/bin/php8.5"),"-n","-d","extension="+str(work/"usr/lib/php/20250925/tokenizer.so")]
    version = execute(php+["-r",'echo PHP_VERSION,"/",PHP_INT_SIZE;'])
    if version != "8.5.4/8":
        raise ValueError(version)
    answers = []
    for job in batch["jobs"]:
        source = work/"fee.php"
        source.write_text(job["program"],encoding="ascii")
        if job["mode"] == "parse":
            ast = execute(php+["tools/ml50_php_ast.php",str(work/"usr/share/php/PhpParser/autoload.php"),str(source)])
            answers.append(dict(ast=json.loads(ast),sha256=hashlib.sha256(ast.encode()).hexdigest()))
        else:
            lines = execute(php+["tools/ml50_php_driver.php",str(source),job["mode"]],
                            json.dumps(job["rows"])).splitlines()
            if len(lines) != len(job["rows"]):
                raise ValueError("wrong observation count")
            answers.append(lines)
    return dict(version=version,packages=PACKAGES,answers=answers)


if __name__ == "__main__":
    env = os.environ.copy()
    with tempfile.TemporaryDirectory(prefix="ml50-php-") as directory:
        work = Path(directory)
        print(json.dumps(process(json.load(sys.stdin))))
