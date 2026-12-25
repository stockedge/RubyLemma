"""Validate the pinned Linux release archives and Quint's actual Lean checkout."""
import argparse
import hashlib
import io
import json
import os
import subprocess
import tarfile
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
QUINT = ROOT / "tools/quint/node_modules/@informalsystems/quint"
EMBEDDING = QUINT / "dist/src/lean"
REV = "57447722e7f25f06c75cff8735d10d41697afc14"
TREE = "56320adc1dba0dab20782c4f42b2f5039c1866a9"
VERSION = "leanprover/lean4:v4.35.0"
MANIFEST = "162da0fef8411374e62a584ff76f7e29a51bec8a152324daa6f44dc3aebf76ba"
# Quint 0.35.0 npm archive, verified against package-lock.json SHA-512.
# Sorted package-relative path, NUL, then raw SHA-256 of each file.
EMBEDDING_DIGEST = "291c1a2a92492a310d4574262bb7b5fe37c99efc809965f5bc47da0d0ed0f24b"
ARCHIVES = {
    "elan": ("https://github.com/leanprover/elan/releases/download/v4.2.4/elan-x86_64-unknown-linux-gnu.tar.gz",
             "42b94d4244e8353142c456ec0e4ca6528fd898a6c604d4059f494e706e431f63"),
    "veil": (f"https://codeload.github.com/verse-lab/veil/tar.gz/{REV}",
             "fa60bae3615bc3abbc207217f9b9417f62ff9d5ce6f8d478edd3fe0cbcd20910"),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify_embedding():
    override = os.environ.get("QUINT_LEAN_DIR")
    require(not override or Path(override).resolve() == EMBEDDING.resolve(),
            "QUINT_LEAN_DIR differs from verified sources")
    files = [QUINT / "dist/src/veil.js"]
    files.extend(p for p in EMBEDDING.rglob("*") if p.is_file())
    digest = hashlib.sha256()
    for path in sorted(files, key=lambda p: p.relative_to(QUINT).as_posix()):
        digest.update(path.relative_to(QUINT).as_posix().encode() + b"\0")
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    require(digest.hexdigest() == EMBEDDING_DIGEST, "Quint installer or Lean embedding drift")


def workspace():
    verify_embedding()
    require((ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.36.0", "root Lean drift")
    require((EMBEDDING / "lean-toolchain").read_text().strip() == VERSION, "embedding Lean drift")
    manifest = (EMBEDDING / "lake-manifest.json").read_bytes()
    require(hashlib.sha256(manifest).hexdigest() == MANIFEST, "embedding dependency drift")
    veil = [p for p in json.loads(manifest)["packages"] if p["name"] == "veil"]
    require(len(veil) == 1 and veil[0]["rev"] == REV and
            veil[0]["url"] == "https://github.com/verse-lab/veil", "Veil revision drift")
    installer = (QUINT / "dist/src/veil.js").read_text(encoding="utf-8")
    require("const ELAN_VERSION = 'v4.2.4'" in installer and ARCHIVES["elan"][1] in installer,
            "elan pin differs from Quint")
    key = hashlib.sha256()
    for name in ["lakefile.lean", "lean-toolchain", "lake-manifest.json"]:
        key.update(name.encode())
        key.update((EMBEDDING / name).read_bytes())
    return "workspace-" + key.hexdigest()[:16]


def verify_archives(cache, tmp):
    for name, (url, expected) in ARCHIVES.items():
        archive = (cache or tmp) / (name + ".tar.gz")
        if cache is None:
            subprocess.run(["curl", "-fsSL", "--max-time", "120", "--retry", "2", url, "-o", str(archive)],
                           check=True)
        data = archive.read_bytes()
        require(hashlib.sha256(data).hexdigest() == expected, f"{name} digest mismatch")
        dest = tmp / name
        with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as package:
            package.extractall(dest, filter="data")
    require((tmp / "elan/elan-init").is_file(), "missing elan-init")
    src = tmp / "veil" / ("veil-" + REV)
    require((src / "lakefile.lean").is_file() and (src / "lean-toolchain").read_text().strip() == VERSION,
            "unexpected Veil archive layout")


def verify_checkout(path):
    files = ["lakefile.lean", "lean-toolchain", "lake-manifest.json", "Quint.lean"]
    files.extend(sorted(p.relative_to(EMBEDDING).as_posix() for p in (EMBEDDING / "Quint").glob("*.lean")))
    extras = {p.relative_to(path).as_posix() for p in (path / "Quint").rglob("*.lean")} - set(files)
    require(not extras, f"unexpected Quint modules: {sorted(extras)}")
    marker = hashlib.sha256()
    for name in files:
        data = (EMBEDDING / name).read_bytes()
        require((path / name).read_bytes() == data, "workspace drift: " + name)
        marker.update(name.encode())
        marker.update(data)
    require((path / ".quint-built").read_text() == marker.hexdigest()[:16], "Quint build marker drift")
    repo = path / ".lake/packages/veil"
    for ref, expected in [("HEAD", REV), ("HEAD^{tree}", TREE)]:
        actual = subprocess.check_output(["git", "rev-parse", ref], cwd=repo, text=True).strip()
        require(actual == expected, "unexpected Veil checkout: " + ref)
    subprocess.run(["git", "diff", "--quiet", "HEAD", "--"], cwd=repo, check=True)
    require(not subprocess.check_output(["git", "ls-files", "--others", "--exclude-standard"], cwd=repo),
            "untracked files in Veil source")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--archives", type=Path, help="read previously downloaded archives")
    parser.add_argument("--installed", action="store_true", help="require the completed Quint workspace")
    args = parser.parse_args()
    name = workspace()
    if not args.installed:
        with tempfile.TemporaryDirectory() as directory:
            verify_archives(args.archives, Path(directory))
    if args.installed or "QUINT_HOME" in os.environ:
        path = Path(os.environ["QUINT_HOME"]) / "veil" / name
        if args.installed or path.exists():
            verify_checkout(path)
    print(json.dumps({"workspace": name, "lean": VERSION, "veil": REV,
                      "stage": "installed" if args.installed else "archives"}))
