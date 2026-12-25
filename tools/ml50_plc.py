"""Execute the restricted PLCopen graph and compare a five-scan trace."""
import hashlib
import itertools
from pathlib import Path
import subprocess
import sys
import urllib.request
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
NS = "{http://www.plcopen.org/xml/tc6_0201}"
SCHEMA = "https://raw.githubusercontent.com/beremiz/beremiz/b857b7f7552de165a3755022aac30c6624feb412/plcopen/tc6_xml_v201.xsd"
SCHEMA_HASH = "591b92ba65018a77c32ab9e606abf27bd810cb1f7761d972a85689531c51e20f"
FIXTURE_HASH = "56ee0b438463a24b4bf2a2948350efff162de9f6fcacfe0321779b267c50f10b"


def validate_schema(data):
    from lxml import etree
    with urllib.request.urlopen(SCHEMA, timeout=20) as response:
        schema = response.read()
    if hashlib.sha256(schema).hexdigest() != SCHEMA_HASH:
        raise ValueError("unexpected schema")
    parser = etree.XMLParser(resolve_entities=False, no_network=True)
    etree.XMLSchema(etree.fromstring(schema, parser)).assertValid(etree.fromstring(data, parser))


def parse(data):
    if hashlib.sha256(data).hexdigest() != FIXTURE_HASH:
        raise ValueError("outside the fixed ladder subset")
    root = ET.fromstring(data)
    graph = root.find(".//" + NS + "LD")
    nodes = []
    seen = set()
    for node in graph:
        key = int(node.attrib["localId"])
        kind = node.tag.removeprefix(NS)
        refs = tuple(int(c.attrib["refLocalId"]) for c in node.iter(NS+"connection"))
        if key in seen or not set(refs).issubset(seen):
            raise ValueError("duplicate or unresolved connection")
        seen.add(key)
        variable = node.findtext(NS+"variable")
        preset = node.findtext(NS+"expression")
        nodes.append((key, kind, refs, variable, node.get("negated") == "true", preset))
    return nodes


def evaluate(nodes):
    for case, sequence in enumerate(itertools.product(range(4), repeat=5)):
        env = {"Latched": False, "Granted": False}
        since = None
        for step, sample in enumerate(sequence):
            env.update(StartReq=bool(sample & 2), CancelReq=bool(sample & 1))
            wire = {}
            for key, kind, refs, name, invert, preset in nodes:
                if kind == "leftPowerRail":
                    wire[key] = True
                elif kind == "contact":
                    wire[key] = any(wire[r] for r in refs) and (env[name] != invert)
                elif kind == "coil":
                    env[name] = wire[key] = wire[refs[0]]
                elif kind == "inVariable":
                    wire[key] = int(preset[2:-2])
                elif kind == "block":
                    if not wire[refs[0]]:
                        since = None
                    elif since is None:
                        since = step
                    delay = wire[refs[1]]
                    elapsed = 0 if since is None else min(delay, (step - since)*10)
                    wire[key] = elapsed >= delay
                elif kind != "rightPowerRail":
                    raise ValueError("unknown element")
            yield f"{case} {step} {int(env['Latched'])} {elapsed} {int(env['Granted'])}"


def check(rows, expected):
    if len(rows) != 5120 or len(expected) != 5120:
        raise ValueError("incomplete trace")
    for i, (row, want) in enumerate(zip(rows, expected)):
        if row != want:
            raise ValueError(f"row {i} expected {want} observed {row}")


def main(data, driver, args):
    nodes = parse(data)
    expected = list(evaluate(nodes))
    result = subprocess.run(["lake","env","lean","--stdin"], cwd=ROOT, input=driver,
                            encoding="utf-8", capture_output=True, timeout=90, check=True)
    check(result.stdout.splitlines(), expected)
    print("model", len(expected), hashlib.sha256("\n".join(expected).encode()).hexdigest())
    if args == ["--schema"]:
        validate_schema(data)
        print("schema", SCHEMA_HASH)
    elif len(args) == 1 and args[0] != "--model":
        check(Path(args[0]).read_text(encoding="utf-8").splitlines(), expected)
        print("Trace contents match. Simulator provenance requires separate review.")
    elif args != ["--model"]:
        raise ValueError("use --model, --schema or a simulator trace path")


if __name__ == "__main__":
    main((ROOT/"test/fixtures/ml50/plc156/permit.xml").read_text(encoding="utf-8").encode(),
         (ROOT/"tools/ml50_plc.lean.in").read_text(encoding="utf-8"), sys.argv[1:])
