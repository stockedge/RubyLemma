"""Handwritten model of SQLite abs on signed 64-bit integer inputs."""
import json
import sys

request = json.load(sys.stdin)
if request["sql"] != "SELECT abs(?)":
    raise ValueError("unsupported query")
results = []
for value in request["inputs"]:
    if type(value) is not int or not -(1 << 63) <= value < (1 << 63):
        raise ValueError("not int64")
    number = -value if value < 0 else value
    results.append({"integer": number} if number < (1 << 63)
                   else {"error": "integer overflow", "code": 1})
print(json.dumps(dict(runtime=sys.version.split()[0], results=results)))
