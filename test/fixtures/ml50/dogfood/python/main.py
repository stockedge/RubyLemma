import json
import re
import sys

from ml50_payment import decision


def main():
    rows = []
    for line in sys.stdin:
        match = re.fullmatch(r"([0-3]) (0|[1-9][0-9]{0,2})\n?", line)
        if not match or int(match[2]) > 751:
            return 2
        rows.append(decision(int(match[1]), int(match[2])))
    if not rows:
        return 2
    for row in rows:
        print(json.dumps(row))
    return 0


if __name__ == "__main__":
    sys.exit(main())
