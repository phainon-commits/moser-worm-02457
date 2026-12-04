"""Compare the publication geometry byte-for-value with the sealed Lean literals."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import re

LITERAL = re.compile(r"-?\d+(?:\s*/\s*\d+)?")


def verify(lean, exact):
    data = json.loads(exact.read_bytes())
    source = (lean / "SealDataBase.lean").read_text(encoding="utf-8-sig")

    def values(name):
        match = re.search(rf"^def {name} : [^\n]+? := (.+)$", source, re.MULTILINE)
        if match is None:
            raise ValueError(f"Lean literal declaration {name} is missing")
        return [Fraction(re.sub(r"\s+", "", token)) for token in LITERAL.findall(match[1])]

    points = [tuple(map(Fraction, row)) for row in data["vertices"]]
    walls = [tuple(Fraction(row[key]) for key in ("nx", "ny", "h")) for row in data["walls"]]
    area = Fraction(data["exact_area"])
    target = Fraction(data["target"])
    if not (len(points) == len(walls) == 6 and
            values("polygonVertices") == [v for row in points for v in row] and
            values("polygonNormals") == [v for row in walls for v in row[:2]] and
            values("polygonOffsets") == [row[2] for row in walls] and
            values("polygonArea") == [area] and target == Fraction("0.245697246103941")):
        raise ValueError("Paper geometry disagrees with the sealed Lean literals")
    doubled = sum(x * wy - y * wx for (x, y), (wx, wy) in
                  zip(points, points[1:] + points[:1]))
    decimal = data["decimal_area"]
    if not (Fraction(0) < doubled / 2 == area < target and
            abs(area - Fraction(decimal)) < Fraction(10) ** -(len(decimal.split(".")[1]))):
        raise ValueError("The shoelace area, strict target or displayed area disagrees")
    return data


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path)
    parser.add_argument("exact", type=Path)
    args = parser.parse_args()
    verify(args.lean, args.exact)
    print("Exact paper geometry matches the sealed Lean literals.")
