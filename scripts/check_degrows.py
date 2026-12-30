"""Check that the structure constants `Deg.X K` (Section5DegRows.lean) coincide with the tables
`Paper3.X_spec` of Theorem 24 (Section5Rows.lean), for the rows of types (2,1) and (1,2)."""
import os, re
from fractions import Fraction as Fr

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
rows = open(os.path.join(root, "Structurable", "Section5Rows.lean"), encoding="utf-8").read()
deg = open(os.path.join(root, "Structurable", "Section5DegRows.lean"), encoding="utf-8").read()

spec = {}
for m in re.finditer(r"def (\w+)_spec : Spec3 := ⟨(\d+), (\d+), \[(.*?)\]⟩", rows, re.S):
    D = int(m.group(3))
    c = {}
    for t in re.findall(r"\(([-\d, ]+)\)", m.group(4)):
        i, j, k, a = (int(v) for v in t.split(","))
        c[(i - 1, j - 1, k - 1)] = c.get((i - 1, j - 1, k - 1), 0) + Fr(a, D)
    spec[m.group(1)] = (int(m.group(2)), c)

def split_top(s):
    out, depth, cur = [], 0, ""
    for ch in s:
        if ch == "[": depth += 1
        if ch == "]": depth -= 1
        if ch == "," and depth == 0:
            out.append(cur); cur = ""
        else:
            cur += ch
    out.append(cur)
    return [x.strip() for x in out]

def parse(t):
    t = t.strip()
    if t.startswith("!["):
        return [parse(x) for x in split_top(t[2:-1])]
    t = t.replace("(", "").replace(")", "").replace(": K", "").strip()
    return Fr(t) if "/" not in t else Fr(*map(int, t.split("/")))

bad = []
for m in re.finditer(r"^def (\w+) : SC K := (.*)$", deg, re.M):
    n = m.group(1)
    if n not in spec: continue
    v = parse(m.group(2))
    c = spec[n][1]
    for i in range(3):
        for j in range(3):
            for k in range(3):
                if v[i][j][k] != c.get((i, j, k), 0):
                    bad.append((n, i, j, k, v[i][j][k], c.get((i, j, k), 0)))
    print(n, "ok" if not any(b[0] == n for b in bad) else "DIFF")
print("differences:", bad[:10])
