import re, sys
from fractions import Fraction as Fr

tex = open(sys.argv[1], encoding="utf-8").read().splitlines()
lean = open(sys.argv[2], encoding="utf-8").read()

# --- parse the paper's table (lines 360..454 of the .tex) ---
paper = {}
cur = None
for line in tex[359:454]:
    m = re.match(r"\s*\$\{\\rm ([JABS])\}_\{(\d+)\}(\^\{\\alpha\})?\$", line)
    if m:
        cur = "%s%02d" % (m.group(1), int(m.group(2)))
        if m.group(3): cur = None  # A14^alpha handled separately
        else: paper[cur] = {}
    if cur is None: continue
    for i, j, rhs in re.findall(r"\$e_\{(\d)\}e_\{(\d)\}=([^$]*)\$", line):
        terms = {}
        for sign, coef, k in re.findall(r"([+-]?)\s*((?:\\tfrac\{\d+\}\{\d+\})|\d*)\s*e_\{(\d)\}", rhs):
            c = Fr(1)
            if coef.startswith("\\tfrac"):
                a, b = re.findall(r"\d+", coef); c = Fr(int(a), int(b))
            elif coef: c = Fr(int(coef))
            if sign == "-": c = -c
            terms[int(k)] = terms.get(int(k), 0) + c
        for k, c in terms.items():
            paper[cur][(int(i), int(j), k)] = c

# --- parse the Lean data ---
leandata = {}
for name, h, D, body in re.findall(r"def (\w\d\d) : Spec := ⟨(\d), (\d+), \[(.*?)\]⟩", lean, re.S):
    d = {}
    for i, j, k, a in re.findall(r"\((\d),(\d),(\d),(-?\d+)\)", body):
        d[(int(i), int(j), int(k))] = Fr(int(a), int(D))
    leandata[name] = (int(h), d)

htype = {"J": 4, "A": 3, "B": 2, "S": 1}
ok = 0
for name in sorted(set(paper) | set(leandata)):
    if name not in paper or name not in leandata:
        print("MISSING", name, name in paper, name in leandata); continue
    h, d = leandata[name]
    if d != paper[name] or h != htype[name[0]]:
        print("DIFF", name, "paper", paper[name], "lean", d, "h", h)
    else:
        ok += 1
print("rows equal:", ok, "of", len(paper), "paper rows /", len(leandata), "lean rows")
