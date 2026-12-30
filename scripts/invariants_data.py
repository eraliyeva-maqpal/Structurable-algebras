"""Exact computation of isomorphism invariants of the algebras of Theorem 7, to find, for
Theorem 16 (non-isomorphism), invariants that separate every pair of algebras of one type.

Run:  python -I scripts/invariants.py
Reads the tables from Structurable/Section2Data.lean.  A14^alpha is added with alpha symbolic.
"""
import re, sys, os, itertools
import sympy as sp

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
src = open(os.path.join(root, "Structurable", "Section2Data.lean"), encoding="utf-8").read()
specs = {}
for m in re.finditer(r"def (\w+) : Spec := ⟨(\d+), (\d+), \[(.*?)\]⟩", src, re.S):
    name, h, D, body = m.group(1), int(m.group(2)), int(m.group(3)), m.group(4)
    prods = [tuple(int(v) for v in t.split(",")) for t in re.findall(r"\(([-\d, ]+)\)", body)]
    specs[name] = (h, sp.Rational(1, D), prods)

al = sp.Symbol("alpha")

def table(h, scale, prods):
    c = [[[sp.Integer(0)] * 4 for _ in range(4)] for _ in range(4)]
    for i in range(4):
        c[0][i][i] = 1; c[i][0][i] = 1
    for (i, j, k, a) in prods:
        c[i - 1][j - 1][k - 1] += a * scale
    s = [1 if i < h else -1 for i in range(4)]
    return c, s

T = {n: (v[0],) + table(*v) for n, v in specs.items()}
c14 = [[[sp.Integer(0)] * 4 for _ in range(4)] for _ in range(4)]
for i in range(4):
    c14[0][i][i] = 1; c14[i][0][i] = 1
c14[2][2][1] = 1; c14[2][3][1] = 1; c14[3][2][1] = -1; c14[3][3][1] = al
T["A14"] = (3, c14, [1, 1, 1, -1])

def mul(c, x, y):
    return [sp.expand(sum(x[i] * y[j] * c[i][j][k] for i in range(4) for j in range(4))) for k in range(4)]
def E(i): v = [0] * 4; v[i] = 1; return v
def rank(vs):
    vs = [v for v in vs if any(t != 0 for t in v)]
    return sp.Matrix(vs).rank(simplify=True) if vs else 0

