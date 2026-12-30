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

def inv(name):
    h, c, s = T[name]
    H = [E(i) for i in range(h)]; S = [E(i) for i in range(h, 4)]
    A = [E(i) for i in range(4)]
    P = lambda X, Y: [mul(c, x, y) for x in X for y in Y]
    com = all(mul(c, x, y) == mul(c, y, x) for x in A for y in A)
    ass = all(sp.expand(sum(0 for _ in [0])) == 0 and
              [sp.expand(a - b) for a, b in zip(mul(c, mul(c, x, y), z), mul(c, x, mul(c, y, z)))] == [0] * 4
              for x in A for y in A for z in A)
    HHH = all(all(v[k] == 0 for k in range(h, 4)) for v in P(H, H))
    comm = [[sp.expand(a - b) for a, b in zip(mul(c, x, y), mul(c, y, x))] for x in A for y in A]
    jord = [[sp.expand(a + b) for a, b in zip(mul(c, x, y), mul(c, y, x))] for x in H for y in H]
    asc = [[sp.expand(a - b) for a, b in zip(mul(c, mul(c, x, y), z), mul(c, x, mul(c, y, z)))]
           for x in A for y in A for z in A]
    # derivations: unknown matrix d (D e_j = sum_i d[i][j] e_i)
    d = sp.Matrix(4, 4, lambda i, j: sp.Symbol("d%d%d" % (i, j)))
    Dv = lambda v: list(d * sp.Matrix(v))
    eqs = []
    for x in A:
        for y in A:
            lhs = Dv(mul(c, x, y)); r1 = mul(c, Dv(x), y); r2 = mul(c, x, Dv(y))
            eqs += [sp.expand(a - b - e) for a, b, e in zip(lhs, r1, r2)]
    syms = list(d)
    M = sp.Matrix([[sp.diff(q, v) for v in syms] for q in eqs])
    der = 16 - M.rank(simplify=True)
    eqb = eqs + [d[i, j] for i in range(4) for j in range(4) if s[i] != s[j]]
    Mb = sp.Matrix([[sp.diff(q, v) for v in syms] for q in eqb])
    derb = 16 - Mb.rank(simplify=True)
    sq0 = all(v == [0] * 4 for v in [[sp.expand(a + b) for a, b in zip(mul(c, x, y), mul(c, y, x))] for x in S for y in S])
    return dict(der=der, derb=derb, com=com, ass=ass, HH=HHH, sq0=sq0,
                dHH=rank(P(H, H)), dSS=rank(P(S, S)), dHS=rank(P(H, S)), dSH=rank(P(S, H)),
                dComm=rank(comm), dJ=rank(jord), dAs=rank(asc))

res = {}
for n in sorted(T):
    res[n] = inv(n)
    print(n, res[n], flush=True)

def group(prefix):
    return [n for n in sorted(T) if n[0] == prefix]
keys0 = ["der", "derb", "com"]
print()
for g in "JABS":
    names = group(g)
    for keys in [keys0, ["der", "derb", "com", "ass", "HH", "sq0"], list(res[names[0]].keys())]:
        unsep = [(a, b) for a, b in itertools.combinations(names, 2)
                 if all(res[a][k] == res[b][k] for k in keys)]
        print(g, keys, "unseparated:", unsep)
