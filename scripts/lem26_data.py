"""Lemma 26 data (T2): bases of Der-bar for all algebras of types (2,1), (1,2), and separating
identities for the pairs with equal dim Der-bar (non-isomorphism).
Run:  python -I -X utf8 scripts/lem26_data.py   -> scripts/lem26.json
"""
import os, json, itertools
import sympy as sp

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
src = open(os.path.join(root, "scripts", "gen_deg.py"), encoding="utf-8").read()
ns = {"__file__": os.path.join(root, "scripts", "gen_deg.py")}
exec(src[:src.index("# ---------------- parse")], ns)
consts, mul, al, ALG = ns["consts"], ns["mul"], ns["al"], ns["ALG"]
deg = json.load(open(os.path.join(root, "scripts", "deg.json")))

def blockpos(h):
    return [(i, j) for i in range(3) for j in range(3) if (i < h) == (j < h)]

def der_eqs(c, D):
    """derEq c D (row convention, as in Section5Lem26.lean)."""
    return [sp.expand(sum(c[i][j][m] * D[m][k] for m in range(3)) - sum(D[i][a] * c[a][j][k] for a in range(3))
                      - sum(D[j][b] * c[i][b][k] for b in range(3)))
            for i in range(3) for j in range(3) for k in range(3)]

def der_basis(c, h):
    pos = blockpos(h)
    xs = sp.symbols(f"d0:{len(pos)}")
    D = [[0] * 3 for _ in range(3)]
    for (p, x) in zip(pos, xs): D[p[0]][p[1]] = x
    eqs = der_eqs(c, D)
    M = sp.Matrix([[sp.diff(e, x) for x in xs] for e in eqs])
    rref, piv = M.rref()
    free = [k for k in range(len(xs)) if k not in piv]
    basis = []
    for f in free:
        v = [0] * len(xs); v[f] = 1
        for r, pc in enumerate(piv):
            v[pc] = sp.simplify(-rref[r, f])
        basis.append([[0] * 3 for _ in range(3)])
        for (p, val) in zip(pos, v): basis[-1][p[0]][p[1]] = sp.simplify(val)
    return basis, [pos[f] for f in free], M

out = {"der": {}}
names = sorted(ALG)
for n in names:
    h = 2 if n[0] == "A" else 1
    c = consts(n, al)
    B, pivs, M = der_basis(c, h)
    # for the family: the rank must not drop for special alpha
    if n == "A19":
        for a0 in [0, -1, 1, 2, sp.Rational(1, 3)]:
            Ma = M.subs(al, a0)
            assert Ma.rank() == M.rank(), a0
        assert all(not sp.sympify(v).free_symbols or all(sp.denom(sp.together(v)).free_symbols == set() for _ in [0])
                   for D in B for row in D for v in row)
    assert len(B) == (deg["der"][n]["generic"] if isinstance(deg["der"][n], dict) else deg["der"][n]), n
    out["der"][n] = {"basis": [[[str(v) for v in row] for row in D] for D in B], "pivots": pivs}
    print(n, len(B), pivs)
json.dump(out, open(os.path.join(root, "scripts", "lem26.json"), "w"), indent=0)

print("A19 basis:", out["der"]["A19"])
# ---------------- separating identities ----------------
def e(i): return [1 if k == i else 0 for k in range(3)]
IDS = {  # name: (kinds, term-function)
    "zeroHH": ("HH", lambda P, x: P(x[0], x[1])), "zeroSS": ("SS", lambda P, x: P(x[0], x[1])),
    "zeroHS": ("HS", lambda P, x: P(x[0], x[1])), "zeroSH": ("SH", lambda P, x: P(x[0], x[1])),
    "zeroSV": ("SV", lambda P, x: P(x[0], x[1])), "zeroVS": ("VS", lambda P, x: P(x[0], x[1])),
    "zeroHV": ("HV", lambda P, x: P(x[0], x[1])), "zeroVH": ("VH", lambda P, x: P(x[0], x[1])),
    "commH": ("HH", lambda P, x: [a - b for a, b in zip(P(x[0], x[1]), P(x[1], x[0]))]),
    "commHS": ("HS", lambda P, x: [a - b for a, b in zip(P(x[0], x[1]), P(x[1], x[0]))]),
    "antiHS": ("HS", lambda P, x: [a + b for a, b in zip(P(x[0], x[1]), P(x[1], x[0]))]),
    "commSS": ("SS", lambda P, x: [a - b for a, b in zip(P(x[0], x[1]), P(x[1], x[0]))]),
    "commV": ("VV", lambda P, x: [a - b for a, b in zip(P(x[0], x[1]), P(x[1], x[0]))]),
    "antiV": ("VV", lambda P, x: [a + b for a, b in zip(P(x[0], x[1]), P(x[1], x[0]))]),
    "assocH": ("HHH", lambda P, x: [a - b for a, b in zip(P(P(x[0], x[1]), x[2]), P(x[0], P(x[1], x[2])))]),
    "assocV": ("VVV", lambda P, x: [a - b for a, b in zip(P(P(x[0], x[1]), x[2]), P(x[0], P(x[1], x[2])))]),
    "zeroL3": ("VVV", lambda P, x: P(P(x[0], x[1]), x[2])),
    "zeroR3": ("VVV", lambda P, x: P(x[0], P(x[1], x[2]))),
    "zeroLH3": ("HHH", lambda P, x: P(P(x[0], x[1]), x[2])),
}
def kind_idx(k, h): return {"H": list(range(h)), "S": list(range(h, 3)), "V": [0, 1, 2]}[k]
def vals(idn, c, h):
    kinds, f = IDS[idn]
    P = lambda a, b: mul(c, a, b)
    res = []
    for combo in itertools.product(*[kind_idx(k, h) for k in kinds]):
        v = f(P, [e(i) for i in combo])
        for m in range(3): res.append((combo, m, sp.expand(v[m])))
    return res
fam = {"A19m1": -1, "A19z": 0, "A19g": al}
def cst(n): return consts("A19", fam[n]) if n in fam else consts(n, al)
def holds(idn, n):   # for A19g: identically in alpha
    h = 2 if n[0] == "A" else 1
    return all(v == 0 for _, _, v in vals(idn, cst(n), h))
def witness(idn, n):  # a basis witness with value a nonzero constant (or alpha-polynomial for A19g)
    h = 2 if n[0] == "A" else 1
    for combo, m, v in vals(idn, cst(n), h):
        if v != 0 and not v.free_symbols: return (combo, m, None)
    for combo, m, v in vals(idn, cst(n), h):
        if v != 0: return (combo, m, str(v))
    return None
D = lambda n: 2 if n in fam else (deg["der"][n] if not isinstance(deg["der"][n], dict) else deg["der"][n]["generic"])
sep = {}
missing = []
for key in ("reach21", "reach12"):
    r = deg[key]
    for a in r:
        for b in r:
            if a == b or b in r[a] or D(a) != D(b): continue
            if (a in fam and b in fam): continue
            found = None
            for idn in IDS:
                if holds(idn, a) and not holds(idn, b): found = (idn, a, b, witness(idn, b)); break
                if holds(idn, b) and not holds(idn, a): found = (idn, b, a, witness(idn, a)); break
            if found: sep[f"{a}|{b}"] = found
            else: missing.append((a, b))
print("separated:", len(sep), "missing:", missing)
print(sorted({v[0] for v in sep.values()}))
print([ (k, v) for k, v in sep.items() if v[3] and v[3][2]])
out["sep"] = sep
json.dump(out, open(os.path.join(root, "scripts", "lem26.json"), "w"), indent=0)
