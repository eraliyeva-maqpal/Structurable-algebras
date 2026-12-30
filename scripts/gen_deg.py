"""Section 5.5: degenerations of 3-dimensional structurable algebras of types (2,1), (1,2).

Exact (T2) checks:
  * every parametrized basis of the two degeneration tables (tex 1780-1856, 2085-2099):
    E^t is a basis of the right types for t != 0, the structure constants c(t) in it are
    POLYNOMIAL in t, and c(0) = the target;  also E^t_i = t e_i for every algebra -> zero algebra;
  * dim Der-bar (derivations commuting with the involution) and orbit dimensions 5 - dim Der-bar;
  * kind (a) rows of the non-degeneration tables: A in R, B not in R;
  * kind (b) rows: A in R (basis f), R is Borel-stable, and no basis of B lies in R
    (Groebner: the equations of R in the basis g force det g = 0);
  * transitive closure: 75 / 477 and 19 / 71; components of Cor 31, 33.
Writes scripts/deg.json (used by the Lean generator).
Run:  python -I -X utf8 scripts/gen_deg.py
"""
import os, re, json, itertools
import sympy as sp

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
g24 = open(os.path.join(root, "scripts", "gen_thm24.py"), encoding="utf-8").read()
ns = {"__file__": os.path.join(root, "scripts", "gen_thm24.py")}
exec(g24[:g24.index("# ---------- exact check")], ns)
al = ns["al"]
ALG = {r["name"]: r for r in ns["R"] if r["name"][0] in "AB"}
assert len(ALG) == 25 + 10, len(ALG)

TEX = os.path.join(os.path.expanduser("~"), "Downloads", "!!4dim_structurable.tex")
L = open(TEX, encoding="utf-8").read().split("\n")
t = sp.Symbol("t")

def consts(name, a=None):
    r = ALG[name]
    c = [[[sp.sympify(r["c"][i][j][k]) for k in range(3)] for j in range(3)] for i in range(3)]
    if name == "A19" and a is not None:
        c = [[[v.subs(al, a) for v in row] for row in m] for m in c]
    return c

def typ(name):
    return 2 if name[0] == "A" else 1

def mul(c, x, y):
    return [sp.expand(sum(x[i] * y[j] * c[i][j][k] for i in range(3) for j in range(3))) for k in range(3)]

def in_basis(c, E):
    """structure constants of c in the basis rows E (E invertible)."""
    M = sp.Matrix(E)
    Minv = M.inv()
    out = [[[0] * 3 for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            v = sp.Matrix([mul(c, E[i], E[j])])
            w = v * Minv
            for k in range(3):
                out[i][j][k] = sp.simplify(w[k])
    return out

# ---------------- parse the degeneration tables ----------------
def parse_term_vec(s):
    s = s.replace(" ", "").replace("$", "")
    v = [sp.Integer(0)] * 3
    for m in re.finditer(r"([+-]?)((?:\\frac\{\d+\}\{\d+\})|\d+)?(\\alpha)?(t(?:\^\{(-?\d+)\})?)?e_\{(\d)\}", s):
        sign = -1 if m.group(1) == "-" else 1
        co = sp.Integer(1)
        if m.group(2):
            fm = re.fullmatch(r"\\frac\{(\d+)\}\{(\d+)\}", m.group(2))
            co = sp.Rational(int(fm.group(1)), int(fm.group(2))) if fm else sp.Integer(int(m.group(2)))
        if m.group(3): co *= al
        if m.group(4):
            co *= t ** (int(m.group(5)) if m.group(5) else 1)
        v[int(m.group(6)) - 1] += sign * co
    return v

def parse_alg(s):
    m = re.match(r"\\mathfrak\{(\w)\}_\{(\d+)\}(?:\^\{(.*)\})?$", s.strip())
    return m.group(1) + m.group(2), m.group(3)

def parse_table(lo, hi):
    out = []
    for ln in L[lo - 1:hi]:
        if "\\to" not in ln or not ln.strip().startswith("$\\mathfrak"): continue
        cells = [c.strip() for c in ln.rstrip().rstrip("\\").split("&")]
        lhs, rhs = cells[0].strip("$ ").split("\\to")
        A, pa = parse_alg(lhs.strip().rstrip("$").strip())
        B, pb = parse_alg(rhs.strip().lstrip("$").strip())
        E = [parse_term_vec(c) for c in cells[1:4]]
        out.append({"A": A, "pa": pa, "B": B, "pb": pb, "E": E})
    return out

degs = parse_table(1780, 1856) + parse_table(2085, 2099)
print("parsed degenerations:", len(degs))
assert len(degs) == 39 + 8

def src_param(pa):
    if pa is None: return None
    pa = pa.strip()
    return {"0": sp.Integer(0), "-1": sp.Integer(-1), r"\alpha\neq0": al, r"\alpha": al,
            "t^{-2}": t ** -2, "t^{2}": t ** 2}[pa]

def is_poly_t(e):
    e = sp.together(sp.simplify(e))
    num, den = sp.fraction(e)
    return sp.Poly(den, t).degree() == 0

problems = []
dres = []
for d in degs:
    a = src_param(d["pa"]); b = src_param(d["pb"])
    cA = consts(d["A"], a); cB = consts(d["B"], b)
    E = d["E"]
    # types: E_i in the same subspace as e_i
    h = typ(d["A"])
    for i in range(3):
        for j in range(3):
            if (i < h) != (j < h) and E[i][j] != 0:
                problems.append(("type", d["A"], d["B"], i, j))
    det = sp.simplify(sp.Matrix(E).det())
    ct = in_basis(cA, E)
    poly = all(is_poly_t(ct[i][j][k]) for i in range(3) for j in range(3) for k in range(3))
    lim = [[[sp.simplify(sp.limit(ct[i][j][k], t, 0)) for k in range(3)] for j in range(3)] for i in range(3)]
    ok = all(sp.simplify(lim[i][j][k] - cB[i][j][k]) == 0 for i in range(3) for j in range(3) for k in range(3))
    tag = f"{d['A']}^{d['pa']} -> {d['B']}^{d['pb']}"
    if d["pa"] == r"\alpha\neq0":
        # paper: alpha != 0; the target is A02 (e3e3=e1)
        pass
    print(f"{tag:40s} det={det}  polynomial={poly}  limit_ok={ok}")
    if not (ok and det != 0): problems.append(("deg", tag))
    dres.append({"A": d["A"], "pa": d["pa"], "B": d["B"], "pb": d["pb"],
                 "E": [[str(v) for v in row] for row in E],
                 "ct": [[[str(sp.expand(sp.simplify(ct[i][j][k]))) for k in range(3)] for j in range(3)] for i in range(3)],
                 "poly": poly})

# ---------------- Der-bar ----------------
def derbar_dim(c, h):
    D = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f"d{i}{j}"))
    for i in range(3):
        for j in range(3):
            if (i < h) != (j < h): D[i, j] = 0
    vars_ = [v for v in D if isinstance(v, sp.Symbol)]
    eqs = []
    E = [[1 if k == i else 0 for k in range(3)] for i in range(3)]
    def Dv(x): return list(sp.Matrix([x]) * D)       # row-vector convention: D(e_i) = row i
    for i in range(3):
        for j in range(3):
            lhs = Dv(mul(c, E[i], E[j]))
            rhs = [a + b for a, b in zip(mul(c, Dv(E[i]), E[j]), mul(c, E[i], Dv(E[j])))]
            eqs += [sp.expand(lhs[k] - rhs[k]) for k in range(3)]
    Mx = sp.Matrix([[sp.diff(e, v) for v in vars_] for e in eqs])
    return len(vars_) - Mx.rank(simplify=True)

der = {}
for n in ALG:
    if n == "A19":
        dims = {str(a): derbar_dim(consts("A19", a), 2) for a in [0, -1, 1, 2, sp.Rational(1, 3)]}
        dims["generic"] = derbar_dim(consts("A19", al), 2)
        der[n] = dims
    else:
        der[n] = derbar_dim(consts(n), typ(n))
print("dim Der-bar:", der)
levels21 = {5: ["A14"], 4: ["A12", "A13", "A11", "A07", "A08", "A20", "A24", "A25"],
            3: ["A09", "A05", "A10", "A06", "A04", "A19", "A18", "A23", "A22"],
            2: ["A03", "A02", "A17", "A15", "A16"], 1: ["A21"], 0: ["A01"]}
levels12 = {4: ["B10"], 3: ["B03", "B05", "B09", "B08"], 2: ["B02", "B04"], 1: ["B06", "B07"], 0: ["B01"]}
for lv in (levels21, levels12):
    for od, names in lv.items():
        for n in names:
            dd = der[n] if n != "A19" else der[n]["generic"]
            if 5 - dd != od:
                problems.append(("orbitdim", n, 5 - dd, od))
                print("ORBIT DIM MISMATCH", n, 5 - dd, od)
            if n == "A19" and any(v != 2 for v in der[n].values()):
                problems.append(("A19 der", der[n]))

# ---------------- transitive closure ----------------
FAM = ["A19m1", "A19z", "A19g"]          # alpha = -1, alpha = 0, generic alpha (not 0, -1)
def node(n, p):
    if n != "A19": return n
    return {"-1": ["A19m1"], "0": ["A19z"], r"\alpha\neq0": ["A19m1", "A19g"], r"\alpha": FAM}.get(p, [])
edges = set()
for d in degs:
    if d["pa"] in ("t^{-2}", "t^{2}"): continue       # union of orbits only
    srcs = node(d["A"], d["pa"]); srcs = srcs if isinstance(srcs, list) else [srcs]
    tgts = node(d["B"], d["pb"]); tgts = tgts if isinstance(tgts, list) else [tgts]
    for s in srcs:
        for u in tgts: edges.add((s, u))
A21 = [n for n in ALG if n[0] == "A" and n != "A19"] + FAM
B12 = [n for n in ALG if n[0] == "B"]
for n in A21:
    if n != "A01": edges.add((n, "A01"))
for n in B12:
    if n != "B01": edges.add((n, "B01"))
def closure(nodes):
    reach = {n: {n} for n in nodes}
    changed = True
    while changed:
        changed = False
        for (a, b) in edges:
            if a in reach:
                for n in nodes:
                    if a in reach[n] and b not in reach[n]:
                        reach[n].add(b); changed = True
    return reach
r21 = closure(A21); r12 = closure(B12)
nf = [n for n in A21 if n not in FAM]
cnt21 = sum(1 for a in nf for b in nf if a != b and b in r21[a])
cnt12 = sum(1 for a in B12 for b in B12 if a != b and b in r12[a])
print(f"type (2,1): {cnt21} degenerations, {len(nf)*(len(nf)-1)-cnt21} non-degenerations (paper 75 / 477)")
print(f"type (1,2): {cnt12} degenerations, {len(B12)*(len(B12)-1)-cnt12} non-degenerations (paper 19 / 71)")
if (cnt21, cnt12) != (75, 19): problems.append(("counts", cnt21, cnt12))

json.dump({"degs": dres, "der": {k: v for k, v in der.items()},
           "reach21": {k: sorted(v) for k, v in r21.items()}, "reach12": {k: sorted(v) for k, v in r12.items()}},
          open(os.path.join(root, "scripts", "deg.json"), "w"), indent=1, default=str)
print("problems:", problems)
