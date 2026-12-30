"""Section 5.5: the primary non-degenerations (T2).

Kind (a) (G-stable sets of Lemma 28, identities):  A in R, B not in R.
Kind (b) (Borel-stable sets, Lemma 27):  A in R in the basis f; R is stable under the Borel
subgroup; no basis of B (any g in G) puts B into R -- Groebner: eqs(R)(g) + (1 - z det g) = <1>.
Also: every non-degeneration of the paper follows from the listed ones, Lemma 26 (dim Der-bar)
and transitivity.
Run:  python -I -X utf8 scripts/gen_nondeg.py
"""
import os, json, itertools
import sympy as sp

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
src = open(os.path.join(root, "scripts", "gen_deg.py"), encoding="utf-8").read()
ns = {"__file__": os.path.join(root, "scripts", "gen_deg.py")}
exec(src[:src.index("# ---------------- parse")], ns)
consts, mul, al = ns["consts"], ns["mul"], ns["al"]
deg = json.load(open(os.path.join(root, "scripts", "deg.json")))

C = {(i, j, k): sp.Symbol(f"c{i+1}{j+1}_{k+1}") for i in range(3) for j in range(3) for k in range(3)}
def c_(s):   # 'c12_3' style from paper c_{12}^3
    return C[(int(s[0]) - 1, int(s[1]) - 1, int(s[2]) - 1)]

def ev(eqs, c):
    sub = {C[(i, j, k)]: c[i][j][k] for i in range(3) for j in range(3) for k in range(3)}
    return [sp.simplify(e.xreplace(sub)) for e in eqs]

def lin(c, E):   # constants in basis E, general (symbolic) -- returns numerators over det
    M = sp.Matrix(E); adj = M.adjugate(); det = M.det()
    out = [[[0] * 3 for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            v = sp.Matrix([mul(c, E[i], E[j])]) * adj
            for k in range(3):
                out[i][j][k] = sp.expand(v[k])      # = det * c'_{ij}^k
    return out, sp.expand(det)

# ---------- kind (a): identity sets, written on basis vectors ----------
def H(h): return range(h)
def S(h): return range(h, 3)
V = range(3)
def e(i): return [1 if k == i else 0 for k in range(3)]
def eqs_id(name, c, h):
    out = []
    P = lambda x, y: mul(c, x, y)
    if name in ("anti_HS", "comm_HS"):
        sg = 1 if name == "anti_HS" else -1
        for i in H(h):
            for s in S(h):
                out += [a + sg * b for a, b in zip(P(e(i), e(s)), P(e(s), e(i)))]
    if name in ("comm_H", "A12", "A19"):
        for i in H(h):
            for j in H(h):
                out += [a - b for a, b in zip(P(e(i), e(j)), P(e(j), e(i)))]
    if name == "A12":
        for s in S(h):
            for v in V:
                out += P(e(s), e(v)) + P(e(v), e(s))
        for i, j, k in itertools.product(H(h), repeat=3):
            out += [a - b for a, b in zip(P(P(e(i), e(j)), e(k)), P(e(i), P(e(j), e(k))))]
    if name == "A19":
        for i, j, k in itertools.product(V, repeat=3):
            out += P(P(e(i), e(j)), e(k)) + P(e(i), P(e(j), e(k)))
    if name == "SS0":
        for s in S(h):
            for u in S(h):
                out += P(e(s), e(u))
    if name == "HH0":
        for i in H(h):
            for j in H(h):
                out += P(e(i), e(j))
    if name == "HV0":
        for i in H(h):
            for v in V:
                out += P(e(i), e(v)) + P(e(v), e(i))
    return [sp.simplify(x) for x in out]

kindA = [("A07", None, "anti_HS", ["A06", "A10"]),
         ("A12", None, "A12", ["A02", "A06", "A10", "A15", "A16", "A17", "A21", "A19"]),
         ("A13", None, "SS0", ["A02"]),
         ("A15", None, "comm_H", ["A21"]), ("A16", None, "comm_H", ["A21"]),
         ("A18", None, "HH0", ["A03", "A15", "A16", "A21"]),
         ("A19", "al", "A19", ["A15", "A16", "A21"]),
         ("A19", 0, "SS0", ["A02"]),
         ("A23", None, "comm_HS", ["A17"]),
         ("B03", None, "HV0", ["B04", "B06", "B07"]),
         ("B09", None, "SS0", ["B02"])]
problems = []
for (A, pa, idn, Bs) in kindA:
    h = 2 if A[0] == "A" else 1
    cA = consts(A, al if pa == "al" else pa)
    inA = all(x == 0 for x in eqs_id(idn, cA, h))
    outB = {B: any(x != 0 for x in eqs_id(idn, consts(B, al), h)) for B in Bs}
    # for the family as target, B must fail for every alpha: check there is a nonzero CONSTANT
    if "A19" in Bs:
        outB["A19"] = any(x != 0 and not x.free_symbols for x in eqs_id(idn, consts("A19", al), h))
    print(f"(a) {A}{'' if pa is None else '^'+str(pa)} [{idn}]: A in R = {inA}; B not in R: {outB}")
    if not inA or not all(outB.values()): problems.append((A, idn))

# ---------- kind (b) ----------
def eqs_from(spec):
    out = []
    for item in spec:
        if isinstance(item, tuple):
            out.append(item[0])
        else:
            out.append(item)
    return out
z, w, a_ = sp.symbols("z w a_")
R = {}
R["A08"] = [c_("221"), c_("111") - c_("122"), c_("122") - c_("313"), c_("121") + c_("323") - c_("222"), c_("211") + c_("222") - 2 * c_("323")]
R["A11"] = [c_("122"), c_("221"), c_("121") - c_("222"), c_("111") - c_("313"), c_("211") + c_("222") - c_("323")]
R["A14"] = [c_("121"), c_("123"), c_("132"), c_("221"), c_("223"), c_("231"), c_("131") - c_("232"), c_("122") - c_("313"), c_("222") - c_("323")]
keep = {("1", "1", "2"), ("1", "3", "2"), ("3", "1", "2"), ("3", "3", "2")}
R["A19"] = [C[(i, j, k)] for i in range(3) for j in range(3) for k in range(3)
            if (str(i + 1), str(j + 1), str(k + 1)) not in keep] + \
           [c_("132") + c_("312"), c_("112") * c_("332") - al * c_("132") ** 2]
zero20 = ["113", "121", "123", "131", "211", "213", "221", "222", "223", "231", "233", "311", "321", "323", "333"]
m20 = sp.Matrix([[c_("111"), c_("232"), c_("112"), c_("132")], [c_("232"), c_("331"), c_("132"), -c_("332")]])
R["A20"] = [c_(s) for s in zero20] + [c_("111") - c_("122"), c_("122") - c_("133"), c_("133") - c_("212"), c_("212") - c_("313"),
            c_("132") + c_("312"), c_("232") + c_("322")] + \
           [m20[:, [p, q]].det() for p, q in itertools.combinations(range(4), 2)]
R["A22"] = [c_("112"), c_("221"), c_("331"), c_("332"), c_("111") - 2 * c_("313"), c_("121") + c_("211") - 2 * c_("323"),
            c_("122") + c_("212") - 2 * c_("313"), c_("222") - 2 * c_("323")]
R["A24"] = [c_("221"), c_("222"), c_("331"), c_("332"), c_("111") - 4 * c_("313"), c_("121") + c_("211") - 4 * c_("323")]
R["A25"] = [c_("221"), c_("222"), c_("331"), c_("332"), 3 * c_("111") - 4 * c_("313"), 3 * c_("121") + 3 * c_("211") - 4 * c_("323")]
R["B08"] = [c_("213"), c_("312"), c_("111") - c_("212"), c_("212") - c_("313")]
R["B10"] = [c_("132"), c_("133"), c_("231"), c_("312"), c_("331"), c_("111") - c_("212")]
kindB = [("A08", None, None, ["A05", "A10"]), ("A11", None, None, ["A05", "A06"]),
         ("A14", None, None, ["A09", "A15", "A16", "A17", "A21", "A19"]),
         ("A19", "al", [1, 0, 2], ["A17"]),
         ("A20", None, None, ["A04", "A05", "A09", "A10", "A15", "A16", "A17", "A21", "A19"]),
         ("A22", None, None, ["A02", "A03", "A15", "A16"]),
         ("A24", None, None, ["A02", "A05", "A06", "A09", "A10", "A15", "A16", "A22", "A19"]),
         ("A25", None, None, ["A02", "A05", "A06", "A09", "A10", "A15", "A16", "A22", "A19"]),
         ("B08", None, None, ["B04", "B07"]), ("B10", None, None, ["B03", "B06", "B07"])]
# alpha conditions for the family as a target
fam_cond = {"A14": None, "A20": al + 1, "A24": al, "A25": al}

def borel(h):
    b = sp.symbols("b11 b12 b13 b22 b23 b33")
    B = sp.Matrix([[b[0], b[1], b[2]], [0, b[3], b[4]], [0, 0, b[5]]])
    for i in range(3):
        for j in range(3):
            if (i < h) != (j < h): B[i, j] = 0
    return B, [b[0], b[3], b[5]]

def gmat(h):
    g = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f"g{i+1}{j+1}"))
    for i in range(3):
        for j in range(3):
            if (i < h) != (j < h): g[i, j] = 0
    return g

def homog_eval(eqs, cnum, det):
    """R-equations evaluated at c' = cnum/det, cleared of denominators."""
    out = []
    for e in eqs:
        d = sp.Poly(e, *C.values()).total_degree() if e.free_symbols & set(C.values()) else 0
        sub = {C[(i, j, k)]: cnum[i][j][k] / det for i in range(3) for j in range(3) for k in range(3)}
        out.append(sp.expand(sp.together(e.xreplace(sub)) * det ** max(d, 1)))
    return [sp.expand(sp.cancel(x)) for x in out]

cert_data = {}
for (A, pa, perm, Bs) in kindB:
    h = 2 if A[0] == "A" else 1
    eqs = R[A]
    cA = consts(A, al if pa == "al" else pa)
    f = [e(i) for i in (perm or [0, 1, 2])]
    cf, df = lin(cA, f)
    inA = all(sp.simplify(x.xreplace({C[(i, j, k)]: cf[i][j][k] / df for i in range(3) for j in range(3) for k in range(3)})) == 0 for x in eqs)
    # Borel stability: a generic point of R moved by b stays in R.
    Bm, diag = borel(h)
    lin_eqs = [x for x in eqs if sp.Poly(x, *C.values()).total_degree() == 1]
    sol = sp.solve(lin_eqs, list(C.values()), dict=True)[0]
    gen = [[[C[(i, j, k)].subs(sol) for k in range(3)] for j in range(3)] for i in range(3)]
    rest = [sp.expand(x.subs(sol)) for x in eqs if x not in lin_eqs]
    cb, db = lin(gen, [list(Bm.row(i)) for i in range(3)])
    tr = homog_eval(eqs, cb, db)
    if rest:
        G = sp.groebner(rest, *sorted(set().union(*[x.free_symbols for x in rest + tr]), key=str), order="grevlex")
        stable = all(G.reduce(sp.expand(x))[1] == 0 for x in tr)
    else:
        stable = all(sp.expand(x) == 0 for x in tr)
    res = {}
    for Bn in Bs:
        g = gmat(h)
        cB = consts(Bn, al)
        cg, dg = lin(cB, [list(g.row(i)) for i in range(3)])
        te = [x for x in homog_eval(eqs, cg, dg) if x != 0]
        gens = [x for x in te] + [1 - z * dg]
        extra = []
        if A == "A19": extra.append(al * w - 1)
        if Bn == "A19" and fam_cond.get(A) is not None: extra.append(fam_cond[A] * a_ - 1)
        vars_ = sorted(set().union(*[x.free_symbols for x in gens + extra]), key=str)
        Gb = sp.groebner(gens + extra, *vars_, order="grevlex")
        res[Bn] = (list(Gb.exprs) == [1])
    # negative control: A itself (in R in the basis f) must NOT give <1>
    g = gmat(h); cg, dg = lin(cA, [list(g.row(i)) for i in range(3)])
    te = [x for x in homog_eval(eqs, cg, dg) if x != 0] + [1 - z * dg] + ([al * w - 1] if A == "A19" else [])
    vars_ = sorted(set().union(*[x.free_symbols for x in te]), key=str)
    res["control(" + A + ")"] = (list(sp.groebner(te, *vars_, order="grevlex").exprs) != [1])
    print(f"(b) {A}: A in R = {inA}; Borel-stable = {stable}; empty B cap R: {res}")
    if not (inA and stable and all(res.values())): problems.append((A, "b"))

# ---------- every non-degeneration follows from the listed ones ----------
der = deg["der"]
def dd(n):
    if n.startswith("A19"): return 2
    return der[n]
listed = set()
for (A, pa, idn, Bs) in kindA:
    srcs = ["A19m1", "A19z", "A19g"] if pa == "al" else (["A19z"] if pa == 0 else [A])
    for s in srcs:
        for B in Bs:
            for t_ in (["A19m1", "A19z", "A19g"] if B == "A19" else [B]): listed.add((s, t_))
for (A, pa, perm, Bs) in kindB:
    srcs = ["A19m1", "A19g"] if A == "A19" else [A]
    for s in srcs:
        for B in Bs:
            if B == "A19":
                tg = {"A14": ["A19m1", "A19z", "A19g"], "A20": ["A19z", "A19g"], "A24": ["A19m1", "A19g"], "A25": ["A19m1", "A19g"]}[A]
            else:
                tg = [B]
            for t_ in tg: listed.add((s, t_))
for key in ("reach21", "reach12"):
    reach = deg[key]
    nodes = list(reach)
    bad = []
    for a in nodes:
        for b in nodes:
            if a == b or b in reach[a]: continue
            if dd(a) >= dd(b): continue                         # Lemma 26
            ok = any((c_n, d_n) in listed for c_n in nodes for d_n in nodes
                     if a in reach[c_n] and d_n in reach[b])
            if not ok: bad.append((a, b))
    print(key, "non-degenerations not covered:", bad)
    if bad: problems.append((key, bad))
# ---------- Corollaries 31, 33 ----------
comps21 = {"A14": "A14 A13 A11 A08 A07 A10 A06 A05 A04 A03 A02 A01", "A12": "A12 A09 A05 A03 A01",
           "A20": "A20 A19m1 A06 A03 A02 A01", "A24": "A24 A23 A19z A21 A17 A03 A01",
           "A25": "A25 A23 A19z A21 A17 A03 A01", "A22": "A22 A21 A17 A01", "A15": "A15 A01", "A16": "A16 A01"}
comps12 = {"B10": "B10 B09 B05 B04 B02 B01", "B03": "B03 B02 B01", "B08": "B08 B06 B02 B01", "B07": "B07 B01"}
for key, comps in (("reach21", comps21), ("reach12", comps12)):
    reach = deg[key]
    for a, s in comps.items():
        ok = set(reach[a]) == set(s.split())
        print(f"component {a}: {ok}, dim {5 - dd(a)}")
        if not ok: problems.append(("comp", a, sorted(reach[a])))
    # rigid = not reached from any other node (family members count as reached only via a real arrow)
    rig = sorted(n for n in reach if not n.startswith("A19") and not any(n in reach[m] for m in reach if m != n))
    print("rigid:", rig)
# family closure (Prop 30 C): union of reach of members + dashed A04, A18
fam = set()
for m in ("A19m1", "A19z", "A19g"): fam |= set(deg["reach21"][m])
print("closure of the family (without dashed):", sorted(fam))
print("problems:", problems)
