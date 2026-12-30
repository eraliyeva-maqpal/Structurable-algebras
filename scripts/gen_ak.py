"""Generate Structurable/AKData/<Name>.lean: the AKCert of K(A) for one algebra (Prop 17).

Run: python -I -X utf8 scripts/gen_ak.py J05 S05 ...   (no names: all algebras of Section2Data)
"""
import os, sys, json
import sympy as sp
from math import lcm as _lcm


def lcmL(*xs):
    r = 1
    for x in xs:
        r = _lcm(r, int(x))
    return r
from fractions import Fraction as Fr
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import ak_cert as A

root = os.path.dirname(here)
outdir = os.path.join(root, "Structurable", "AKData")
os.makedirs(outdir, exist_ok=True)


def vec(xs):
    return "![" + ", ".join(str(x) for x in xs) + "]"


def ke(v):
    sm, am, T, Te, ap, sp_ = A.unflat(v)
    return "(" + ", ".join([vec(sm), vec(am), vec([vec(r) for r in T]), vec([vec(r) for r in Te]),
                            vec(ap), vec(sp_)]) + ")"


def lab(l):
    if l[0] == "L0":
        return f".L0 {l[1]} {l[2]}"
    return f".{l[0]} {l[1]}"


def sparse(row):
    return "[" + ", ".join(f"({k}, {v})" for k, v in row) + "]"


def cert_data(nm):
    r = A.run(nm)
    h, D, prods = A.SPECS[nm]
    c, s = A.cZ_of(h, D, prods)
    n, B, lab_, crd, den, Cz = r["n"], r["B"], r["lab"], r["crd"], r["den"], r["Cz"]
    Bm = sp.Matrix(B).T
    Sub = sp.Matrix([[Bm[crd[j], k] for k in range(n)] for j in range(n)])
    Sinv = Sub.inv()
    delta = lcmL(*[sp.fraction(x)[1] for x in Sinv] + [1])
    M = (Sinv * delta).applyfunc(int)
    assert (M * Sub - delta * sp.eye(n)).is_zero_matrix
    # QP: qd * P(i,j) = sum QP * B
    Ai = A.Alg(c, s, 1)
    L0idx = [k for k, l in enumerate(lab_) if l[0] == "L0"]
    BL = sp.Matrix([B[k] for k in L0idx]).T
    QP = {}
    allq = []
    for i in range(4):
        for j in range(4):
            P = sp.Matrix(A.flat((A.ZV, A.ZV, Ai.Vm(A.E(i), A.E(j)), A.msc(-1, Ai.Vm(A.E(j), A.E(i))),
                                  A.ZV, A.ZV)))
            sol = BL.solve_least_squares(P) if BL.shape[1] else sp.Matrix([])
            assert (BL * sol - P).is_zero_matrix, (nm, i, j)
            QP[(i, j)] = [sp.Rational(x) for x in sol]
            allq += list(sol)
    qd = int(lcmL(*[sp.fraction(sp.Rational(x))[1] for x in allq] + [1]))
    QPz = {key: [(L0idx[t], int(qd * x)) for t, x in enumerate(v) if x != 0] for key, v in QP.items()}
    idx = {tuple(l): k for k, l in enumerate(lab_)}
    ism = [idx.get(("sm", i), 0) for i in range(4)]
    isp = [idx.get(("sp", i), 0) for i in range(4)]
    iam = [idx[("am", i)] for i in range(4)]
    iap = [idx[("ap", i)] for i in range(4)]
    rows = [[sparse([(k, Cz[a][b][k]) for k in range(n) if Cz[a][b][k]]) if a < b else "[]"
             for b in range(n)] for a in range(n)]
    return dict(n=n, D=D, h=h, c=c, s=s, B=B, lab=lab_, crd=crd, den=den, M=M, delta=int(delta),
                QPz=QPz, qd=qd, ism=ism, isp=isp, iam=iam, iap=iap, rows=rows, Cz=Cz)


def brv(Cz, n, v, w):
    """integer bracket of coordinate vectors (no denominator)"""
    out = [0] * n
    for a in range(n):
        if v[a] == 0: continue
        for b in range(n):
            if w[b] == 0: continue
            for k in range(n):
                if Cz[a][b][k]: out[k] += v[a] * w[b] * Cz[a][b][k]
    return out


def intbasis(vs):
    """integer basis (rows) of the span of rational vectors"""
    M = sp.Matrix(vs)
    R, piv = M.rref()
    rows = []
    for i in range(len(piv)):
        r = list(R.row(i))
        dd = lcmL(*[sp.fraction(sp.Rational(x))[1] for x in r] + [1])
        r = [int(x * dd) for x in r]
        g = sp.igcd(*[abs(x) for x in r if x] + [0]) or 1
        rows.append([x // g for x in r])
    return rows


def span_close(Cz, n, gens):
    V = intbasis(gens)
    while True:
        new = V + [brv(Cz, n, [1 if t == a else 0 for t in range(n)], v) for a in range(n) for v in V]
        W = intbasis(new)
        if len(W) == len(V): return V
        V = W


def coeffs(V, w):
    M = sp.Matrix(V).T
    sol = M.solve_least_squares(sp.Matrix(w))
    assert (M * sol - sp.Matrix(w)).is_zero_matrix
    return [sp.Rational(x) for x in sol]


def ideal_cert(Cz, n, V):
    Q = {}
    allq = []
    for a in range(n):
        for i, v in enumerate(V):
            w = brv(Cz, n, [1 if t == a else 0 for t in range(n)], v)
            q = coeffs(V, w) if any(w) else [0] * len(V)
            Q[(a, i)] = q; allq += q
    qd = int(lcmL(*[sp.fraction(sp.Rational(x))[1] for x in allq] + [1]))
    Qz = {key: [(j, int(qd * x)) for j, x in enumerate(q) if x != 0] for key, q in Q.items()}
    k0 = next(k for k in range(n) if V[0][k] != 0)
    return dict(V=V, qd=qd, Q=Qz, k0=k0)


def extra_certs(d):
    n, Cz = d["n"], d["Cz"]
    G = sp.Matrix(n, n, lambda i, j: sum(Cz[j][m][k] * Cz[i][k][m] for m in range(n) for k in range(n)))
    res = {}
    if G.det() != 0:
        Gi = G.inv()
        delta = lcmL(*[sp.fraction(x)[1] for x in Gi] + [1])
        M = (Gi * delta).applyfunc(int)
        res["kc"] = dict(G=G, M=M, delta=int(delta))
        # simple?  commutant by propagation
        eqs = []
        for a in range(n):
            for p in range(n):
                for q in range(n):
                    e = {}
                    for k in range(n):
                        if Cz[a][q][k]: e[(p, k)] = e.get((p, k), 0) + Cz[a][q][k]
                    for b in range(n):
                        if Cz[a][b][p]: e[(b, q)] = e.get((b, q), 0) - Cz[a][b][p]
                    e = {u: c for u, c in e.items() if c}
                    if e: eqs.append(((a, p, q), e))
        o = (0, 0)
        val = {o: Fr(1)}; comb = {o: {}}
        changed = True
        while changed:
            changed = False
            for key, e in eqs:
                unk = [u for u in e if u not in val]
                if len(unk) == 1:
                    v = unk[0]; cv = Fr(e[v])
                    val[v] = -sum(Fr(c) * val[u] for u, c in e.items() if u != v) / cv
                    cb = {key: Fr(1) / cv}
                    for u, c in e.items():
                        if u != v:
                            for kk, x in comb[u].items():
                                cb[kk] = cb.get(kk, 0) - Fr(c) / cv * x
                    comb[v] = {kk: x for kk, x in cb.items() if x != 0}
                    changed = True
        scalar = len(val) == n * n and all(val[(i, j)] == (1 if i == j else 0) for i in range(n) for j in range(n))
        if scalar:
            rows, mu = {}, {}
            for i in range(n):
                for j in range(n):
                    cb = comb[(i, j)]
                    m = lcmL(*[x.denominator for x in cb.values()] + [1])
                    rows[(i, j)] = [(kk, int(x * m)) for kk, x in cb.items()]
                    mu[(i, j)] = int(m)
            ab = next((a, b, k) for a in range(n) for b in range(n) for k in range(n) if Cz[a][b][k])
            res["cc"] = dict(rows=rows, mu=mu, ab=ab)
        else:
            for a in range(n):
                V = span_close(Cz, n, [[1 if t == a else 0 for t in range(n)]])
                if len(V) < n: break
            assert len(V) < n
            ic = ideal_cert(Cz, n, V)
            f = sp.Matrix(V).nullspace()[0]
            dd = lcmL(*[sp.fraction(sp.Rational(x))[1] for x in f] + [1])
            f = [int(x * dd) for x in f]
            ic["f"] = [(k, x) for k, x in enumerate(f) if x]
            ic["k1"] = next(k for k in range(n) if f[k])
            res["pc"] = ic
    else:
        R = [list(v) for v in G.nullspace()]
        V = intbasis(R)
        while True:
            W = [brv(Cz, n, x, y) for x in V for y in V]
            if not any(any(w) for w in W): break
            V = intbasis([w for w in W if any(w)])
        res["ac"] = ideal_cert(Cz, n, V)
    return res


def emit_icert(nm, n, ic, tag):
    r = len(ic["V"]) - 1
    Vl = vec([sparse([(k, x) for k, x in enumerate(v) if x]) for v in ic["V"]])
    Ql = vec([vec([sparse(ic["Q"][(a, i)]) for i in range(r + 1)]) for a in range(n)])
    return f"""def {nm}_{tag} : Tab.ICert {n} where
  r := {r}
  V := {Vl}
  qd := {ic['qd']}
  Q₀ := {Ql}
  Q₁ := fun _ _ => []
  k0 := {ic['k0']}

theorem {nm}_{tag}_ok : {nm}_{tag}.idealOK {nm}_tab = true := by decide +kernel
"""


def emit_extra(nm, d, ex):
    n = d["n"]
    L = []
    if "kc" in ex:
        kc = ex["kc"]
        L.append(f"""def {nm}_kc : Tab.KCert {n} where
  G := {vec([vec(list(kc['G'].row(i))) for i in range(n)])}
  M := {vec([vec(list(kc['M'].row(i))) for i in range(n)])}
  δ := {kc['delta']}

theorem {nm}_kc_ok : {nm}_kc.ok {nm}_tab = true := by decide +kernel

theorem {nm}_semisimple (K : Type*) [Field K] [CharZero K] :
    LieAlgebra.IsSemisimple K ({nm}_tab.L (0 : K)) := by
  have := {nm}_tab.isKilling_of_cert (K := K) {nm}_kc {nm}_kc_ok
  infer_instance
""")
    if "cc" in ex:
        cc = ex["cc"]
        def rl(i, j):
            return "[" + ", ".join(f"(({a}, {p}, {q}), {x})" for (a, p, q), x in cc["rows"][(i, j)]) + "]"
        rows = vec([vec([rl(i, j) for j in range(n)]) for i in range(n)])
        mu = vec([vec([cc["mu"][(i, j)] for j in range(n)]) for i in range(n)])
        a, b, k = cc["ab"]
        L.append(f"""def {nm}_cc : Tab.CCert {n} where
  o := 0
  rows := {rows}
  μ := {mu}

theorem {nm}_cc_ok : {nm}_cc.ok {nm}_tab = true := by decide +kernel

theorem {nm}_simple (K : Type*) [Field K] [CharZero K] :
    LieAlgebra.IsSimple K ({nm}_tab.L (0 : K)) :=
  {nm}_tab.isSimple_of_cert {nm}_kc {nm}_kc_ok {nm}_cc {nm}_cc_ok {a} {b} {k} (by decide +kernel)
""")
    if "pc" in ex:
        pc = ex["pc"]
        L.append(emit_icert(nm, n, pc, "pc"))
        L.append(f"""theorem {nm}_not_simple (K : Type*) [Field K] [CharZero K] :
    ¬ LieAlgebra.IsSimple K ({nm}_tab.L (0 : K)) :=
  Tab.not_simple_of_proper (α := (0 : K)) {nm}_pc {nm}_pc_ok {sparse(pc['f'])} {pc['k1']} (by decide +kernel)
""")
    if "ac" in ex:
        ac = ex["ac"]
        L.append(emit_icert(nm, n, ac, "ac"))
        L.append(f"""theorem {nm}_ac_ab : {nm}_ac.abelOK {nm}_tab = true := by decide +kernel

theorem {nm}_not_semisimple (K : Type*) [Field K] [CharZero K] :
    ¬ LieAlgebra.IsSemisimple K ({nm}_tab.L (0 : K)) :=
  Tab.not_semisimple_of_cert (α := (0 : K)) {nm}_ac {nm}_ac_ok {nm}_ac_ab

theorem {nm}_not_simple (K : Type*) [Field K] [CharZero K] :
    ¬ LieAlgebra.IsSimple K ({nm}_tab.L (0 : K)) :=
  Tab.not_simple_of_cert (α := (0 : K)) {nm}_ac {nm}_ac_ok {nm}_ac_ab
""")
    return "\n".join(L)


def emit(nm, d):
    n = d["n"]
    L = []
    L.append("import Structurable.Section4AKCert\n")
    L.append(f"/-! Kernel-checked model of `K({nm})` (generated by `scripts/gen_ak.py`). -/\n")
    L.append("namespace Structurable.AKData\n\nopen AK SC\n")
    rows = "![" + ",\n    ".join("![" + ", ".join(r) + "]" for r in d["rows"]) + "]"
    L.append(f"def {nm}_tab : Tab {n} where\n  T₀ := {rows}\n  T₁ := fun _ _ => []\n  den := {d['den']}\n")
    cl = vec([vec([vec(d["c"][i][j]) for j in range(4)]) for i in range(4)])
    Bl = "![" + ",\n    ".join(ke(b) for b in d["B"]) + "]"
    Ml = vec([vec(list(d["M"].row(i))) for i in range(n)])
    QPl = vec([vec([sparse(d["QPz"][(i, j)]) for j in range(4)]) for i in range(4)])
    L.append(f"""def {nm}_cert : AKCert where
  n := {n}
  D := {d['D']}
  c := {cl}
  s := {vec(d['s'])}
  labs := {vec([lab(l) for l in d['lab']])}
  B := {Bl}
  tab := {nm}_tab
  crd := {vec(d['crd'])}
  M := {Ml}
  δ := {d['delta']}
  QP := {QPl}
  qd := {d['qd']}
  ism := {vec(d['ism'])}
  iam := {vec(d['iam'])}
  iap := {vec(d['iap'])}
  isp := {vec(d['isp'])}
""")
    L.append(f"instance {nm}_jac : Fact ({nm}_tab.jacOK = true) := ⟨by decide +kernel⟩\n")
    for k in ["okLabs", "okInd", "okSpan", "okBr"]:
        L.append(f"theorem {nm}_{k} : {nm}_cert.{k} = true := by decide +kernel\n")
    L.append(f"""theorem {nm}_model (K : Type*) [Field K] [CharZero K] :
    IsModel {nm}_cert.cF {nm}_cert.sF ({nm}_tab.L (0 : K)) (phiB {nm}_tab ({nm}_cert.BK (K := K))) := by
  have : Fact ({nm}_cert.tab.jacOK = true) := {nm}_jac
  exact {nm}_cert.model {nm}_okLabs {nm}_okInd {nm}_okSpan {nm}_okBr
""")
    ex = extra_certs(d)
    L.append(emit_extra(nm, d, ex))
    L.append("end Structurable.AKData\n")
    open(os.path.join(outdir, f"{nm}.lean"), "w", encoding="utf-8").write("\n".join(L))
    patch(nm)
    return ex


def patch(nm):
    """Link the certificate to the paper's table (idempotent)."""
    p = os.path.join(outdir, f"{nm}.lean")
    s = open(p, encoding="utf-8").read()
    s = s.replace("import Structurable.Section4AKCert\n", "import Structurable.Section4AKSpec\n")
    s = s.replace(f"toModelOf Paper.{nm} {nm}_match", f"toModelOf Paper.{nm} (hj := {nm}_jac) {nm}_match")
    if f"{nm}_match" not in s:
        add = f"""theorem {nm}_match : {nm}_cert.matches Paper.{nm} = true := by decide +kernel

/-- `K({nm})`: a Lie algebra with an explicit isomorphism onto the Allison–Kantor algebra. -/
def {nm}_AK : AKModelOf Paper.{nm} :=
  {nm}_cert.toModelOf Paper.{nm} (hj := {nm}_jac) {nm}_match {nm}_okLabs {nm}_okInd {nm}_okSpan {nm}_okBr

"""
        s = s.replace("end Structurable.AKData\n", add + "end Structurable.AKData\n")
    open(p, "w", encoding="utf-8").write(s)


if __name__ == "__main__" and sys.argv[1:2] == ["--patch"]:
    for fn in sorted(os.listdir(outdir)):
        if fn.endswith(".lean"):
            patch(fn[:-5])
    sys.exit(0)

if __name__ == "__main__":
    names = sys.argv[1:] or sorted(A.SPECS)
    meta = {}
    mp = os.path.join(here, "ak_data.json")
    if os.path.exists(mp):
        meta = json.load(open(mp))
    for nm in names:
        d = cert_data(nm)
        ex = emit(nm, d)
        kind = ("simple" if "cc" in ex else "semisimple") if "kc" in ex else "not semisimple"
        meta[nm] = dict(n=d["n"], D=d["D"], den=d["den"], kind=kind)
        print(nm, "n", d["n"], "delta", d["delta"], "qd", d["qd"], kind, flush=True)
    json.dump(meta, open(mp, "w"))
