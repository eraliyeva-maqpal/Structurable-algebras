"""Generate integer certificates `QCert` for dim Q(a,b,c) (Der = Q(1,1,1), Der-bar = its part
commuting with the involution, and Q(0,1,-1)) of the algebras of Theorem 7, as Lean files
Structurable/Section3Q{J,A,B,S}.lean.  Each certificate is verified here in exact integer
arithmetic before it is written; Lean re-checks it with `decide +kernel`.

Usage: python -I scripts/gen_qcert.py [ONLY_NAME]
The rows mirror `Spec.rowZ` in Section3Table.lean exactly.
"""
import os, re, sys, json
import sympy as sp
from math import lcm

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
src = open(os.path.join(root, "Structurable", "Section2Data.lean"), encoding="utf-8").read()
specs = {}
for m in re.finditer(r"def (\w+) : Spec := ⟨(\d+), (\d+), \[(.*?)\]⟩", src, re.S):
    name, h, D, body = m.group(1), int(m.group(2)), int(m.group(3)), m.group(4)
    prods = [tuple(int(v) for v in t.split(",")) for t in re.findall(r"\(([-\d, ]+)\)", body)]
    specs[name] = (h, D, prods)

def cZ(spec):
    h, D, prods = spec
    c = [[[0] * 4 for _ in range(4)] for _ in range(4)]
    for i in range(4):
        for j in range(4):
            for k in range(4):
                if i == 0: c[i][j][k] = D if j == k else 0
                elif j == 0: c[i][j][k] = D if i == k else 0
                else: c[i][j][k] = sum(p[3] for p in prods if (p[0], p[1], p[2]) == (i + 1, j + 1, k + 1))
    return c

def rows(spec, a, b, cc, bar):
    """Integer matrix: 80 rows (64 inl (i,j,l) + 16 inr (l,k)), 16 cols (u,v) -> 4u+v."""
    h, D, _ = spec
    c = cZ(spec)
    sZ = [1 if i < h else -1 for i in range(4)]
    M = []
    for i in range(4):
        for j in range(4):
            for l in range(4):
                row = [0] * 16
                for v in range(4): row[4 * l + v] += a * c[i][j][v]
                for u in range(4): row[4 * u + i] -= b * c[u][j][l]
                for u in range(4): row[4 * u + j] -= cc * c[i][u][l]
                M.append(row)
    for l in range(4):
        for k in range(4):
            row = [0] * 16
            if bar: row[4 * l + k] = D * (sZ[k] - sZ[l])
            M.append(row)
    return M

def cert(spec, a, b, cc, bar):
    M = sp.Matrix(rows(spec, a, b, cc, bar))
    _, pc = M.rref()
    _, pr = M.T.rref()
    r = len(pc)
    assert len(pr) == r
    free = [j for j in range(16) if j not in pc]
    k = len(free)
    if r > 0:
        B = M.extract(list(pr), list(pc))
        Binv = B.inv()
        delta = 1
        for x in Binv: delta = lcm(delta, sp.fraction(sp.nsimplify(x))[1])
    else:
        Binv = sp.zeros(0, 0); delta = 1
    L = [[int(delta * Binv[x, y]) for y in range(r)] for x in range(r)]
    N = [[0] * k for _ in range(16)]
    for fi, f in enumerate(free):
        N[f][fi] = delta
        if r:
            col = Binv * M.extract(list(pr), [f])
            for a_, p in enumerate(pc): N[p][fi] = int(-delta * col[a_])
    Mi = [[int(x) for x in M.row(i)] for i in range(80)]
    # exact verification of the certificate conditions
    for ri in range(80):
        for f in range(k):
            assert sum(Mi[ri][q] * N[q][f] for q in range(16)) == 0
    for f in range(k):
        for g in range(k):
            assert N[free[g]][f] == (delta if f == g else 0)
    for p in range(16):
        for p2 in range(16):
            s = 0
            for a_ in range(r):
                if p == pc[a_]:
                    s += sum(L[a_][b_] * Mi[pr[b_]][p2] for b_ in range(r))
            s += sum(N[p][f] for f in range(k) if p2 == free[f])
            assert s == (delta if p == p2 else 0)
    return dict(k=k, r=r, N=N, free=free, piv=list(pc), row=list(pr), L=L, delta=int(delta))

def fin2(q): return "(%d, %d)" % (q // 4, q % 4)
def rowlit(x):
    if x < 64: return ".inl (%d, %d, %d)" % (x // 16, (x // 4) % 4, x % 4)
    x -= 64; return ".inr (%d, %d)" % (x // 4, x % 4)
def vec(xs): return "![" + ", ".join(xs) + "]"

def lean_cert(name, tag, C):
    k, r = C["k"], C["r"]
    Nl = vec([vec([vec([str(C["N"][4 * u + v][f]) for f in range(k)]) for v in range(4)]) for u in range(4)])
    return (f"/-- Certificate: `dim {tag} = {k}`. -/\n"
            f"def {name} : Spec.QCert {k} {r} where\n"
            f"  N p f := ({Nl} : Fin 4 → Fin 4 → Fin {k} → ℤ) p.1 p.2 f\n"
            f"  free := {vec([fin2(q) for q in C['free']])}\n"
            f"  piv := {vec([fin2(q) for q in C['piv']])}\n"
            f"  row := {vec([rowlit(x) for x in C['row']])}\n"
            f"  L := {vec([vec([str(x) for x in row]) for row in C['L']])}\n"
            f"  δ := {C['delta']}\n\n")

KEYS = {"der": (1, 1, 1, False, "Der"), "derb": (1, 1, 1, True, "Der-bar"), "q2": (0, 1, -1, False, "Q(0,1,-1)")}

if __name__ == "__main__":
    plan = json.load(open(os.path.join(root, "scripts", "plan16.json")))
    need_q2 = sorted(n for n, ks in plan["need"].items() if "((0, 1, -1), False)" in ks)
    only = sys.argv[1] if len(sys.argv) > 1 else None
    results = {}
    for g in "JABS":
        names = sorted(n for n in specs if n[0] == g)
        out = ["import Structurable.Section3Table\nimport Structurable.Section2Data\n\n",
               "/-!\n# Section 3: dimensions of `𝔇𝔢𝔯`, `\\overline{𝔇𝔢𝔯}` and `Q(0,1,-1)`, ",
               f"algebras {names[0]}–{names[-1]}\n\n",
               "Integer certificates generated and verified by `scripts/gen_qcert.py`; each is\n",
               "re-checked by the Lean kernel (`decide +kernel`), which gives the dimension over every\n",
               "field of characteristic `0` (`Spec.finrank_Qsub_of_cert`).\n-/\n\n",
               "open Module\n\nnamespace Structurable.Paper\n\nopen Spec TAlg\n\n"]
        for n in names:
            if only and n != only: continue
            keys = ["der", "derb"] + (["q2"] if n in need_q2 else [])
            for key in keys:
                a, b, c, bar, tag = KEYS[key]
                C = cert(specs[n], a, b, c, bar)
                results.setdefault(n, {})[key] = C["k"]
                cn = f"{n}_{key}"
                out.append(lean_cert(cn + "C", f"{tag}({n})", C))
                out.append(f"theorem {cn}C_ok : {cn}C.ok {n} ({a}) ({b}) ({c}) {'true' if bar else 'false'} := by\n  decide +kernel\n\n")
                out.append(f"/-- `dim {tag}({n}) = {C['k']}` over every field of characteristic `0`. -/\n"
                           f"theorem {cn} (K : Type*) [Field K] [CharZero K] :\n"
                           f"    finrank K (Qsub (sig ({n}.tableK K)) (({a} : ℤ) : K) (({b} : ℤ) : K) (({c} : ℤ) : K) {'true' if bar else 'false'}) = {C['k']} :=\n"
                           f"  {n}.finrank_Qsub_of_cert (by decide) _ {cn}C_ok\n\n")
            print(n, results[n], flush=True)
        out.append("end Structurable.Paper\n")
        if not only:
            with open(os.path.join(root, "Structurable", f"Section3Q{g}.lean"), "w", encoding="utf-8", newline="\n") as fh:
                fh.write("".join(out))
        else:
            with open(os.path.join(root, "Structurable", "Section3QTest.lean"), "a", encoding="utf-8", newline="\n") as fh:
                pass
            if any(only == n for n in names):
                with open(os.path.join(root, "Structurable", "Section3QTest.lean"), "w", encoding="utf-8", newline="\n") as fh:
                    fh.write("".join(out))
    if not only:
        json.dump(results, open(os.path.join(root, "scripts", "qdims.json"), "w"), indent=0)
