"""Theorem 24 (3-dimensional structurable algebras): parse the table from the .tex source,
check every row in exact arithmetic (T2), and emit the Lean file
Structurable/Section5Rows.lean with kernel-checked certificates (T3).

Run:  python -I -X utf8 scripts/gen_thm24.py
Parsed source: lines 1336-1484 of !!4dim_structurable.tex (the longtable of Theorem 24).
"""
import os, re, sys, json
import sympy as sp

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TEX = os.path.join(os.path.expanduser("~"), "Downloads", "!!4dim_structurable.tex")
lines = open(TEX, encoding="utf-8").read().split("\n")
tab = lines[1335:1484]   # 1-based 1336..1484

# ---------- the 4-dimensional tables (Section2Data.lean) ----------
src = open(os.path.join(root, "Structurable", "Section2Data.lean"), encoding="utf-8").read()
specs = {}
for m in re.finditer(r"def (\w+) : Spec := ⟨(\d+), (\d+), \[(.*?)\]⟩", src, re.S):
    name, h, D, body = m.group(1), int(m.group(2)), int(m.group(3)), m.group(4)
    prods = [tuple(int(v) for v in t.split(",")) for t in re.findall(r"\(([-\d, ]+)\)", body)]
    specs[name] = (h, D, prods)

I = sp.I
S2 = sp.sqrt(2)
al = sp.Symbol("alpha")

def table4(name):
    if name == "A14":
        c = [[[0] * 4 for _ in range(4)] for _ in range(4)]
        for i in range(4):
            c[0][i][i] = 1; c[i][0][i] = 1
        c[2][2][1] = 1; c[2][3][1] = 1; c[3][2][1] = -1; c[3][3][1] = al
        return 3, c
    h, D, prods = specs[name]
    c = [[[sp.Integer(0)] * 4 for _ in range(4)] for _ in range(4)]
    for i in range(4):
        c[0][i][i] = sp.Integer(1); c[i][0][i] = sp.Integer(1)
    for (i, j, k, a) in prods:
        c[i - 1][j - 1][k - 1] += sp.Rational(a, D)
    return h, c

def mul4(c, x, y):
    return [sp.expand(sum(x[i] * y[j] * c[i][j][k] for i in range(4) for j in range(4))) for k in range(4)]

# ---------- parsing the tex table ----------
def parse_coef(s):
    """'\\tfrac{1}{2}', '- \\tfrac{i}{2}', '4', '-', '', '\\alpha ', '- i ', '- \\tfrac{\\sqrt{2}}{2}'"""
    s = s.replace(" ", "")
    sign = 1
    while s.startswith(("+", "-")):
        if s[0] == "-": sign = -sign
        s = s[1:]
    if s == "": return sign * sp.Integer(1)
    m = re.fullmatch(r"\\tfrac\{(.+?)\}\{(\d+)\}", s)
    if m:
        num = m.group(1)
        numv = {"i": I, r"\sqrt{2}": S2}.get(num)
        if numv is None: numv = sp.Integer(int(num))
        return sign * numv / int(m.group(2))
    if s == r"\alpha": return sign * al
    if s == "i": return sign * I
    return sign * sp.Integer(int(s))

def parse_vec(s, letter):
    """linear combination of e_{k} (letter e, dim 3) or E_{k} (letter E, dim 4)."""
    n = 3 if letter == "e" else 4
    v = [sp.Integer(0)] * n
    s = s.strip()
    for m in re.finditer(r"([+-]?\s*(?:\\tfrac\{[^}]*\}\{\d+\}|\\tfrac\{\\sqrt\{2\}\}\{2\}|\\alpha|i|\d+)?\s*)" + letter + r"_\{(\d)\}", s):
        coef = parse_coef(m.group(1))
        v[int(m.group(2)) - 1] += coef
    return v

rows = []
cur = None
typ_h = None
for ln in tab:
    mt = re.search(r"Type \$\((\d),(\d)\)\$", ln)
    if mt:
        typ_h = int(mt.group(1)); continue
    m = re.match(r"\s*\$\\mathfrak (\w)_\{(\d+)\}(\^\{\\alpha\})?\$\s*&(.*)", ln)
    if m:
        cur = {"name": m.group(1) + m.group(2), "h": typ_h, "cells": [], "fam": bool(m.group(3))}
        rows.append(cur)
        rest = m.group(4)
    elif cur is not None and re.match(r"\s*&", ln):
        rest = ln
    else:
        continue
    cells = [c.strip() for c in rest.rstrip().rstrip("\\").split("&")]
    if m:
        cur["cells"].append(cells)          # [mult, hull, basis]
    else:
        cur["cells"].append(cells[1:])      # continuation: ['', mult, '', basis?]

def build_row(r):
    mult = " , ".join(c[0] for c in r["cells"] if c and c[0])
    hull = r["cells"][0][1]
    basis = " ".join(c[2] for c in r["cells"] if len(c) > 2 and c[2])
    hm = re.search(r"\{\\rm ([JABS])\}_\{(\d+)\}", hull)
    hname = hm.group(1) + hm.group(2)
    n = 3
    c = [[[sp.Integer(0)] * 3 for _ in range(3)] for _ in range(3)]
    mult = mult.replace("$", "")
    if "unit" in mult:
        um = re.search(r"unit e_(\d)", mult)
        u = int(um.group(1)) - 1
        for i in range(3):
            c[u][i][i] += 1
            if i != u: c[i][u][i] += 1
        mult = re.sub(r"unit e_\d", "", mult)
    if "zero multiplication" not in mult:
        for part in re.split(r",", mult):
            part = part.strip()
            if not part: continue
            sides = part.split("=")
            rhs = parse_vec(sides[-1], "e")
            for lhs in sides[:-1]:
                lm = re.fullmatch(r"\s*e_\{(\d)\}e_\{(\d)\}\s*", lhs)
                assert lm, (r["name"], part)
                i, j = int(lm.group(1)) - 1, int(lm.group(2)) - 1
                for k in range(3):
                    c[i][j][k] += rhs[k]
    bparts = [b.strip() for b in re.split(r",\\ ", basis)]
    assert len(bparts) == 3, (r["name"], basis)
    M = [parse_vec(b, "E") for b in bparts]
    return {"name": r["name"], "h": r["h"], "hull": hname, "c": c, "M": M, "fam": r["fam"]}

R = [build_row(r) for r in rows]
assert len(R) == 57, len(R)

# ---------- exact check (T2) ----------
report = []
for r in R:
    hB, cB = table4(r["hull"])
    M, c = r["M"], r["c"]
    errs = []
    for a in range(3):
        for b in range(3):
            lhs = mul4(cB, M[a], M[b])
            rhs = [sp.expand(sum(c[a][b][k] * M[k][l] for k in range(3))) for l in range(4)]
            if any(sp.simplify(lhs[l] - rhs[l]) != 0 for l in range(4)):
                errs.append(("mul", a + 1, b + 1, lhs, rhs))
    sB = [1 if l < hB else -1 for l in range(4)]
    sA = [1 if a < r["h"] else -1 for a in range(3)]
    for a in range(3):
        for l in range(4):
            if sp.simplify(sB[l] * M[a][l] - sA[a] * M[a][l]) != 0:
                errs.append(("inv", a + 1, l + 1))
    F = sp.Matrix([[1, 0, 0, 0]] + [list(M[a]) for a in range(3)])
    if sp.simplify(F.det()) == 0:
        errs.append(("dep",))
    # character: cv0 = 1, M cv = 0
    cvs = sp.symbols("c1:4")
    sol = sp.solve([sum(M[a][l] * ([1] + list(cvs))[l] for l in range(4)) for a in range(3)], cvs, dict=True)
    cv = [sp.Integer(1)] + [sp.nsimplify(sol[0][x]) for x in cvs] if sol else None
    r["cv"] = cv
    r["N"] = F.inv() if not errs else None
    r["errs"] = errs
    report.append((r["name"], r["hull"], "OK" if not errs else errs, cv))
bad = [x for x in report if x[2] != "OK"]
for x in report:
    print(x[0], x[1], "OK" if x[2] == "OK" else "FAIL", "chi =", x[3][1:] if x[3] else None)
print("rows:", len(report), "failures:", len(bad))
for x in bad:
    print("FAIL", x[0], x[1], x[2])

# ---------- Lean emission ----------
def lnum(q):
    q = sp.nsimplify(q)
    if q.is_Integer: return f"{int(q)}"
    return f"({int(q.p)}/{int(q.q)} : ℚ)"

def quad(x, d):
    """x = a + b*r with r^2 = d."""
    x = sp.expand(x)
    r = I if d == -1 else S2
    b = sp.nsimplify(x.coeff(r)) if x.has(r) else sp.Integer(0)
    a = sp.nsimplify(sp.expand(x - b * r))
    return f"(⟨{lnum(a)}, {lnum(b)}⟩ : QuadraticAlgebra ℚ ({d}) 0)"

def mat(rows_, f):
    return "![" + ", ".join("![" + ", ".join(f(v) for v in row) + "]" for row in rows_) + "]"

def spec3(r):
    dens = [sp.nsimplify(v).q for i in range(3) for j in range(3) for v in r["c"][i][j]]
    D = 1
    for d in dens: D = sp.ilcm(D, d)
    prods = []
    for i in range(3):
        for j in range(3):
            for k in range(3):
                v = sp.nsimplify(r["c"][i][j][k])
                if v != 0:
                    prods.append(f"({i+1},{j+1},{k+1},{int(v * D)})")
    return f"⟨{r['h']}, {D}, [{', '.join(prods)}]⟩"

out = []
out.append("""import Structurable.Section5Tab
import Structurable.Section2RowsJ
import Structurable.Section2RowsA
import Structurable.Section2RowsB
import Structurable.Section2RowsS

/-!
# Theorem 24: the rows of the table (generated by `scripts/gen_thm24.py`)

For every row `𝒜` of the table of Theorem 24 (lines 1336–1484 of the `.tex` source):
the multiplication table `X_spec : Spec3` (left column; the shorthand "unit `e₁`" expanded),
the unital hull `ℬ` (third column, a table of Theorem 7), the basis `u₁, u₂, u₃` of `𝒜` in `ℬ`
(last column; matrix `M`), the inverse `N` of the matrix with rows `E₁, u₁, u₂, u₃`, and the
character `χ` (`χ(E₁) = 1`, `χ(u_a) = 0`). The theorem `X_thm24 : Row24 …` states, over every
field `K` of characteristic `0`: `𝒜` is structurable of the given type, `𝒜# ≅ ℬ` by an
isomorphism sending `e_a ↦ u_a` and `χ_𝒜 ↦ χ`, and `χ ∈ X(ℬ)`. All identities are checked by
the kernel (`decide +kernel`) over `ℚ`, or over `ℚ(i)`/`ℚ(√2)` (`QuadraticAlgebra`) for
`𝔄₂₂` and `𝔅₁₀`. The family `𝔄₁₉^α` is in `Section5A19.lean`.
-/

namespace Structurable.Paper3

open Structurable
""")
names = []
for r in R:
    if r["fam"]:
        continue
    nm = r["name"]
    names.append(nm)
    M, N, cv = r["M"], r["N"], r["cv"]
    allv = [v for row in M for v in row] + list(N) + cv
    d = None
    if any(sp.nsimplify(v).has(I) for v in allv): d = -1
    if any(sp.nsimplify(v).has(S2) for v in allv): d = 2
    out.append(f"def {nm}_spec : Spec3 := {spec3(r)}")
    Nrows = [[N[i, j] for j in range(4)] for i in range(4)]
    if d is None:
        out.append(f"def {nm}_data : RowData ℚ 3 := ⟨{nm}_spec.table, Paper.{r['hull']}.table,\n  {mat(M, lnum)},\n  {mat(Nrows, lnum)},\n  ![{', '.join(lnum(v) for v in cv)}]⟩")
        out.append(f"theorem {nm}_ok : {nm}_data.okP := by decide +kernel")
        out.append(f"""/-- **Theorem 24, row `{nm}`** (hull `{r['hull']}`). -/
theorem {nm}_thm24 (K : Type*) [Field K] [CharZero K] :
    Row24 K ({nm}_spec.tableK K) {r['h']} (Paper.{r['hull']}.tableK K)
      (fun a l => (({nm}_data.M a l : ℚ) : K)) (fun l => (({nm}_data.cv l : ℚ) : K)) :=
  row24_rat K {nm}_spec Paper.{r['hull']} {nm}_data {nm}_ok rfl rfl (Paper.{r['hull']}_row K) (by decide)
""")
    else:
        Q = f"QuadraticAlgebra ℚ ({d}) 0"
        f = lambda v: quad(v, d)
        out.append(f"def {nm}_data : RowData ({Q}) 3 := ⟨{nm}_spec.table.map (algebraMap ℚ _),\n  Paper.{r['hull']}.table.map (algebraMap ℚ _),\n  {mat(M, f)},\n  {mat(Nrows, f)},\n  ![{', '.join(f(v) for v in cv)}]⟩")
        out.append(f"theorem {nm}_ok : {nm}_data.okP := by decide +kernel")
        rname = "i" if d == -1 else "√2"
        out.append(f"""/-- **Theorem 24, row `{nm}`** (hull `{r['hull']}`), for `r ∈ K` with `r² = {d}` (`r = {rname}`). -/
theorem {nm}_thm24 (K : Type*) [Field K] [CharZero K] (r : K) (hr : r * r = ({d} : ℚ) • 1 + (0 : ℚ) • r) :
    Row24 K ({nm}_spec.tableK K) {r['h']} (Paper.{r['hull']}.tableK K)
      (fun a l => QuadraticAlgebra.lift ⟨r, hr⟩ ({nm}_data.M a l))
      (fun l => QuadraticAlgebra.lift ⟨r, hr⟩ ({nm}_data.cv l)) :=
  row24_quad K r hr {nm}_spec Paper.{r['hull']} {nm}_data {nm}_ok rfl rfl (Paper.{r['hull']}_row K) (by decide)
""")
out.append("end Structurable.Paper3\n")
if not bad:
    open(os.path.join(root, "Structurable", "Section5Rows.lean"), "w", encoding="utf-8").write("\n".join(out))
    json.dump([{"name": r["name"], "hull": r["hull"], "h": r["h"], "cv": [str(v) for v in r["cv"]]} for r in R],
              open(os.path.join(root, "scripts", "thm24.json"), "w"), indent=1)
    print("written Section5Rows.lean,", len(names), "rows")
