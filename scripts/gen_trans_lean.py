"""Emit Structurable/Section5TransRows.lean: every non-degeneration of types (2,1), (1,2) from the
proven ones by transitivity (if C -> A, B -> D and C -/-> D then A -/-> B), and Theorems 29, 32 as
'A -> B  iff  B is reachable from A in the graph of primary degenerations'.
Needs scripts/deg.json.   Run:  python -I -X utf8 scripts/gen_trans_lean.py
"""
import os, json
from collections import deque

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
deg = json.load(open(os.path.join(root, "scripts", "deg.json")))
FAM = ("A19m1", "A19z", "A19g")
der = deg["der"]
def dimv(n):
    if n in FAM: return 2
    d = der[n]
    return d["generic"] if isinstance(d, dict) else d
def H(n): return 2 if n[0] == "A" else 1
def term(n):
    return {"A19m1": "(A19 K (-1))", "A19z": "(A19 K 0)", "A19g": "(A19 K β)"}.get(n, f"({n} K)")
# value and "≠ 0"/"≠ -1" proofs for a family member
VAL = {"A19m1": "(-1)", "A19z": "0", "A19g": "β"}
NE0 = {"A19m1": "(by norm_num)", "A19g": "hβ0"}
NEM1 = {"A19z": "(by norm_num)", "A19g": "hβ1"}

# ---------------- one-step degenerations ----------------
edge = {}   # (s, u) -> lean proof of Degen h s u
def node(n, p):
    if n != "A19": return [n]
    return {"-1": ["A19m1"], "0": ["A19z"], r"\alpha\neq0": ["A19m1", "A19g"], r"\alpha": list(FAM)}.get(p, [])
for d in deg["degs"]:
    A, pa, B, pb = d["A"], d["pa"], d["B"], d["pb"]
    if pa in ("t^{-2}", "t^{2}"): continue
    for s in node(A, pa):
        for u in node(B, pb):
            if A != "A19":
                nm = f"{A}_to_{ {'-1': 'A19m1', '0': 'A19z'}.get(pb, B) if B == 'A19' else B}"
                edge[(s, u)] = nm
            elif pa == "0":
                edge[(s, u)] = f"A19z_to_{B}"
            elif pa == r"\alpha":
                edge[(s, u)] = f"(A19_to_{B} {VAL[s]})"
            else:
                edge[(s, u)] = f"(A19_to_{B} {VAL[s]} {NE0[s]})"
for key, z in (("reach21", "A01"), ("reach12", "B01")):
    for n in deg[key]:
        if n != z: edge[(n, z)] = f"(to_{z} {term(n)})"

def path(a, b):
    """Lean proof of Degen h a b along primary degenerations (BFS)."""
    if a == b: return f"(degen_refl {H(a)} {term(a)})"
    prev = {a: None}; dq = deque([a])
    while dq:
        x = dq.popleft()
        for (s, u) in edge:
            if s == x and u not in prev:
                prev[u] = x; dq.append(u)
    assert b in prev, (a, b)
    nodes = [b]
    while prev[nodes[-1]] is not None: nodes.append(prev[nodes[-1]])
    nodes.reverse()
    pf = edge[(nodes[0], nodes[1])]
    for x, y in zip(nodes[1:], nodes[2:]):
        pf = f"(degen_trans {pf} {edge[(x, y)]})"
    return pf

# ---------------- proven non-degenerations (node level) ----------------
# value: (lean proof, set of hypotheses) ; cost: none < B < O < BO
proven = {}
def add(c, d, pf, hyps):
    old = proven.get((c, d))
    if old is None or len(hyps) < len(old[1]): proven[(c, d)] = (pf, frozenset(hyps))
kindA = {"A07": ["A06", "A10"], "A12": ["A02", "A06", "A10", "A15", "A16", "A17", "A21"], "A13": ["A02"],
         "A15": ["A21"], "A16": ["A21"], "A18": ["A03", "A15", "A16", "A21"], "A23": ["A17"],
         "B03": ["B04", "B06", "B07"], "B09": ["B02"]}
for c, ds in kindA.items():
    for d in ds: add(c, d, f"{c}_not_{d}", [])
for m in FAM: add("A12", m, f"(A12_not_A19 {VAL[m]})", [])
for m in FAM:
    for d in ("A15", "A16", "A21"):
        add(m, d, f"(not_degen_of_not_degenSet ⟨{VAL[m]}, rfl⟩ A19_not_{d})", [])
add("A19z", "A02", "A19z_not_A02", [])
kindB = {"A08": ["A05", "A10"], "A11": ["A05", "A06"], "A14": ["A09", "A15", "A16", "A17", "A21"],
         "A20": ["A04", "A05", "A09", "A10", "A15", "A16", "A17", "A21"], "A22": ["A02", "A03", "A15", "A16"],
         "A24": ["A02", "A05", "A06", "A09", "A10", "A15", "A16", "A22"],
         "A25": ["A02", "A05", "A06", "A09", "A10", "A15", "A16", "A22"],
         "B08": ["B04", "B07"], "B10": ["B03", "B06", "B07"]}
for c, ds in kindB.items():
    for d in ds: add(c, d, f"({c}_not_{d} hB)", ["B"])
for m in FAM: add("A14", m, f"(A14_not_A19 hB {VAL[m]})", ["B"])
for m in ("A19m1", "A19g"): add(m, "A17", f"(A19_not_A17 hB {VAL[m]} {NE0[m]})", ["B"])
for m in ("A19z", "A19g"): add("A20", m, f"(A20_not_A19 hB {VAL[m]} {NEM1[m]})", ["B"])
for c in ("A24", "A25"):
    for m in ("A19m1", "A19g"): add(c, m, f"({c}_not_A19 hB {VAL[m]} {NE0[m]})", ["B"])
for key in ("reach21", "reach12"):
    r = deg[key]
    for a in r:
        for b in r:
            if a == b or b in r[a]: continue
            if dimv(a) > dimv(b):
                A_ = "A19" if a in FAM else a; B_ = "A19" if b in FAM else b
                args = (f" {VAL[a]}" if a in FAM else "") + (f" {VAL[b]}" if b in FAM else "")
                add(a, b, f"({A_}_ld_{B_}{args})" if args else f"{A_}_ld_{B_}", [])
            elif dimv(a) == dimv(b) and not (a in FAM and b in FAM):
                args = " β hβ0" if "A19g" in (a, b) else ""
                add(a, b, f"({a}_eq_{b} hO{args})", ["O"])

NEQ = {("A19m1", "A19z"): "(by norm_num)", ("A19z", "A19m1"): "(by norm_num)",
       ("A19g", "A19z"): "hβ0", ("A19z", "A19g"): "(Ne.symm hβ0)",
       ("A19g", "A19m1"): "hβ1", ("A19m1", "A19g"): "(Ne.symm hβ1)"}
for (a, b), ne in NEQ.items():
    if b not in deg["reach21"][a]:
        add(a, b, f"(A19_eq_A19 hO {VAL[a]} {VAL[b]} {ne})", ["O"])

# ---------------- all non-degenerations ----------------
out = ["""import Structurable.Section5DegB
import Structurable.Section5Lem26Rows
import Structurable.Section5Trans

/-!
# Theorems 29 and 32: all (non-)degenerations

Generated by `scripts/gen_trans_lean.py`.

* `X_nd_Y : ¬ Degen h X Y` — the non-degenerations that are not proved directly: `C → X`, `Y → D`
  (paths of primary degenerations) and `C ↛ D` (a primary non-degeneration or Lemma 26), by
  `not_degen_of_paths`.
* `thm29`, `thm32` — for the algebras of types `(2,1)` (without the family `𝔄₁₉^α`) and `(1,2)`:
  `𝔛 → 𝔜` iff `𝔜` is reachable from `𝔛` in the graph of primary degenerations (`R21`, `R12`).
  Hypotheses: Lemma 27 (`BorelLemma`, cited from [bkpsv]) and the orbit-boundary fact used for
  the strict part of Lemma 26 (`OrbitBoundary`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option maxHeartbeats 4000000

namespace Structurable.Deg

variable {K : Type*} [Field K] [CharZero K]

local instance : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective

/-- Every algebra degenerates to `𝔄₀₁` (zero multiplication). -/
theorem to_A01 (c : SC K) : Degen 2 c (A01 K) := by
  have : A01 K = 0 := by funext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  rw [this]; exact degen_zero 2 c

/-- Every algebra degenerates to `𝔅₀₁` (zero multiplication). -/
theorem to_B01 (c : SC K) : Degen 1 c (B01 K) := by
  have : B01 K = 0 := by funext i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  rw [this]; exact degen_zero 1 c

/-- `𝔄₁₉^α ≇ 𝔄₁₉^β` for `α ≠ β` (direct computation). -/
theorem A19_niso_A19 (α β : K) (hne : α ≠ β) : A19 K β ∉ orbit 2 {A19 K α} := by
  rintro ⟨c, hc, g, hg, hdet, hb⟩
  rw [Set.mem_singleton_iff] at hc; subst hc
  have z02 : g 0 2 = 0 := (hg 0 2).resolve_left (by decide)
  have z12 : g 1 2 = 0 := (hg 1 2).resolve_left (by decide)
  have z20 : g 2 0 = 0 := (hg 2 0).resolve_left (by decide)
  have z21 : g 2 1 = 0 := (hg 2 1).resolve_left (by decide)
  have e000 := hb 0 0 0
  have e001 := hb 0 0 1
  have e002 := hb 0 0 2
  have e010 := hb 0 1 0
  have e011 := hb 0 1 1
  have e012 := hb 0 1 2
  have e020 := hb 0 2 0
  have e021 := hb 0 2 1
  have e022 := hb 0 2 2
  have e100 := hb 1 0 0
  have e101 := hb 1 0 1
  have e102 := hb 1 0 2
  have e110 := hb 1 1 0
  have e111 := hb 1 1 1
  have e112 := hb 1 1 2
  have e120 := hb 1 2 0
  have e121 := hb 1 2 1
  have e122 := hb 1 2 2
  have e200 := hb 2 0 0
  have e201 := hb 2 0 1
  have e202 := hb 2 0 2
  have e210 := hb 2 1 0
  have e211 := hb 2 1 1
  have e212 := hb 2 1 2
  have e220 := hb 2 2 0
  have e221 := hb 2 2 1
  have e222 := hb 2 2 2
  rw [Matrix.det_fin_three] at hdet
  simp [Fin.sum_univ_three, A19, z02, z12, z20, z21] at e000 e001 e002 e010 e011 e012 e020 e021 e022 e100 e101 e102 e110 e111 e112 e120 e121 e122 e200 e201 e202 e210 e211 e212 e220 e221 e222 hdet
  grind

/-- `𝔄₁₉^α ↛ 𝔄₁₉^β` for `α ≠ β` (Lemma 26, strict part). -/
theorem A19_eq_A19 (hO : OrbitBoundary K 2) (α β : K) (hne : α ≠ β) :
    ¬ Degen 2 (A19 K α) (A19 K β) := fun hD =>
  absurd (lem26 hO hD (A19_niso_A19 α β hne)) (by rw [A19_dimDer, A19_dimDer]; norm_num)

/-- A degeneration of a member is a degeneration of the union of orbits. -/
theorem degenSet_of_degen {h : ℕ} {S : Set (SC K)} {c d : SC K} (hc : c ∈ S) (hcd : Degen h c d) :
    DegenSet h S d := by
  obtain ⟨c0, hc0, g, hg, hdet, hb⟩ := mem_orbit_self h c
  rw [Set.mem_singleton_iff] at hc0; rw [hc0] at hb
  exact degenSet_trans (degenSet_of_mem_orbit ⟨c, hc, g, hg, hdet, hb⟩) hcd
"""]

def hypsig(hyps, h, fam):
    s = ""
    if "B" in hyps: s += f"(hB : BorelLemma K {h}) "
    if "O" in hyps: s += f"(hO : OrbitBoundary K {h}) "
    if fam: s += "(β : K) (hβ0 : β ≠ 0) (hβ1 : β ≠ -1) "
    return s
def hypargs(hyps, fam):
    s = ""
    if "B" in hyps: s += " hB"
    if "O" in hyps: s += " hO"
    if fam: s += " β hβ0 hβ1"
    return s

nd = {}        # (a, b) -> (lean term usable with hB hO [β hβ0 hβ1] in scope, hyps)
derived, missing = [], []
for key in ("reach21", "reach12"):
    r = deg[key]
    for a in r:
        for b in r:
            if a == b or b in r[a]: continue
            if (a, b) in proven:
                nd[(a, b)] = proven[(a, b)]; continue
            best = None
            for c in r:
                if a not in r[c]: continue
                for d in r[b]:
                    if (c, d) in proven:
                        pf, hy = proven[(c, d)]
                        if best is None or len(hy) < len(best[3]): best = (c, d, pf, hy)
            if best is None:
                missing.append((a, b)); continue
            c, d, pf, hy = best
            h = H(a)
            fam = "A19g" in (a, b, c, d)
            nm = f"{a}_nd_{b}"
            out.append(f"/-- `{a} ↛ {b}`: `{c} → {a}`, `{b} → {d}`, `{c} ↛ {d}`. -/\n"
                       f"theorem {nm} {hypsig(hy, h, fam)}: ¬ Degen {h} {term(a)} {term(b)} :=\n"
                       f"  not_degen_of_paths {path(c, a)}\n    {path(b, d)}\n    {pf}\n")
            nd[(a, b)] = (f"({nm}{hypargs(hy, fam)})", hy)
            derived.append((a, b))

# ---------------- Theorems 29, 32 ----------------
for key, h, nmT, thm in (("reach21", 2, "21", "thm29"), ("reach12", 1, "12", "thm32")):
    r = deg[key]
    ns = [n for n in r if n not in FAM]
    N = len(ns)
    out.append(f"/-- The algebras of type `{'(2,1)' if h == 2 else '(1,2)'}`"
               f"{' without the family `𝔄₁₉^α`' if h == 2 else ''}, in the order of Theorem 24. -/\n"
               f"def T{nmT} : Fin {N} → SC K := ![" + ", ".join(f"{n} K" for n in ns) + "]\n")
    out.append(f"/-- Reachability in the graph of primary degenerations (`R i j`: `T i → T j`). -/\n"
               f"def R{nmT} : Fin {N} → Fin {N} → Bool := ![" +
               ", ".join("![" + ", ".join("true" if b in r[a] else "false" for b in ns) + "]" for a in ns) + "]\n")
    L = [f"/-- **Theorem {29 if h == 2 else 32}.** `𝔛 → 𝔜` iff `𝔜` is reachable from `𝔛` by primary degenerations. -/",
         f"theorem {thm} (hB : BorelLemma K {h}) (hO : OrbitBoundary K {h}) :",
         f"    ∀ i j : Fin {N}, Degen {h} (T{nmT} (K := K) i) (T{nmT} (K := K) j) ↔ R{nmT} i j = true := by",
         "  intro i j",
         "  fin_cases i <;> fin_cases j"]
    for a in ns:
        for b in ns:
            if b in r[a]:
                L.append(f"  · exact iff_of_true {path(a, b)} rfl")
            else:
                L.append(f"  · exact iff_of_false {nd[(a, b)][0]} (by decide)")
    out.append("\n".join(L) + "\n")
    nd_cnt = sum(1 for a in ns for b in ns if a != b and b not in r[a])
    dg_cnt = sum(1 for a in ns for b in ns if a != b and b in r[a])
    print(thm, "algebras", N, "proper degenerations", dg_cnt, "non-degenerations", nd_cnt)

out.append("end Structurable.Deg\n")
open(os.path.join(root, "Structurable", "Section5TransRows.lean"), "w", encoding="utf-8").write("\n".join(out))

# ================= Proposition 30 =================
import itertools
src = open(os.path.join(root, "scripts", "gen_deg.py"), encoding="utf-8").read()
ns_ = {"__file__": os.path.join(root, "scripts", "gen_deg.py")}
exec(src[:src.index("# ---------------- parse")], ns_)
consts, mul, al = ns_["consts"], ns_["mul"], ns_["al"]
import sympy as sp
r = deg["reach21"]
NS = [n for n in r if n not in FAM]
ix = {n: i for i, n in enumerate(NS)}
def split(fn):
    return ("by\n  by_cases hβ0 : β = 0\n  · subst hβ0; exact " + fn("A19z") +
            "\n  by_cases hβ1 : β = -1\n  · subst hβ1; exact " + fn("A19m1") +
            "\n  exact " + fn("A19g") + "\n")
P = ["""import Structurable.Section5TransRows

/-!
# Proposition 30: the family `𝔄₁₉^α`

Generated by `scripts/gen_trans_lean.py`.  `BorelLemma K 2` is Lemma 27 ([bkpsv]); `OrbitBoundary K 2`
is the geometric input of the strict part of Lemma 26.  `dim 𝒪(μ) = 5 − dim Der̄(μ)` is the standard
formula recalled in the paper; it is not formalized, the statements are about `dim Der̄`.
-/

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Structurable.Deg

variable {K : Type*} [Field K] [CharZero K]

local instance : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective

/-! ### (A) -/

/-- (A) every member has `dim Der̄ = 2`, i.e. an orbit of dimension `5 − 2 = 3`. -/
theorem prop30_A_dim (α : K) : dimDer 2 (A19 K α) = 2 := A19_dimDer α

/-- (A) `𝔄₁₉^α → 𝔄₀₃` for all `α`. -/
theorem prop30_A_A03 (α : K) : Degen 2 (A19 K α) (A03 K) := A19_to_A03 α

/-- (A) `𝔄₁₉^α → 𝔄₀₂` iff `α ≠ 0`. -/
theorem prop30_A_A02 (α : K) : Degen 2 (A19 K α) (A02 K) ↔ α ≠ 0 :=
  ⟨fun h h0 => by subst h0; exact A19z_not_A02 h, A19_to_A02 α⟩

/-- (A) `𝔄₁₉^α → 𝔄₁₇` iff `α = 0`. -/
theorem prop30_A_A17 (hB : BorelLemma K 2) (α : K) : Degen 2 (A19 K α) (A17 K) ↔ α = 0 :=
  ⟨fun h => by_contra fun hα => A19_not_A17 hB α hα h, fun h0 => by subst h0; exact A19z_to_A17⟩

/-! ### (B) -/

/-- (B) `𝔄₂₀ → 𝔄₁₉^α` iff `α = -1`. -/
theorem prop30_B_A20 (hB : BorelLemma K 2) (α : K) : Degen 2 (A20 K) (A19 K α) ↔ α = -1 :=
  ⟨fun h => by_contra fun hα => A20_not_A19 hB α hα h, fun h0 => by subst h0; exact A20_to_A19m1⟩

/-- (B) `𝔄₂₄ → 𝔄₁₉^α` iff `α = 0`. -/
theorem prop30_B_A24 (hB : BorelLemma K 2) (α : K) : Degen 2 (A24 K) (A19 K α) ↔ α = 0 :=
  ⟨fun h => by_contra fun hα => A24_not_A19 hB α hα h, fun h0 => by subst h0; exact A24_to_A19z⟩

/-- (B) `𝔄₂₅ → 𝔄₁₉^α` iff `α = 0`. -/
theorem prop30_B_A25 (hB : BorelLemma K 2) (α : K) : Degen 2 (A25 K) (A19 K α) ↔ α = 0 :=
  ⟨fun h => by_contra fun hα => A25_not_A19 hB α hα h, fun h0 => by subst h0; exact A25_to_A19z⟩

/-- (B) different members do not degenerate to each other. -/
theorem prop30_B_fam (hO : OrbitBoundary K 2) (α β : K) (hne : α ≠ β) :
    ¬ Degen 2 (A19 K α) (A19 K β) := A19_eq_A19 hO α β hne
"""]
for X in NS:
    if X in ("A20", "A24", "A25"): continue
    P.append(f"/-- (B) `{X} ↛ 𝔄₁₉^β` for every `β`. -/\n"
             f"theorem prop30_B_{X} (hB : BorelLemma K 2) (hO : OrbitBoundary K 2) (β : K) :\n"
             f"    ¬ Degen 2 ({X} K) (A19 K β) := {split(lambda m: nd[(X, m)][0])}")
L = ["/-- (B) among the 24 algebras of Theorem 29, exactly `𝔄₂₀, 𝔄₂₄, 𝔄₂₅` degenerate to a member. -/",
     "theorem prop30_B (hB : BorelLemma K 2) (hO : OrbitBoundary K 2) :",
     f"    ∀ i : Fin {len(NS)}, (∃ β : K, Degen 2 (T21 (K := K) i) (A19 K β)) ↔",
     f"      i ∈ ({{{ix['A20']}, {ix['A24']}, {ix['A25']}}} : Finset (Fin {len(NS)})) := by",
     "  intro i; fin_cases i"]
for X in NS:
    if X == "A20": L.append("  · exact iff_of_true ⟨-1, A20_to_A19m1⟩ (by decide)")
    elif X in ("A24", "A25"): L.append(f"  · exact iff_of_true ⟨0, {X}_to_A19z⟩ (by decide)")
    else: L.append(f"  · exact iff_of_false (fun ⟨β, h⟩ => prop30_B_{X} hB hO β h) (by decide)")
P.append("\n".join(L) + "\n")

# (C)
P.append("""/-! ### (C) -/

/-- (C) every member lies in the closure of the union of the orbits. -/
theorem prop30_C_mem (β : K) : DegenSet 2 (Set.range (A19 K)) (A19 K β) :=
  degenSet_of_degen ⟨β, rfl⟩ (degen_refl 2 _)
""")
def e(i): return [1 if k == i else 0 for k in range(3)]
cfam = consts("A19", al)
def ident_witness(X):
    cX = consts(X)
    P_ = lambda c, a, b: mul(c, a, b)
    for idn, kinds in (("zeroL3", "VVV"), ("commH", "HH")):
        # must hold on the family
        def vals(c):
            res = []
            rng = [range(3) if k == "V" else range(2) for k in kinds]
            for combo in itertools.product(*rng):
                xs = [e(i) for i in combo]
                if idn == "zeroL3": v = P_(c, P_(c, xs[0], xs[1]), xs[2])
                else: v = [a - b for a, b in zip(P_(c, xs[0], xs[1]), P_(c, xs[1], xs[0]))]
                for m in range(3): res.append((combo, m, sp.expand(v[m])))
            return res
        assert all(v == 0 for _, _, v in vals(cfam))
        for combo, m, v in vals(cX):
            if v != 0: return idn, combo, m
    return None
L = ["/-- (C) the closure of the union of the orbits of the family contains, among the 24 algebras of",
     "Theorem 29, exactly `𝔄₀₁, 𝔄₀₂, 𝔄₀₃, 𝔄₀₄, 𝔄₁₇, 𝔄₁₈` (unconditional). -/",
     "theorem prop30_C :",
     f"    ∀ i : Fin {len(NS)}, DegenSet 2 (Set.range (A19 K)) (T21 (K := K) i) ↔",
     f"      i ∈ ({{{', '.join(str(ix[n]) for n in ('A01', 'A02', 'A03', 'A04', 'A17', 'A18'))}}} : Finset (Fin {len(NS)})) := by",
     "  intro i; fin_cases i"]
pos = {"A01": "degenSet_of_degen ⟨0, rfl⟩ (to_A01 _)", "A02": "degenSet_of_degen ⟨1, rfl⟩ (A19_to_A02 1 one_ne_zero)",
       "A03": "degenSet_of_degen ⟨0, rfl⟩ (A19_to_A03 0)", "A04": "A19fam_to_A04",
       "A17": "degenSet_of_degen ⟨0, rfl⟩ A19z_to_A17", "A18": "A19fam_to_A18"}
for X in NS:
    if X in pos:
        L.append(f"  · exact iff_of_true ({pos[X]}) (by decide)"); continue
    if dimv(X) < 2:
        pf = (f"not_degenSet_of_dimDer_lt (n := 2) (by rintro c ⟨α, rfl⟩; rw [A19_dimDer]) "
              f"(by rw [{X}_dimDer]; norm_num)")
    elif X in ("A15", "A16", "A21"):
        pf = f"A19_not_{X}"
    else:
        idn, combo, m = ident_witness(X)
        xs = "![" + ", ".join("![" + ", ".join("1" if k == i else "0" for k in range(3)) + "]" for i in combo) + "]"
        pf = (f"not_degenSet_of_ident {idn} (by rintro c ⟨α, rfl⟩; exact A19_{idn} α) {xs} "
              f"(by intro i; fin_cases i <;> first | trivial | (intro m hm; fin_cases m <;> simp_all)) {m} "
              f"(by norm_num [Ident.val, {idn}, Tm.ev, mulc, Fin.sum_univ_three, {X}])")
    P.append(f"/-- (C) `{X}` is not in the closure of the union of the orbits of the family. -/\n"
             f"theorem prop30_C_not_{X} : ¬ DegenSet 2 (Set.range (A19 K)) ({X} K) :=\n  {pf}\n")
    L.append(f"  · exact iff_of_false prop30_C_not_{X} (by decide)")
P.append("\n".join(L) + "\n")
for X in ("A04", "A18"):
    P.append(f"/-- (C) no member of the family degenerates to `{X}`. -/\n"
             f"theorem prop30_C_{X} (hB : BorelLemma K 2) (hO : OrbitBoundary K 2) (β : K) :\n"
             f"    ¬ Degen 2 (A19 K β) ({X} K) := {split(lambda m: nd[(m, X)][0])}")
P.append("end Structurable.Deg\n")
open(os.path.join(root, "Structurable", "Section5Prop30.lean"), "w", encoding="utf-8").write("\n".join(P))
print("Prop 30 written")
print("derived", len(derived), "missing", missing)
