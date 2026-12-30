"""Generate Structurable/Section4G2.lean: K(A24) is a homomorphic image of Serre's g2.

Chevalley generators from scripts/lie_iso.json (lie_iso.py), reordered to Mathlib's
CartanMatrix.G2 = !![2,-3;-1,2]; relations and a spanning certificate are checked here in exact
arithmetic and then in Lean by `decide +kernel`.
"""
import json, os, re, sys
from fractions import Fraction as Fr
from math import lcm
import sympy as sp

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'scripts'))
import lie_iso as LI

n, cG, T0, den = LI.load_tab('A24')
C = [[[0] * n for _ in range(n)] for _ in range(n)]  # integer table (ext of T0)
for a in range(n):
    for b in range(n):
        if a < b:
            for (k, v) in T0[a][b]:
                C[a][b][k] += v; C[b][a][k] -= v


def brZ(v, w):
    r = [0] * n
    for a in range(n):
        if v[a] == 0: continue
        for b in range(n):
            if w[b] == 0: continue
            for k in range(n):
                if C[a][b][k]: r[k] += v[a] * w[b] * C[a][b][k]
    return r


def parse(s):
    m = re.fullmatch(r'\((.*)\+(.*)i\)', s)
    assert Fr(m.group(2)) == 0
    return Fr(m.group(1))


d = json.load(open(os.path.join(ROOT, 'scripts', 'lie_iso.json')))['A24']
A = [[parse(x) for x in r] for r in d['A']]
perm = [1, 0]  # Mathlib index i <-> ours perm[i]
CM = [[2, -3], [-1, 2]]
assert all(A[perm[i]][perm[j]] == CM[i][j] for i in range(2) for j in range(2))


def intvec(vs):
    v = [parse(x) for x in vs]
    q = 1
    for x in v: q = lcm(q, x.denominator)
    return [int(x * q) for x in v], q


H = [intvec(d['H'][perm[i]]) for i in range(2)]
E = [intvec(d['E'][perm[i]]) for i in range(2)]
F = [intvec(d['F'][perm[i]]) for i in range(2)]


def iszero(v): return all(x == 0 for x in v)


def comb(*terms):
    r = [0] * n
    for c, v in terms:
        for k in range(n): r[k] += c * v[k]
    return r


# relation checks (same shape as Serre.relOK)
for i in range(2):
    for j in range(2):
        (hi, qhi), (hj, _) = H[i], H[j]
        (ei, qei), (ej, qej) = E[i], E[j]
        (fi, qfi), (fj, qfj) = F[i], F[j]
        assert iszero(brZ(hi, hj))
        if i == j:
            assert iszero(comb((qhi, brZ(ei, fi)), (-(qei * qfi * den), hi)))
        else:
            assert iszero(brZ(ei, fj))
        assert iszero(comb((1, brZ(hi, ej)), (-(CM[i][j] * qhi * den), ej)))
        assert iszero(comb((1, brZ(hi, fj)), (CM[i][j] * qhi * den, fj)))
        m = max(0, -CM[i][j])
        x = brZ(ei, ej)
        for _ in range(m): x = brZ(ei, x)
        assert iszero(x)
        x = brZ(fi, fj)
        for _ in range(m): x = brZ(fi, x)
        assert iszero(x)
print('Serre relations OK')

gl = [E[0][0], E[1][0], F[0][0], F[1][0]]
W, g, par = [], [], []


def rank(vs):
    return sp.Matrix(vs).rank() if vs else 0


for a in range(4):
    if rank(W + [gl[a]]) > len(W):
        W.append(gl[a]); g.append(a); par.append(None)
front = list(range(len(W)))
while len(W) < n and front:
    new = []
    for p in front:
        for a in range(4):
            u = brZ(gl[a], W[p])
            if not iszero(u) and rank(W + [u]) > len(W):
                W.append(u); g.append(a); par.append(p); new.append(len(W) - 1)
                if len(W) == n: break
        if len(W) == n: break
    front = new
assert len(W) == n
M = sp.Matrix(W).T  # n x m
Minv = M.inv()
R, D = [], []
for k in range(n):
    col = [Fr(int(sp.Rational(x).p), int(sp.Rational(x).q)) for x in Minv[:, k]]  # e_k = sum col_s W_s
    Dk = 1
    for x in col: Dk = lcm(Dk, x.denominator)
    R.append([(s, int(x * Dk)) for s, x in enumerate(col) if x != 0]); D.append(Dk)
    chk = comb(*[(c, W[s]) for s, c in R[-1]])
    assert chk == [Dk if t == k else 0 for t in range(n)]
print('spanning OK')


def sl(v): return '[' + ', '.join('(%d, %d)' % (k, x) for k, x in enumerate(v) if x != 0) + ']'


L = []
L.append('''import Structurable.Section4Serre
import Structurable.Section4Prop17

/-!
# Proposition 17 (B): `K(A24)` and Serre's `g₂`

Chevalley generators of `K(A24)` satisfying the Serre relations of Mathlib's Cartan matrix
`CartanMatrix.G₂` (kernel-checked); hence Mathlib's `LieAlgebra.g₂ K`
(`= Matrix.ToLieAlgebra K CartanMatrix.G₂`) maps onto `K(A24)`. That `g₂` has dimension `14`
(Serre's theorem) is not in Mathlib; under this explicit hypothesis the map is an isomorphism.
Data: `scripts/lie_iso.py`, `scripts/gen_g2.py`.
-/

namespace Structurable.G2

open SC Serre AKData AK

set_option maxRecDepth 100000
''')
L.append('def A24_S : SData 14 where')
L.append('  hv := ![%s]' % ', '.join(sl(H[i][0]) for i in range(2)))
L.append('  ev := ![%s]' % ', '.join(sl(E[i][0]) for i in range(2)))
L.append('  fv := ![%s]' % ', '.join(sl(F[i][0]) for i in range(2)))
L.append('  qh := ![%s]' % ', '.join(str(H[i][1]) for i in range(2)))
L.append('  qe := ![%s]' % ', '.join(str(E[i][1]) for i in range(2)))
L.append('  qf := ![%s]\n' % ', '.join(str(F[i][1]) for i in range(2)))
L.append('theorem A24_rel : relOK A24_tab A24_S CartanMatrix.G₂ = true := by decide +kernel\n')
L.append('def A24_span : SpanCert 14 where')
L.append('  m := %d' % n)
L.append('  g := ![%s]' % ', '.join(str(x) for x in g))
L.append('  par := ![%s]' % ', '.join('none' if p is None else 'some %d' % p for p in par))
L.append('  W := ![%s]' % ',\n    '.join(sl(w) for w in W))
L.append('  R := ![%s]' % ',\n    '.join('[' + ', '.join('(%d, %d)' % (s, c) for s, c in r) + ']' for r in R))
L.append('  D := ![%s]\n' % ', '.join(str(x) for x in D))
L.append('theorem A24_span_ok : A24_span.ok A24_tab A24_S = true := by decide +kernel\n')
L.append('''variable (K : Type) [Field K] [CharZero K]

/-- Serre's `g₂` maps onto `K(A24)`. -/
theorem A24_g2_surj : ∃ f : LieAlgebra.g₂ K →ₗ⁅K⁆ (akModel .A24).t.L (0 : K),
    Function.Surjective f :=
  ⟨qhom A24_tab A24_S CartanMatrix.G₂ K A24_rel,
    qhom_surjective A24_tab A24_S CartanMatrix.G₂ A24_rel A24_span A24_span_ok⟩

/-- `K(A24) ≅ g₂`, given Serre's theorem `dim g₂ = 14` as an explicit hypothesis. -/
theorem A24_iso_g2 (hfin : Module.Finite K (LieAlgebra.g₂ K))
    (hdim : Module.finrank K (LieAlgebra.g₂ K) ≤ 14) :
    Nonempty (LieAlgebra.g₂ K ≃ₗ⁅K⁆ (akModel .A24).t.L (0 : K)) := by
  obtain ⟨f, hf⟩ := A24_g2_surj K
  have hL : Module.finrank K ((akModel .A24).t.L (0 : K)) = 14 :=
    Module.finrank_fin_fun K
  have hle : Module.finrank K ((akModel .A24).t.L (0 : K)) ≤
      Module.finrank K (LieAlgebra.g₂ K) :=
    LinearMap.finrank_le_finrank_of_surjective (f := (f : LieAlgebra.g₂ K →ₗ[K] _)) hf
  have heq : Module.finrank K (LieAlgebra.g₂ K) =
      Module.finrank K ((akModel .A24).t.L (0 : K)) := by omega
  have hinj : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (f : LieAlgebra.g₂ K →ₗ[K] _)) heq).2 hf
  exact ⟨LieEquiv.ofBijective f ⟨hinj, hf⟩⟩

end Structurable.G2
''')
open(os.path.join(ROOT, 'Structurable', 'Section4G2.lean'), 'w', encoding='utf8', newline='\n').write('\n'.join(L))
print('written', len(W))
