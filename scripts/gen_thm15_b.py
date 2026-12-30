# Part 2 of gen_thm15.py (executed in its namespace).

# =============================================================================================
# Case 2(e): Ψ = 0.  The commutative multiplication K on ℋ₀ and z = e₄e₄ = a6 e₁ + b6 e₂ + g6 e₃
# =============================================================================================
FZ = F2k(b4=0, g4=0, b5=0, g5=0)


def FZk(**k):
    return FZ.subst_many({a: str(b) for a, b in k.items()})


a6, b6, g6 = SY['a6'], SY['b6'], SY['g6']
b1, g3 = SY['b1'], SY['g3']

# --- canonical forms of K, z free ---------------------------------------------------------------
NF = {
    'N0': FZk(b1=0, b2=0, b3=0, g1=0, g2=0, g3=0),
    'N1': FZk(b1=0, b2=0, b3=0, g1=1, g2=0, g3=0),
    'N2': FZk(b1=1, b2=0, b3=0, g1=0, g2=0, g3=0),
    'N3': FZk(b1=1, b2=0, b3=0, g1=0, g2=1, g3=0),
    'N4': FZk(b1=1, b2=0, b3=0, g1=0, g2=0, g3=1),
    'L11': FZk(b1=1, b2=0, b3=0, g1=0, g2='1/2', g3=0),
}

# N0: z ∈ ℋ₀ (a6 = 0); z = 0 → A01, else z = e₂ → A02
pf = P(BK, NF['N0'])
pf.solve([('a6', 0)])
t_ = pf.tab
P(BK, t_.subst_many({'b6': '0', 'g6': '0'})).final('cZ_A01', spec_final('A01'), sp.eye(4))
P(BK, t_).final('cZ_A02a', spec_final('A02'), H(b6, g6, 0, 1, 1), hyps='(hb : b6 ≠ 0)')
P(BK, t_.subst('b6', '0')).final('cZ_A02b', spec_final('A02'), H(0, g6, 1, 0, 1), hyps='(hg : g6 ≠ 0)')
for l in ['by_cases hb : b6 = 0',
          '· subst hb',
          '  by_cases hg : g6 = 0',
          '  · subst hg; exact Cl.spec (by simp [L31]) cZ_A01',
          '  · exact Cl.spec (by simp [L31]) (cZ_A02b hg)',
          '· exact Cl.spec (by simp [L31]) (cZ_A02a hb)']:
    pf.say(l)
theorem('cZ_N0', NF['N0'], pf.lines, '`K = 0`.')

# N1: e₂e₂ = e₃; z = g6 e₃; g6 = ρ² → e₄' = e₄/ρ
pf = P(BK, NF['N1'])
pf.solve([('a6', 0), ('b6', 0)])
t_ = pf.tab
P(BK, t_.subst('g6', '0')).final('cZ_A03', spec_final('A03'), sp.eye(4))
P(BK, t_.subst('g6', 'ρ^2')).final('cZ_A04', spec_final('A04'), H(1, 0, 0, 1, 1 / SY['ρ']),
                                    hyps='(hr : ρ ≠ 0)')
for l in ['by_cases hg : g6 = 0',
          '· subst hg; exact Cl.spec (by simp [L31]) cZ_A03',
          '· obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_eq_mul_self g6',
          '  have hr : ρ ≠ 0 := by rintro rfl; apply hg; linear_combination hρ',
          '  have e1 : g6 = ρ^2 := by linear_combination hρ',
          '  subst e1',
          '  exact Cl.spec (by simp [L31]) (cZ_A04 hr)']:
    pf.say(l)
theorem('cZ_N1', NF['N1'], pf.lines, '`K = 𝒩₁`.')

# N2: e₂e₂ = e₂; z = g6 e₃ → e₃' = g6 e₃
pf = P(BK, NF['N2'])
pf.solve([('a6', 0), ('b6', 0)])
t_ = pf.tab
P(BK, t_.subst('g6', '0')).final('cZ_A05', spec_final('A05'), sp.eye(4))
P(BK, t_).final('cZ_A06', spec_final('A06'), H(1, 0, 0, g6, 1), hyps='(hg : g6 ≠ 0)')
for l in ['by_cases hg : g6 = 0',
          '· subst hg; exact Cl.spec (by simp [L31]) cZ_A05',
          '· exact Cl.spec (by simp [L31]) (cZ_A06 hg)']:
    pf.say(l)
theorem('cZ_N2', NF['N2'], pf.lines, '`K = 𝒩₂`.')

# N3: e₂ unit of ℋ₀, e₃² = 0; z = a6 (e₁ - e₂)
pf = P(BK, NF['N3'])
pf.solve([('g6', 0), ('b6', '-a6')])
t_ = pf.tab
P(BK, t_.subst('a6', '0')).final('cZ_A07', spec_final('A07'), sp.eye(4))
P(BK, t_.subst('a6', 'ρ^2')).final('cZ_A08', spec_final('A08'), H(1, 0, 0, 1, 1 / SY['ρ']),
                                    hyps='(hr : ρ ≠ 0)')
for l in ['by_cases hg : a6 = 0',
          '· subst hg; exact Cl.spec (by simp [L31]) cZ_A07',
          '· obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_eq_mul_self a6',
          '  have hr : ρ ≠ 0 := by rintro rfl; apply hg; linear_combination hρ',
          '  have e1 : a6 = ρ^2 := by linear_combination hρ',
          '  subst e1',
          '  exact Cl.spec (by simp [L31]) (cZ_A08 hr)']:
    pf.say(l)
theorem('cZ_N3', NF['N3'], pf.lines, '`K = 𝒩₃`.')

# N4: e₂, e₃ orthogonal idempotents; z = a6 (e₁ - e₂ - e₃)
pf = P(BK, NF['N4'])
pf.solve([('b6', '-a6'), ('g6', '-a6')])
t_ = pf.tab
P(BK, t_.subst('a6', '0')).final('cZ_A09', spec_final('A09'), sp.eye(4))
P(BK, t_.subst('a6', 'ρ^2')).final('cZ_A10', spec_final('A10'), H(1, 0, 0, 1, 1 / SY['ρ']),
                                    hyps='(hr : ρ ≠ 0)')
for l in ['by_cases hg : a6 = 0',
          '· subst hg; exact Cl.spec (by simp [L31]) cZ_A09',
          '· obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_eq_mul_self a6',
          '  have hr : ρ ≠ 0 := by rintro rfl; apply hg; linear_combination hρ',
          '  have e1 : a6 = ρ^2 := by linear_combination hρ',
          '  subst e1',
          '  exact Cl.spec (by simp [L31]) (cZ_A10 hr)']:
    pf.say(l)
theorem('cZ_N4', NF['N4'], pf.lines, '`K = 𝒩₄`.')

# L11: xy = ℓ(x)y + ℓ(y)x with ℓ(e₂) = 1/2, ℓ(e₃) = 0: z = 0
pf = P(BK, NF['L11'])
pf.solve([('a6', 0), ('b6', 0), ('g6', 0)])
pf.final('cZ_A11', spec_final('A11'), sp.eye(4))
theorem('cZ_L11', NF['L11'], pf.lines, '`ℋ₀` not associative: `A₁₁`.')

# --- reduction of K to the canonical forms ------------------------------------------------------
Z1 = FZk(g1=0)


def via_thm(pf, name, fam_key, M, hyps='', args=''):
    pf.via(name, NF[fam_key], M, f'cZ_{fam_key}', hyps=hyps, args=args)


# Z1 with b1 = 1 (e₂e₂ = e₂ + γ… after g1 = 0)
Z1a = Z1.subst('b1', '1')
b2_, b3_, g2_ = SY['b2'], SY['b3'], SY['g2']
pf = P(BK, Z1a)
pf.factor_split('g2 * (g2 - 1) * (2 * g2 - 1)', g2_ * (g2_ - 1) * (2 * g2_ - 1), None)
# g2 = 0
pa = P(BK, Z1a.subst('g2', '0'))
pa.solve([('b3', 'b2^2 - b2*g3')])
ta = pa.tab
qa = P(BK, ta.subst('g3', '0'))
via_thm(qa, 'cZ_n2a', 'N2', H(1, 0, -b2_, 1, 1))
qb = P(BK, ta)
via_thm(qb, 'cZ_n4a', 'N4', H(1, 0, -b2_ / g3, 1 / g3, 1), hyps='(hg : g3 ≠ 0)', args='hg')
pa.say('by_cases hg : g3 = 0')
pa.say('· subst hg')
pa.lines += ['    ' + l[2:] for l in qa.lines]
pa.lines += ['  · ' + qb.lines[0][2:]] + ['    ' + l[2:] for l in qb.lines[1:]]
# g2 = 1
pb = P(BK, Z1a.subst('g2', '1'))
pb.solve([('b2', 0)])
tb = pb.tab
rho = SY['ρ']
qa = P(BK, tb.subst('b3', '-g3^2/4'))
via_thm(qa, 'cZ_n3', 'N3', H(1, 0, -g3 / 2, 1, 1))
qb = P(BK, tb.subst('b3', 'ρ^2 - g3^2/4'))
# idempotents f± = (e₂ ± y/ρ)/2 with y = e₃ - (g3/2) e₂
via_thm(qb, 'cZ_n4b', 'N4', H(q(1, 2) - g3 / (4 * rho), 1 / (2 * rho), q(1, 2) + g3 / (4 * rho), -1 / (2 * rho), 1),
        hyps='(hr : ρ ≠ 0)', args='hr')
pb.say('by_cases hd : b3 + g3^2/4 = 0')
pb.say('· have e1 : b3 = -g3^2/4 := by linear_combination hd')
pb.say('  subst e1')
pb.lines += ['    ' + l[2:] for l in qa.lines]
pb.say('· obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_eq_mul_self (b3 + g3^2/4)')
pb.say('  have hr : ρ ≠ 0 := by rintro rfl; apply hd; linear_combination hρ')
pb.say('  have e1 : b3 = ρ^2 - g3^2/4 := by linear_combination hρ')
pb.say('  subst e1')
pb.lines += ['    ' + l[2:] for l in qb.lines]
# g2 = 1/2
pc = P(BK, Z1a.subst('g2', '1/2'))
pc.solve([('b2', 'g3/2'), ('b3', 0)])
via_thm(pc, 'cZ_l11a', 'L11', H(1, 0, -g3, 1, 1))
pf.say('rcases mul_eq_zero.1 hsplit with hs | hs')
pf.say('· rcases mul_eq_zero.1 hs with hs | hs')
pf.say('  · subst hs')
pf.lines += ['      ' + l[2:] for l in pa.lines]
pf.say('  · have e1 : g2 = 1 := by linear_combination hs')
pf.say('    subst e1')
pf.lines += ['      ' + l[2:] for l in pb.lines]
pf.say('· have e1 : g2 = 1/2 := by linear_combination (1/2 : K) * hs')
pf.say('  subst e1')
pf.lines += ['    ' + l[2:] for l in pc.lines]
theorem('cZ_Z1a', Z1a, pf.lines, '`Ψ = 0`, `e₂e₂ = e₂`.')

# Z1 with b1 = 0 (e₂e₂ = 0)
Z1b = Z1.subst('b1', '0')
pf = P(BK, Z1b)
pf.solve([('g2', 'pow0')])
tz = pf.tab
# b2 = 0 (a theorem used twice)
Z1b0 = tz.subst('b2', '0')
p0 = P(BK, Z1b0)
q0 = P(BK, Z1b0.subst_many({'g3': '0', 'b3': '0'}))
via_thm(q0, 'cZ_n0', 'N0', sp.eye(4))
q1 = P(BK, Z1b0.subst('g3', '0'))
via_thm(q1, 'cZ_n1', 'N1', H(0, 1, b3_, 0, 1), hyps='(hb : b3 ≠ 0)', args='hb')
q2 = P(BK, Z1b0)
via_thm(q2, 'cZ_n2b', 'N2', H(b3_ / g3 ** 2, 1 / g3, 1, 0, 1), hyps='(hg : g3 ≠ 0)', args='hg')
for l in ['by_cases hg : g3 = 0',
          '· subst hg',
          '  by_cases hb : b3 = 0',
          '  · subst hb']:
    p0.say(l)
p0.lines += ['      ' + l[2:] for l in q0.lines]
p0.lines += ['    · ' + q1.lines[0][2:]] + ['      ' + l[2:] for l in q1.lines[1:]]
p0.lines += ['  · ' + q2.lines[0][2:]] + ['    ' + l[2:] for l in q2.lines[1:]]
theorem('cZ_Z1b0', Z1b0, p0.lines, '`Ψ = 0`, `e₂e₂ = 0`, `e₂e₃ = γe₃`.')
pf.factor_split('b2 * (2 * b2 - g3) * (b2 - g3)', b2_ * (2 * b2_ - g3) * (b2_ - g3), None)
# g3 = 2 b2
pe = P(BK, tz.subst('g3', '2*b2'))
try:
    pe.kill('b3', b2_, 'hb')
except AssertionError:
    pe.kill('b3', b2_ ** 2, '(pow_ne_zero 2 hb)')
qe = P(BK, pe.tab)
via_thm(qe, 'cZ_l11b', 'L11', H(0, 1 / (2 * b2_), 1, 0, 1), hyps='(hb : b2 ≠ 0)', args='hb')
# g3 = b2
pg = P(BK, tz.subst('g3', 'b2'))
via_thm(pg, 'cZ_n3b', 'N3', H(-b3_ / b2_ ** 2, 1 / b2_, 1, 0, 1), hyps='(hb : b2 ≠ 0)', args='hb')
pf.say('rcases mul_eq_zero.1 hsplit with hs | hs')
pf.say('· rcases mul_eq_zero.1 hs with hs | hs')
pf.say('  · subst hs; exact cZ_Z1b0 h')
pf.say('  · have e1 : g3 = 2*b2 := by linear_combination -hs')
pf.say('    subst e1')
pf.say('    by_cases hb : b2 = 0')
pf.say('    · subst hb; exact cZ_Z1b0 h')
pf.lines += ['      · ' + pe.lines[0][2:]] + ['        ' + l[2:] for l in pe.lines[1:]]
pf.lines += ['        ' + l[2:] for l in qe.lines]
pf.say('· have e1 : g3 = b2 := by linear_combination -hs')
pf.say('  subst g3')
pf.say('  by_cases hb : b2 = 0')
pf.say('  · subst hb; exact cZ_Z1b0 h')
pf.lines += ['    · ' + pg.lines[0][2:]] + ['      ' + l[2:] for l in pg.lines[1:]]
theorem('cZ_Z1b', Z1b, pf.lines, '`Ψ = 0`, `e₂e₂ = 0`.')

# Z1: b1 ≠ 0 → scaling e₂' = e₂/b1
pf = P(BK, Z1)
pf.say('by_cases hb : b1 = 0')
pf.say('· subst hb; exact cZ_Z1b h')
pq = P(BK, Z1)
pq.via('cZ_sc', Z1a, H(1 / b1, 0, 0, 1, 1), 'cZ_Z1a', hyps='(hb : b1 ≠ 0)', args='hb')
pf.lines += ['  · ' + pq.lines[0][2:]]
theorem('cZ_Z1', Z1, pf.lines, '`Ψ = 0`, `e₂e₂ ∈ 𝔽e₂`.')

# FZ: a root of the cubic form det(x, x²) (g1 = 0)
g1_ = SY['g1']
pf = P(BK, FZ)
pq = P(BK, FZ.subst('b3', '0'))
pq.via('cZ_swap', Z1, H(0, 1, 1, 0, 1), 'cZ_Z1')
tr = P(BK, FZ.subst('g1', 'b3*t^3 - (g3 - 2*b2)*t^2 - (2*g2 - b1)*t'))
tr.via('cZ_root', Z1, H(1, SY['t'], 0, 1, 1), 'cZ_Z1')
for l in ['by_cases hg : g1 = 0',
          '· subst hg; exact cZ_Z1 h',
          '· by_cases hb : b3 = 0',
          '  · subst hb',
          '    ' + pq.lines[0][2:],
          '  · obtain ⟨t, ht⟩ := cubic_root (a := -b3) (b := g3 - 2*b2) (c := 2*g2 - b1) (d := g1) (neg_ne_zero.2 hb)',
          '    have e1 : g1 = b3*t^3 - (g3 - 2*b2)*t^2 - (2*g2 - b1)*t := by linear_combination ht',
          '    subst e1',
          '    ' + tr.lines[0][2:]]:
    pf.say(l)
theorem('c2_Z', FZ, pf.lines, 'Case 2(e): `Ψ = 0`.')

# =============================================================================================
# Normal form of Ψ (up to Ψ ↦ c·gΨg⁻¹)
# =============================================================================================
FC = F2k(b4=0, g4=1)
b4_, g4_, b5_, g5_ = SY['b4'], SY['g4'], SY['b5'], SY['g5']
# C: Ψ(e₂) = e₃, Ψ(e₃) = b5 e₂ + g5 e₃
pf = P(BK, FC)
# disc ≠ 0: b5 = (δ² - g5²)/4, ν± = (g5 ± δ)/2, v± = (ν± - g5, 1)
d_ = SY['δ']
src = FC.subst('b5', '(δ^2 - g5^2)/4')
nup, num = (g5_ + d_) / 2, (g5_ - d_) / 2
pa = P(BK, src)
pa.via('cP_d1', FD, H(nup - g5_, 1, num - g5_, 1, 1 / nup), 'c2_D',
       hyps='(hd : δ ≠ 0) (hn : g5 + δ ≠ 0)', args='hd hn')
src2 = src.subst('g5', '-δ')
pb = P(BK, src2)
nup2, num2 = 0, -d_
pb.via('cP_d2', FD, H(num2 + d_, 1, nup2 + d_, 1, 1 / num2), 'c2_D', hyps='(hd : δ ≠ 0)', args='hd')
# disc = 0: b5 = -g5²/4; g5 = 0 → N; g5 ≠ 0 → J
pc = P(BK, FC.subst_many({'b5': '0', 'g5': '0'}))
pc.via('cP_n', FN, H(0, 1, 1, 0, 1), 'c2_N')
pdj = P(BK, FC.subst('b5', '-g5^2/4'))
pdj.via('cP_j', FJ, H(1, 0, -1, 2 / g5_, 2 / g5_), 'c2_J', hyps='(hg : g5 ≠ 0)', args='hg')
for l in ['by_cases hD : g5^2 + 4*b5 = 0',
          '· by_cases hg : g5 = 0',
          '  · subst hg',
          '    have e1 : b5 = 0 := by linear_combination (1/4 : K) * hD',
          '    subst e1',
          '    ' + pc.lines[0][2:],
          '  · have e1 : b5 = -g5^2/4 := by linear_combination (1/4 : K) * hD',
          '    subst e1',
          '    ' + pdj.lines[0][2:],
          '· obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_eq_mul_self (g5^2 + 4*b5)',
          '  have hd : δ ≠ 0 := by rintro rfl; apply hD; linear_combination hδ',
          '  have e1 : b5 = (δ^2 - g5^2)/4 := by linear_combination (1/4 : K) * hδ',
          '  subst e1',
          '  by_cases hn : g5 + δ = 0',
          '  · have e2 : g5 = -δ := by linear_combination hn',
          '    subst e2',
          '    ' + pb.lines[0][2:],
          '  · ' + pa.lines[0][2:]]:
    pf.say(l)
theorem('c2_C', FC, pf.lines, '`Ψ` with a cyclic vector `e₂` (companion form).')

# F2: reduction of Ψ
pf = P(BK, F2)
pa = P(BK, F2)
pa.via('cP_c1', FC, H(1, 0, b4_, g4_, 1), 'c2_C', hyps='(hg : g4 ≠ 0)', args='hg')
pb = P(BK, F2.subst('g4', '0'))
pb.via('cP_c2', FC, H(0, 1, b5_, g5_, 1), 'c2_C', hyps='(hb : b5 ≠ 0)', args='hb')
pc = P(BK, F2.subst_many({'g4': '0', 'b5': '0'}))
pc.via('cP_c3', FC, H(1, 1, b4_, g5_, 1), 'c2_C', hyps='(hn : b4 ≠ g5)', args='hn')
pdd = P(BK, F2.subst_many({'g4': '0', 'b5': '0', 'g5': 'b4'}))
pdd.via('cP_sc', FD, H(1, 0, 0, 1, 1 / b4_), 'c2_D', hyps='(hb : b4 ≠ 0)', args='hb')
for l in ['by_cases hg : g4 = 0',
          '· subst hg',
          '  by_cases hb : b5 = 0',
          '  · subst hb',
          '    by_cases hn : b4 = g5',
          '    · subst g5',
          '      by_cases h0 : b4 = 0',
          '      · subst h0; exact c2_Z h',
          '      · ' + pdd.lines[0][2:].replace('(cP_sc hb)', '(cP_sc h0)'),
          '    · ' + pc.lines[0][2:],
          '  · ' + pb.lines[0][2:],
          '· ' + pa.lines[0][2:]]:
    pf.say(l)
theorem('c2_F2', F2, pf.lines, 'Case 2 on the family `F2` (`α₁ = … = α₅ = 0`).')

# general λ = 0
pf = P(BK, t2g)
pf.solve([('a4', 0), ('a5', 0), ('a1', 0), ('a3', 0), ('a2', 0)])
pf.say('exact c2_F2 h')
theorem('case2', t2g, pf.lines, '**Case 2** (`λ = 0`).')

# =============================================================================================
# Shape of an adapted table of type (3,1), stage 1 and Theorem 15
# =============================================================================================
POS = {'a1': (1, 1, 0), 'a2': (1, 2, 0), 'a3': (2, 2, 0), 'a4': (1, 3, 0), 'a5': (2, 3, 0),
       'a6': (3, 3, 0), 'b1': (1, 1, 1), 'b2': (1, 2, 1), 'b3': (2, 2, 1), 'b4': (1, 3, 1),
       'b5': (2, 3, 1), 'b6': (3, 3, 1), 'g1': (1, 1, 2), 'g2': (1, 2, 2), 'g3': (2, 2, 2),
       'g4': (1, 3, 2), 'g5': (2, 3, 2), 'g6': (3, 3, 2), 'lam': (1, 2, 3), 'm1': (1, 3, 3),
       'm2': (2, 3, 3)}
csym = {n: sp.Symbol('c%d%d%d' % POS[n]) for n in POS}
c0 = prod31b([csym[n] for n in names31], [csym['m1'], csym['m2']])
lines = []
for i in N4:
    for j in N4:
        for k in N4:
            val = c0[i][j][k]
            if i == 0:
                lines.append(f'  · exact (hl {j} {k}).trans (by simp [T31b, prod31b, prod31])')
                continue
            if j == 0:
                lines.append(f'  · exact (hr {i} {k}).trans (by simp [T31b, prod31b, prod31])')
                continue
            if val == sp.Symbol(f'c{i}{j}{k}'):
                lines.append('  · rfl')
                continue
            vl = re.sub(r'c(\d)(\d)(\d)', r'c \1 \2 \3', sp.sstr(val))
            sk, si, sj = S31[k], S31[i], S31[j]
            if i == j:
                assert sk == -1 and val == 0, (i, j, k, val)
                lines.append(f'  · have p := parity hinv {i} {j} {k}')
                lines.append('    simp only [hs0, hs1, hs2, hs3] at p')
                lines.append(f'    show c {i} {j} {k} = 0')
                lines.append('    linear_combination (-1/2 : K) * p')
            else:
                coef = sk * si * sj
                assert sp.expand(val - coef * sp.Symbol(f'c{j}{i}{k}')) == 0, (i, j, k, val)
                lines.append(f'  · have p := parity hinv {j} {i} {k}')
                lines.append('    simp only [hs0, hs1, hs2, hs3] at p')
                lines.append(f'    show c {i} {j} {k} = {vl}')
                lines.append(f'    linear_combination ({lean_expr(-si * sj)}) * p')
SHAPE = '\n'.join(('    · ' + l[4:]) if l.startswith('  · ') else ('      ' + l[4:]) for l in lines)
FIELDS = ', '.join('c %d %d %d' % POS[n] for n in names31)

FIXED = f'''
/-! ## Generalities -/

/-- An isomorphism transports the involution property. -/
theorem isInvolution_of_iso {{A B : Type*}} [NonUnitalNonAssocRing A] [Module K A]
    [NonUnitalNonAssocRing B] [Module K B] {{σA : A →ₗ[K] A}} {{σB : B →ₗ[K] B}}
    (φ : IsoInv σA σB) (h : IsInvolution σA) : IsInvolution σB where
  invol y := by
    obtain ⟨x, rfl⟩ := φ.toLinearEquiv.surjective y
    rw [← φ.map_invol', ← φ.map_invol', h.invol]
  antimul y y' := by
    obtain ⟨x, rfl⟩ := φ.toLinearEquiv.surjective y
    obtain ⟨x', rfl⟩ := φ.toLinearEquiv.surjective y'
    rw [← φ.map_mul', ← φ.map_invol', h.antimul, φ.map_mul', φ.map_invol', φ.map_invol']

/-- The involution `sig t` is anti-multiplicative on the basis. -/
theorem parity {{n : ℕ}} {{t : Table K n}} (hinv : IsInvolution (sig t)) (i j k : Fin n) :
    t.s k * t.c i j k = t.s i * t.s j * t.c j i k := by
  have := congrArg (fun x => coord x k) (hinv.antimul (e i) (e j))
  simp only [coord_sig, coord_mul, coord_mul', coord_e] at this
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
  linear_combination this

/-- A root of a cubic polynomial over an algebraically closed field. -/
theorem cubic_root {{a b c d : K}} (ha : a ≠ 0) : ∃ t : K, a * t^3 + b * t^2 + c * t + d = 0 := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root
    (Polynomial.C a * Polynomial.X ^ 3 + Polynomial.C b * Polynomial.X ^ 2 +
      Polynomial.C c * Polynomial.X + Polynomial.C d)
    (by rw [Polynomial.degree_cubic ha]; norm_num)
  exact ⟨t, by simpa [Polynomial.IsRoot] using ht⟩

/-! ## The shape of an adapted table of type `(3,1)` (Lemma `decomp`) -/

theorem shape31 (c : Fin 4 → Fin 4 → Fin 4 → K) (s : Fin 4 → K)
    (hs0 : s 0 = 1) (hs1 : s 1 = 1) (hs2 : s 2 = 1) (hs3 : s 3 = -1)
    (hl : ∀ j k, c 0 j k = if j = k then 1 else 0) (hr : ∀ i k, c i 0 k = if i = k then 1 else 0)
    (hinv : IsInvolution (sig (⟨c, s⟩ : Table K 4))) :
    (⟨c, s⟩ : Table K 4) = T31b ⟨{FIELDS}⟩ (c 1 3 3) (c 2 3 3) := by
  unfold T31b
  congr 1
  · funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k
{SHAPE}
  · funext i
    fin_cases i <;> simp [hs0, hs1, hs2, hs3]
'''

V = ' '.join(names31)
VL = ', '.join(names31)
FINAL = f'''
/-! ## Theorem 15 -/

theorem of_T31b {{{V} m1 m2 : K}}
    (h : ∀ x y z w : TAlg (T31b ⟨{VL}⟩ m1 m2), ID (sig (T31b ⟨{VL}⟩ m1 m2)) x y z w = 0) :
    Cl (T31b ⟨{VL}⟩ m1 m2) := by
  by_cases hl : lam = 0
  · subst hl
    exact Cl.of_iso st1_eq (case2 (st1_eq.ID_zero h))
  · exact Cl.of_iso (st1_ne hl) (case1 ((st1_ne hl).ID_zero h))

/-- **Theorem 15 for tables.** An adapted table of type `(3,1)` (unit `e₁`, `e₁, e₂, e₃ ∈ ℋ`,
`e₄ ∈ 𝒮`) of a structurable algebra is isomorphic to one of `A₀₁, …, A₂₄` (`A₁₄^α`). -/
theorem thm15_table (t : Table K 4) (hs : ∀ i, t.s i = if (i : ℕ) < 3 then 1 else -1)
    (hl : ∀ (i : Fin 4) j k, (i : ℕ) = 0 → t.c i j k = if j = k then 1 else 0)
    (hr : ∀ i (j : Fin 4) k, (j : ℕ) = 0 → t.c i j k = if i = k then 1 else 0)
    (hinv : IsInvolution (sig t)) (hID : ∀ x y z w : TAlg t, ID (sig t) x y z w = 0) :
    Cl t := by
  obtain ⟨c, s⟩ := t
  have ht := shape31 c s (by simpa using hs 0) (by simpa using hs 1) (by simpa using hs 2)
    (by simpa using hs 3) (fun j k => hl 0 j k rfl) (fun i k => hr i 0 k rfl) hinv
  rw [ht] at hID ⊢
  exact of_T31b hID

end Structurable.Th31C

namespace Structurable

open Module TAlg Th31C

/-- **Theorem 15** (`Th31`, completeness). Let `K` be an algebraically closed field of
characteristic `0` (the paper: `ℂ`). Every `4`-dimensional unital structurable algebra over `K`
of type `(3,1)` is isomorphic to one of `A₀₁, …, A₁₃, A₁₄^α, A₁₅, …, A₂₄`. -/
theorem thm15 {{K : Type*}} [Field K] [CharZero K] [IsAlgClosed K] {{A : Type*}} [NonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]
    (hA : finrank K A = 4) {{σ : A →ₗ[K] A}} (hS : IsStructurable σ) (htype : type σ = (3, 1)) :
    (∃ S ∈ L31, Nonempty (IsoInv σ (sig (S.tableK K)))) ∨
      ∃ α : K, Nonempty (IsoInv σ (sig (A14 α))) := by
  have hh : finrank K (herm σ) = 3 := congrArg Prod.fst htype
  have h1 : (1 : A) ≠ 0 := by
    intro h10
    have : ∀ x : A, x = 0 := fun x => by rw [← mul_one x, h10, mul_zero]
    have : finrank K A = 0 := by
      rw [finrank_eq_zero_iff]
      intro x; exact ⟨1, one_ne_zero, by rw [this (1 • x)]⟩
    omega
  obtain ⟨t, hs, hl, hr, ⟨φ⟩⟩ := exists_iso_table hS.1 hA hh (by norm_num) h1
  have hID := φ.ID_zero ((isStructurable_iff_ID hS.1).1 hS)
  rcases thm15_table t hs hl hr (isInvolution_of_iso φ hS.1) hID with ⟨S, hS', ⟨ψ⟩⟩ | ⟨α, ⟨ψ⟩⟩
  · exact Or.inl ⟨S, hS', ⟨φ.trans ψ⟩⟩
  · exact Or.inr ⟨α, ⟨φ.trans ψ⟩⟩

end Structurable
'''

L31 = ', '.join(f'Paper.A{i:02d}' for i in range(1, 25) if i != 14)
CL = f'''
/-! ## The conclusion: one of the algebras of Theorem 7 of type `(3,1)` -/

/-- The algebras `A₀₁, …, A₂₄` of Theorem 7 other than the family `A₁₄^α`. -/
def L31 : List Spec := [{L31}]

/-- `t` is isomorphic to one of `A₀₁, …, A₂₄` or to some `A₁₄^α`. -/
def Cl (t : Table K 4) : Prop :=
  (∃ S ∈ L31, Nonempty (IsoInv (sig t) (sig (S.tableK K)))) ∨
    ∃ α : K, Nonempty (IsoInv (sig t) (sig (A14 α)))

theorem Cl.of_iso {{t t' : Table K 4}} (φ : IsoInv (sig t) (sig t')) (h : Cl t') : Cl t := by
  rcases h with ⟨S, hS, ⟨ψ⟩⟩ | ⟨α, ⟨ψ⟩⟩
  · exact Or.inl ⟨S, hS, ⟨φ.trans ψ⟩⟩
  · exact Or.inr ⟨α, ⟨φ.trans ψ⟩⟩

theorem Cl.spec {{t : Table K 4}} {{S : Spec}} (hS : S ∈ L31)
    (h : Nonempty (IsoInv (sig t) (sig (S.tableK K)))) : Cl t := Or.inl ⟨S, hS, h⟩

theorem Cl.a14 {{t : Table K 4}} (α : K) (h : Nonempty (IsoInv (sig t) (sig (A14 α)))) : Cl t :=
  Or.inr ⟨α, h⟩
'''

HDR = '''set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.show false
'''

iso_file = '''import Structurable.Section2Complete
import Structurable.Section2Lem31
import Structurable.Section2
import Structurable.Section5Prop23
import Structurable.Section5Prop23b

''' + HDR + '\n' + '''
/-!
# Theorem 15, completeness: the changes of basis (generated by `scripts/gen_thm15.py`)

Each definition is one change of basis of the proof of Theorem 15, given by the rows of an
invertible matrix (`isoOfVecs`); the theorems ending in an algebra name end at an algebra of
the list of Theorem 7.
-/

namespace Structurable.Th31C

open TAlg

variable {K : Type*} [Field K] [CharZero K]

/-- The general table with the coefficients `μ₂ = m1`, `μ₃ = m2` of `e₄` in `e₂e₄`, `e₃e₄`. -/
def prod31b (P : P31 K) (m1 m2 : K) : Fin 4 → Fin 4 → Fin 4 → K := fun i j k =>
  if ((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) ∧ k = 3 then m1
  else if ((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) ∧ k = 3 then m2 else prod31 P i j k

def T31b (P : P31 K) (m1 m2 : K) : Table K 4 := ⟨prod31b P m1 m2, ![1, 1, 1, -1]⟩

/-- A row of Theorem 7 as an explicit table. -/
lemma tab_eq (S : Spec) (T : Fin 4 → Fin 4 → Fin 4 → ℚ) (hT : ∀ i j k, S.table.c i j k = T i j k) :
    S.tableK K = ⟨fun i j k => ((T i j k : ℚ) : K), fun i => if (i : ℕ) < S.h then 1 else -1⟩ := by
  unfold Spec.tableK Table.map
  congr 1
  · funext i j k
    rw [hT]
    rfl
  · funext i
    simp only [Spec.table, Spec.sZ]
    split_ifs <;> simp

''' + '\n'.join(GI.out) + '\nend Structurable.Th31C\n'

main_file = '''import Structurable.Section2Thm15Iso

''' + HDR + '''
/-!
# Theorem 15 (`Th31`), completeness (generated by `scripts/gen_thm15.py`)

The proof of the paper, step by step (each `c31_fN` is one coordinate of one value
`ID(eᵢ,eⱼ,e_k,e_l)`):
* `shape31` — the shape of an adapted table (Lemma `decomp`); `of_T31b` — the shifts
  `eᵢ ↦ eᵢ - μᵢe₁` and `λ ∈ {0, 1}`;
* `case1` (`λ = 1`): Lemma 13, the normal form of `K` (Lemma 14: `c1_F1`, `c1_b3`) and the
  cases `K₁` (`A₂₂`), `K₂` (`A₂₃`), `K₃'` (`A₂₄`), `K = 0` (`A₁₉`, `A₂₀`, `A₂₁`);
* `case2` (`λ = 0`): the normal form of `Ψ` (`c2_F2`, `c2_C`) and the cases `Ψ = J`
  (impossible), `diag(1, μ)` (`A₁₅`–`A₁₈`), `N` (`A₁₂`, `A₁₃`, `A₁₄^α`), `0` (`A₀₁`–`A₁₁`);
* `thm15_table`, `thm15`.
-/

namespace Structurable.Th31C

open TAlg

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
''' + CL + FIXED + '\n' + '\n'.join(G.out) + FINAL

open(os.path.join(ROOT, 'Structurable', 'Section2Thm15Iso.lean'), 'w', encoding='utf-8').write(iso_file)
open(os.path.join(ROOT, 'Structurable', 'Section2Thm15.lean'), 'w', encoding='utf-8').write(main_file)
print('isos', sum(1 for l in GI.out if l.startswith(('noncomputable def', 'theorem'))), 'facts', BK.n)
