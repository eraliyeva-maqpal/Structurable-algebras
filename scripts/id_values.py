"""Exact symbolic check (sympy) of the ID values printed in the proofs of
Theorem 12 (Th22, type (2,2)) and Theorem 15 (Th31, type (3,1)).

Run:  python -I scripts/id_values.py
Each printed value is compared with ID computed from the general table of the
paper under the normalisation stated for that case.  Basis indices 1..4 = e1..e4.
"""
import sympy as sp

def make(prod, s):
    """prod[(i,j)] = list of 4 coefficients of e_i e_j (i,j in 1..4); s = signs."""
    def mul(x, y):
        r = [0, 0, 0, 0]
        for i in range(4):
            if x[i] == 0: continue
            for j in range(4):
                if y[j] == 0: continue
                p = prod[(i + 1, j + 1)]
                for k in range(4):
                    r[k] += x[i] * y[j] * p[k]
        return [sp.expand(t) for t in r]
    def sg(x): return [s[i] * x[i] for i in range(4)]
    return mul, sg

def ID(mul, S, x, y, z, t):
    m = mul
    def add(*vs): return [sp.expand(sum(c)) for c in zip(*vs)]
    def neg(v): return [-c for c in v]
    L = [m(z, m(m(x, S(y)), t)), m(z, m(m(t, S(y)), x)), neg(m(z, m(m(t, S(x)), y))), m(m(m(x, S(y)), t), z),
         m(m(m(t, S(y)), x), z), neg(m(m(m(t, S(x)), y), z)), neg(m(m(m(x, S(y)), t), S(z))),
         neg(m(m(m(t, S(y)), x), S(z))), m(m(m(t, S(x)), y), S(z)), neg(m(m(x, S(y)), m(z, t))),
         neg(m(m(x, S(y)), m(t, z))), m(m(x, S(y)), m(t, S(z))), neg(m(m(m(z, t), S(y)), x)),
         neg(m(m(m(t, z), S(y)), x)), m(m(m(t, S(z)), S(y)), x), m(m(m(z, t), S(x)), y),
         m(m(m(t, z), S(x)), y), neg(m(m(m(t, S(z)), S(x)), y))]
    R = [m(m(m(z, x), S(y)), t), m(m(m(x, z), S(y)), t), neg(m(m(m(x, S(z)), S(y)), t)), m(m(t, S(y)), m(z, x)),
         m(m(t, S(y)), m(x, z)), neg(m(m(t, S(y)), m(x, S(z)))), neg(m(m(t, m(S(x), S(z))), y)),
         neg(m(m(t, m(S(z), S(x))), y)), m(m(t, m(z, S(x))), y), neg(m(m(x, m(S(y), z)), t)),
         neg(m(m(x, m(z, S(y))), t)), m(m(x, m(S(z), S(y))), t), neg(m(m(t, m(S(y), z)), x)),
         neg(m(m(t, m(z, S(y))), x)), m(m(t, m(S(z), S(y))), x), m(m(t, S(x)), m(S(z), y)),
         m(m(t, S(x)), m(y, S(z))), neg(m(m(t, S(x)), m(y, z)))]
    return add(add(*L), neg(add(*R)))

def e(i): v = [0, 0, 0, 0]; v[i - 1] = 1; return v

def unit_rows(prod):
    for i in range(1, 5):
        prod[(1, i)] = e(i); prod[(i, 1)] = e(i)

bad = 0
def check(label, mul, sg, quad, expected):
    global bad
    got = ID(mul, sg, *[e(i) for i in quad])
    diff = [sp.simplify(sp.expand(g - x)) for g, x in zip(got, expected)]
    ok = all(d == 0 for d in diff)
    if not ok: bad += 1
    print(("OK  " if ok else "BAD ") + label, "ID(e%d,e%d,e%d,e%d)" % quad, "" if ok else ("got " + str(got)))

# ---------------------------------------------------------------- Theorem 12
a, p3, q3, l33, l43, p4, q4, l34, l44, u1, u2, v1, v2, w1, w2, r3, r4, u, v, w = sp.symbols(
    "a p3 q3 l33 l43 p4 q4 l34 l44 u1 u2 v1 v2 w1 w2 r3 r4 u v w")
def t22(**sub):
    P = dict(a=a, p3=p3, q3=q3, l33=l33, l43=l43, p4=p4, q4=q4, l34=l34, l44=l44,
             u1=u1, u2=u2, v1=v1, v2=v2, w1=w1, w2=w2, r3=r3, r4=r4)
    P.update(sub); g = lambda k: P[k]
    prod = {}
    unit_rows(prod)
    prod[(2, 2)] = [g("a"), 0, 0, 0]
    prod[(2, 3)] = [g("p3"), g("q3"), g("l33"), g("l43")]
    prod[(3, 2)] = [-g("p3"), -g("q3"), g("l33"), g("l43")]
    prod[(2, 4)] = [g("p4"), g("q4"), g("l34"), g("l44")]
    prod[(4, 2)] = [-g("p4"), -g("q4"), g("l34"), g("l44")]
    prod[(3, 3)] = [g("u1"), g("u2"), 0, 0]
    prod[(4, 4)] = [g("v1"), g("v2"), 0, 0]
    prod[(3, 4)] = [g("w1"), g("w2"), g("r3"), g("r4")]
    prod[(4, 3)] = [g("w1"), g("w2"), -g("r3"), -g("r4")]
    return make(prod, [1, 1, -1, -1])

print("== Theorem 12, general")
M = t22()
check("gen", *M, (3, 1, 2, 2), [0, 0, -2 * (a - l33**2 - l34 * l43), 2 * l43 * (l33 + l44)])
check("gen", *M, (4, 1, 2, 2), [0, 0, 2 * l34 * (l33 + l44), -2 * (a - l34 * l43 - l44**2)])

print("== Theorem 12, Case 1: a=1, L=Id")
M = t22(a=1, l33=1, l43=0, l34=0, l44=1)
check("c1", *M, (2, 1, 3, 3), [0, 0, 2 * (p3 + q3), 0])
check("c1", *M, (1, 2, 3, 2), [2 * (3 * p3 - q3), -2 * (p3 - 3 * q3), 0, 0])
check("c1", *M, (2, 1, 4, 4), [0, 0, 0, 2 * (p4 + q4)])
check("c1", *M, (1, 2, 4, 2), [2 * (3 * p4 - q4), -2 * (p4 - 3 * q4), 0, 0])
M = t22(a=1, l33=1, l43=0, l34=0, l44=1, p3=0, q3=0, p4=0, q4=0)
check("c1 p=q=0", *M, (3, 2, 3, 1), [6 * (u1 - u2), -6 * (u1 - u2), 0, 0])
check("c1 p=q=0", *M, (4, 2, 4, 1), [6 * (v1 - v2), -6 * (v1 - v2), 0, 0])
check("c1 p=q=0", *M, (3, 1, 2, 4), [-4 * (w1 - w2), 4 * (w1 - w2), 0, 0])
M = t22(a=1, l33=1, l43=0, l34=0, l44=1, p3=0, q3=0, p4=0, q4=0, u1=u, u2=u, v1=v, v2=v, w1=w, w2=w)
check("c1 u,v,w", *M, (1, 3, 4, 3), [0, 0, 6 * (r3 * r4 + 2 * w), 6 * (r4**2 - 2 * u)])
check("c1 u,v,w", *M, (1, 4, 3, 4), [0, 0, 6 * (r3**2 - 2 * v), 6 * (r3 * r4 + 2 * w)])

print("== Theorem 12, Case 2: a=1, L=diag(1,-1)")
M = t22(a=1, l33=1, l43=0, l34=0, l44=-1)
check("c2", *M, (2, 1, 3, 3), [0, 0, 2 * (p3 + q3), 0])
check("c2", *M, (1, 2, 3, 2), [2 * (3 * p3 - q3), -2 * (p3 - 3 * q3), 0, 0])
check("c2", *M, (2, 1, 4, 4), [0, 0, 0, 2 * (p4 - q4)])
check("c2", *M, (1, 4, 2, 2), [2 * (3 * p4 + q4), 2 * (p4 + 3 * q4), 0, 0])
check("c2", *M, (3, 4, 2, 1), [0, 0, 4 * (p4 + q4), 2 * (p3 - q3 - 2 * r4)])
check("c2", *M, (4, 3, 2, 1), [0, 0, 2 * (p4 + q4 - 2 * r3), 4 * (p3 - q3)])
M = t22(a=1, l33=1, l43=0, l34=0, l44=-1, p3=0, q3=0, p4=0, q4=0)
check("c2 p=q=0", *M, (1, 3, 4, 3), [0, 0, 6 * (r3 * r4 + w1 + w2), 6 * (r4**2 - u1 + u2)])
check("c2 p=q=0", *M, (1, 4, 3, 4), [0, 0, 6 * (r3**2 - v1 - v2), 6 * (r3 * r4 + w1 - w2)])

print("== Theorem 12, Case 3: a=0, L=0")
M = t22(a=0, l33=0, l43=0, l34=0, l44=0)
check("c3", *M, (1, 3, 2, 2), [0, 2 * p3, 0, 0])
check("c3", *M, (1, 4, 2, 2), [0, 2 * p4, 0, 0])
M = t22(a=0, l33=0, l43=0, l34=0, l44=0, p3=0, p4=0)
check("c3 p=0", *M, (3, 2, 3, 1), [0, 6 * (q3**2 - u1), 0, 0])
check("c3 p=0", *M, (4, 2, 4, 1), [0, 6 * (q4**2 - v1), 0, 0])
check("c3 p=0", *M, (3, 1, 2, 4), [0, -4 * (q3 * q4 - w1), 0, 0])
check("c3 p=0", *M, (1, 3, 4, 3), [0, 0, 6 * (r3 * r4 + w1), 6 * (r4**2 - u1)])
check("c3 p=0", *M, (1, 4, 3, 4), [0, 0, 6 * (r3**2 - v1), 6 * (r3 * r4 + w1)])
check("c3 p=0", *M, (4, 4, 4, 1), [0, 8 * q4 * v2, 0, 0])
check("c3 p=0", *M, (3, 4, 3, 1), [8 * (r3 * u1 + r4 * w1), 8 * (q3 * w2 + r3 * u2 + r4 * w2),
                                   -6 * (r3 * r4 + w1), -6 * (r4**2 - u1)])
check("c3 p=0", *M, (4, 4, 3, 1), [-2 * (r3 * w1 + r4 * v1), 2 * (q3 * v2 + 3 * q4 * w2 - r3 * w2 - r4 * v2), 0, 0])

print("== Theorem 12, Case 4: a=0, L=N")
M = t22(a=0, l33=0, l43=0, l34=1, l44=0)
check("c4", *M, (1, 3, 2, 2), [0, 2 * p3, 0, 0])
check("c4", *M, (1, 2, 4, 2), [6 * p3, -2 * (p4 - 3 * q3), 0, 0])
check("c4", *M, (3, 4, 2, 1), [0, 0, 2 * (2 * p4 + q3 + r4), 2 * p3])
check("c4", *M, (4, 3, 2, 1), [0, 0, 2 * (p4 + 2 * q3 - r4), 4 * p3])
check("c4", *M, (4, 4, 2, 1), [0, 0, 2 * (3 * q4 - r3), 2 * (3 * p4 - r4)])
check("c4", *M, (2, 1, 4, 4), [0, 0, 2 * (q4 + 5 * r3), 2 * (p4 + 5 * r4)])
check("c4", *M, (3, 2, 3, 1), [6 * p3 * q3, 6 * (q3**2 - u1), 0, 0])
check("c4", *M, (1, 3, 4, 3), [0, 0, 6 * (r3 * r4 - u2 + w1), 6 * (r4**2 - u1)])
check("c4", *M, (1, 4, 3, 4), [0, 0, 6 * (r3**2 - v1 + w2), 6 * (r3 * r4 + w1)])

# ---------------------------------------------------------------- Theorem 15
A = sp.symbols("al1:7"); B = sp.symbols("be1:7"); G = sp.symbols("ga1:7"); lam = sp.Symbol("lam")
p, q, r, d = sp.symbols("p q r d")
def t31(**sub):
    P = {}
    for i in range(6):
        P["a%d" % (i + 1)] = A[i]; P["b%d" % (i + 1)] = B[i]; P["g%d" % (i + 1)] = G[i]
    P["lam"] = lam
    P.update(sub); g = lambda k: P[k]
    prod = {}
    unit_rows(prod)
    prod[(2, 2)] = [g("a1"), g("b1"), g("g1"), 0]
    prod[(2, 3)] = [g("a2"), g("b2"), g("g2"), g("lam")]
    prod[(3, 2)] = [g("a2"), g("b2"), g("g2"), -g("lam")]
    prod[(3, 3)] = [g("a3"), g("b3"), g("g3"), 0]
    prod[(2, 4)] = [g("a4"), g("b4"), g("g4"), 0]
    prod[(4, 2)] = [-g("a4"), -g("b4"), -g("g4"), 0]
    prod[(3, 4)] = [g("a5"), g("b5"), g("g5"), 0]
    prod[(4, 3)] = [-g("a5"), -g("b5"), -g("g5"), 0]
    prod[(4, 4)] = [g("a6"), g("b6"), g("g6"), 0]
    return make(prod, [1, 1, 1, -1])
al1, al2, al3, al4, al5, al6 = A; be1, be2, be3, be4, be5, be6 = B; ga1, ga2, ga3, ga4, ga5, ga6 = G
c1 = dict(lam=1, b6=0, g6=0, a4=0, a5=0, a1=ga4, a3=-be5)   # Case 1 after Lemma 13

print("== Theorem 15, Case 1(a): K = K1")
M = t31(**c1, g1=1, b1=0, b2=0, b3=0, g2=0, g3=0)
check("1a", *M, (1, 4, 2, 2), [2 * ga4 * (al2 + be4), 2 * be5, 2 * (be4 + ga5), 0])
check("1a", *M, (2, 2, 2, 2), [3 * be5, 3 * al2 - 5 * be4, -8 * ga4, 0])
check("1a", *M, (4, 3, 2, 1), [-2 * (al2 * be4 + al6 - be5 * ga4), 0, 0, 2 * (al2 - ga5)])

print("== Theorem 15, Case 1(b): K = K2")
M = t31(**c1, b1=1, g2=-1, b2=0, b3=0, g1=0, g3=0)
check("1b", *M, (1, 4, 2, 2), [2 * ga4 * (al2 + be4), 4 * be4, 0, 0])
check("1b", *M, (1, 4, 3, 3), [2 * be5 * (al2 - ga5), 0, -2 * be5, 0])
check("1b", *M, (4, 2, 3, 1), [-2 * (al2 * ga5 - al6 + be5 * ga4), 0, 4 * ga5, 2 * (al2 + be4)])
M = t31(**c1, b1=1, g2=-1, b2=0, b3=0, g1=0, g3=0, b4=0, b5=0, g5=0, a2=0, a6=0)
check("1b reduced", *M, (2, 2, 3, 2), [0, 0, 2 * (4 * ga4 - 3), 0])

print("== Theorem 15, Case 1(c): K = K3")
M = t31(**c1, g1=1, b3=1, b1=0, b2=0, g2=0, g3=0)
check("1c", *M, (1, 2, 3, 4), [2 * (al2 * be4 - al2 * ga5 + 2 * al6 - 2 * be5 * ga4), 2 * ga4, -2 * be5, 0])
check("1c", *M, (1, 4, 2, 2), [2 * ga4 * (al2 + be4), 2 * be5, 2 * (be4 + ga5), 0])
check("1c", *M, (2, 2, 3, 3), [2 * (al2 * ga5 - al6 + be5 * ga4), 0, 2 * be5, 2 * (al2 - ga5)])
check("1c", *M, (2, 2, 2, 2), [3 * be5, 3 * al2 - 5 * be4 - 3, -8 * ga4, 0])

print("== Theorem 15, Case 1(d): K = K0")
M = t31(**c1, b1=0, b2=0, b3=0, g1=0, g2=0, g3=0)
check("1d", *M, (3, 2, 3, 2), [2 * al2 * (be4 + ga5), 0, 0, -2 * (be4 + ga5)])
check("1d", *M, (2, 2, 3, 3), [2 * (al2 * ga5 - al6 + be5 * ga4), 0, 0, 2 * (al2 - ga5)])

print("== Theorem 15, Case 2: lambda = 0")
c2 = dict(lam=0, a1=0, a3=0, a4=0, a5=0)
M = t31(**c2)
check("2", *M, (4, 2, 3, 1), [-2 * al2 * ga5, -2 * (be1 * be5 + be2 * be4 + be2 * ga5 + be5 * ga2),
                              -2 * (be2 * ga4 + be5 * ga1 + 2 * ga2 * ga5), 2 * al2])
# (c)(iii): Psi = diag(1,-1), e2e2 = p e3, e3e3 = q e2, e2e3 = 0, z0 = 0, alpha6 = 1
M = t31(**c2, a2=0, b4=1, g4=0, b5=0, g5=-1, b1=0, g1=p, b2=0, g2=0, b3=q, g3=0, a6=1, b6=0, g6=0)
check("2c(iii)", *M, (2, 2, 2, 3), [0, 0, 3 * p**2 * q, 0])
check("2c(iii)", *M, (2, 3, 3, 3), [0, 3 * p * q**2, 0, 0])
# (d): Psi(e2) = 0, Psi(e3) = e2; e2e2 = 0, e2e3 = r e2, e3e3 = -r e3 + q e2, z0 = d e2, alpha6 = 0
M = t31(**c2, a2=0, b4=0, g4=0, b5=1, g5=0, b1=0, g1=0, b2=r, g2=0, b3=q, g3=-r, a6=0, b6=d, g6=0)
check("2d", *M, (3, 3, 2, 3), [0, 6 * r**3, 0, 0])

# general identities for x, y in H0 (alpha2 = 0), giving (R1)-(R3)
x2, x3, y2, y3 = sp.symbols("x2 x3 y2 y3")
M = t31(**c2, a2=0)
mul, sg = M
X = [0, x2, x3, 0]; Y = [0, y2, y3, 0]
def lin(v, w, c=1): return [sp.expand(a_ + c * b_) for a_, b_ in zip(v, w)]
def scal(c, v): return [sp.expand(c * t) for t in v]
E4 = e(4); z = [al6, be6, ga6, 0]; z0 = [0, be6, ga6, 0]
def chk(label, got, exp):
    global bad
    ok = all(sp.expand(g_ - x_) == 0 for g_, x_ in zip(got, exp))
    if not ok: bad += 1
    print(("OK  " if ok else "BAD ") + label, "" if ok else got)
chk("R1: ID(e1,e4,x,y) = 2(Psi(xy)+Psi(x)y)", ID(mul, sg, e(1), E4, X, Y),
    scal(2, lin(mul(mul(X, Y), E4), mul(mul(X, E4), Y))))
chk("R2: ID(e1,x,e4,e4) = -6(xz - Psi^2 x)", ID(mul, sg, e(1), X, E4, E4),
    scal(-6, lin(mul(X, z), mul(mul(X, E4), E4), -1)))
chk("R3: ID(e4,e4,e4,e1) = 8 Psi(z0)", ID(mul, sg, E4, E4, E4, e(1)), scal(8, mul(z0, E4)))

# (e): Psi = 0
M = t31(**c2, a2=0, b4=0, g4=0, b5=0, g5=0)
mul, sg = M
def assoc(u, v, w): return lin(mul(mul(u, v), w), mul(u, mul(v, w)), -1)
A223 = assoc(e(2), e(2), e(3)); A332 = assoc(e(3), e(3), e(2))
chk("2e: ID(e2,e2,e2,e2) = -3 ga1 (e2,e2,e3)", ID(mul, sg, e(2), e(2), e(2), e(2)), scal(-3 * ga1, A223))
chk("2e: ID(e2,e4,e2,e4) = ga6 (e2,e2,e3)", ID(mul, sg, e(2), e(4), e(2), e(4)), scal(ga6, A223))
chk("2e: ID(e2,e4,e3,e4) = -be6 (e2,e2,e3)", ID(mul, sg, e(2), e(4), e(3), e(4)), scal(-be6, A223))
chk("2e: ID(e3,e3,e3,e3) = -3 be3 (e3,e3,e2)", ID(mul, sg, e(3), e(3), e(3), e(3)), scal(-3 * be3, A332))

print("\nmismatches:", bad)
