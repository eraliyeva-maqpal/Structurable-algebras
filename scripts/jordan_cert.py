"""Rem 20 (C): certificates.
(a) ID(x,y,z,t) with sigma = id, modulo commutativity, as a Z-combination of
    Jlin(a,c,d,y) = sum over orderings (x1,x2,x3) of (a,c,d) of ((x1 x2) y) x3 - (x1 x2)(y x3).
(b) the Jordan identity J(a,b) = ((a a) b) a - (a a)(b a) as a combination of specializations of ID
    with arguments in {a, b, 1} (unit), modulo commutativity.
"""
import itertools
import sympy as sp

ONE = '1'

def M(u, v):
    if u == ONE: return v
    if v == ONE: return u
    return tuple(sorted((u, v), key=repr))

def mulP(p, q):
    r = {}
    for a, ca in p.items():
        for b, cb in q.items():
            m = M(a, b); r[m] = r.get(m, 0) + ca*cb
    return {k: v for k, v in r.items() if v}

def addP(*ps, coeffs=None):
    r = {}
    for i, p in enumerate(ps):
        c = 1 if coeffs is None else coeffs[i]
        for k, v in p.items(): r[k] = r.get(k, 0) + c*v
    return {k: v for k, v in r.items() if v}

def var(s): return {s: 1}

def m(*args):
    # left-nested product helper not used
    pass

def Tp(z, w): return mulP(z, w)  # sigma = id: z w + w z - w z
def Vp(x, y, w):
    return addP(mulP(mulP(x, y), w), mulP(mulP(w, y), x), mulP(mulP(w, x), y), coeffs=[1, 1, -1])
def SP(X, Y, Z, T):
    return addP(Tp(Z, Vp(X, Y, T)), Vp(X, Y, Tp(Z, T)), Vp(Tp(Z, X), Y, T), Vp(X, Tp(Z, Y), T),
                coeffs=[1, -1, -1, 1])
def ID(x, y, z, t):
    return SP(*map(var, (x, y, z, t)))
def Jlin(a, c, d, y):
    Y = var(y)
    ps, cs = [], []
    for x1, x2, x3 in itertools.permutations((a, c, d)):
        X1, X2, X3 = map(var, (x1, x2, x3))
        ps.append(mulP(mulP(mulP(X1, X2), Y), X3)); cs.append(1)
        ps.append(mulP(mulP(X1, X2), mulP(Y, X3))); cs.append(-1)
    return addP(*ps, coeffs=cs)

def solve(target, gens):
    keys = sorted({k for g in gens for k in g} | set(target), key=repr)
    A = sp.Matrix([[g.get(k, 0) for g in gens] for k in keys])
    b = sp.Matrix([target.get(k, 0) for k in keys])
    lam = sp.symbols(f'l0:{len(gens)}')
    sol = sp.linsolve((A, b), lam)
    if not sol: return None
    s = list(sol)[0]
    s = [sp.nsimplify(v.subs({l: 0 for l in lam})) for v in s]
    return s

# (a)
V = ('x', 'y', 'z', 't')
target = ID(*V)
gens, labels = [], []
for p in itertools.permutations(V):
    a, c, d, y = p
    if not (repr(a) < repr(c) < repr(d)): continue
    gens.append(Jlin(a, c, d, y)); labels.append(p)
s = solve(target, gens)
print('(a)', [(labels[i], v) for i, v in enumerate(s) if v] if s is not None else None)

# (b)
J = addP(mulP(mulP(mulP(var('a'), var('a')), var('b')), var('a')),
         mulP(mulP(var('a'), var('a')), mulP(var('b'), var('a'))), coeffs=[1, -1])
gens, labels = [], []
for args in itertools.product(('a', 'b', ONE), repeat=4):
    if sorted(a for a in args if a != ONE) != ['a', 'a', 'a', 'b']: continue
    g = ID(*args)
    if g: gens.append(g); labels.append(args)
s = solve(J, gens)
print('(b)', [(labels[i], v) for i, v in enumerate(s) if v] if s is not None else None)
