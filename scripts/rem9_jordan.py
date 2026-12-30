"""Find a Z-combination of instances of identity (1) with trivial involution, in a
commutative unital nonassociative algebra, that equals 3 * ((x*x)*(x*t) - x*((x*x)*t)).
Monomials: '1', 'x', 't', or a sorted pair (a, b)."""
import itertools, sympy as sp

def mul(a, b):
    if a == '1': return b
    if b == '1': return a
    return tuple(sorted((a, b), key=repr))

def lmul(p, q):  # polynomials: dict monomial -> int
    r = {}
    for a, ca in p.items():
        for b, cb in q.items():
            m = mul(a, b); r[m] = r.get(m, 0) + ca * cb
    return {k: v for k, v in r.items() if v}

def add(*ps):
    r = {}
    for c, p in ps:
        for k, v in p.items(): r[k] = r.get(k, 0) + c * v
    return {k: v for k, v in r.items() if v}

def M(m): return {m: 1}
T = lambda z, w: lmul(z, w)
V = lambda x, y, w: add((1, lmul(lmul(x, y), w)), (1, lmul(lmul(w, y), x)), (-1, lmul(lmul(w, x), y)))
def E(x, y, z, t):
    return add((1, T(z, V(x, y, t))), (-1, V(x, y, T(z, t))), (-1, V(T(z, x), y, t)), (1, V(x, T(z, y), t)))

one, x, t = M('1'), M('x'), M('t')
xx = lmul(x, x); xt = lmul(x, t)
args = {'1': one, 'x': x, 't': t, 'xx': xx, 'xt': xt}
inst = []
for a, b, c, d in itertools.product(args, repeat=4):
    e = E(args[a], args[b], args[c], args[d])
    # keep instances of degree 4 in x,t with t once
    if e: inst.append(((a, b, c, d), e))
target = add((3, lmul(xx, xt)), (-3, lmul(x, lmul(xx, t))))
mons = sorted({m for _, e in inst for m in e} | set(target), key=repr)
A = sp.Matrix([[e.get(m, 0) for _, e in inst] for m in mons])
bvec = sp.Matrix([target.get(m, 0) for m in mons])
sol, params = A.gauss_jordan_solve(bvec)
sol = sol.subs({p: 0 for p in params})
for (lab, _), c in zip(inst, sol):
    if c != 0: print(lab, c)
