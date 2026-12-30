"""K(A14^α): basis B(α) = B0 + α B1, structure constants C0 + α C1, spanning data and an abelian ideal,
all with the parameter α symbolic (exact, sympy).  Output: scripts/a14_ak.json"""
import os, sys, json, itertools
import sympy as sp
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import ak_cert as A

al = sp.Symbol('a')
c = [[[0] * 4 for _ in range(4)] for _ in range(4)]
for i in range(4):
    for j in range(4):
        for k in range(4):
            if i == 0: c[i][j][k] = 1 if j == k else 0
            elif j == 0: c[i][j][k] = 1 if i == k else 0
c[2][2][1] = 1; c[2][3][1] = 1; c[3][2][1] = -1; c[3][3][1] = al
s = [1, 1, 1, -1]
Al = A.Alg(c, s, 1)
ZV, ZM, E = A.ZV, A.ZM, A.E


def P(i, j):
    return [sp.expand(x) for x in A.flat((ZV, ZV, Al.Vm(E(i), E(j)), A.msc(-1, Al.Vm(E(j), E(i))), ZV, ZV))]


lab = [("sm", 3)] + [("am", i) for i in range(4)] + [("L0", 0, j) for j in range(4)] + \
      [("ap", i) for i in range(4)] + [("sp", 3)]
B = []
for l in lab:
    if l[0] == "sm": B.append(A.flat((E(3), ZV, ZM, ZM, ZV, ZV)))
    elif l[0] == "am": B.append(A.flat((ZV, E(l[1]), ZM, ZM, ZV, ZV)))
    elif l[0] == "L0": B.append(P(0, l[2]))
    elif l[0] == "ap": B.append(A.flat((ZV, ZV, ZM, ZM, E(l[1]), ZV)))
    else: B.append(A.flat((ZV, ZV, ZM, ZM, ZV, E(3))))
n = len(B)
B = [[sp.expand(x) for x in b] for b in B]
for b in B:
    for x in b:
        assert sp.degree(x, al) <= 1 if x != 0 else True
B0 = [[int(x.subs(al, 0)) for x in b] for b in B]
B1 = [[int(sp.expand(x).coeff(al, 1)) for x in b] for b in B]
# α-free coordinates
free = [r for r in range(48) if all(B1[k][r] == 0 for k in range(n))]
Bm0 = sp.Matrix(B0).T
_, piv = Bm0.extract(free, list(range(n))).T.rref()
crd = [free[p] for p in piv]
assert len(crd) == n
Sub = sp.Matrix([[B0[k][r] for k in range(n)] for r in crd])
Sinv = Sub.inv()
BmS = sp.Matrix(B).T


def coords(v):
    coef = Sinv * sp.Matrix([v[r] for r in crd])
    coef = coef.applyfunc(sp.expand)
    assert (BmS * coef - sp.Matrix(v)).applyfunc(sp.expand).is_zero_matrix
    return list(coef)


C = [[None] * n for _ in range(n)]
for a in range(n):
    for b in range(n):
        v = A.br(Al, A.unflat(B[a]), A.unflat(B[b])) if False else None
        u, w = A.unflat(B[a]), A.unflat(B[b])
        x1, x2 = A.flat(A.brh2(Al, u, w)), A.flat(A.brh2(Al, w, u))
        v = [sp.expand((p - q) / 2) for p, q in zip(x1, x2)]
        C[a][b] = coords(v)
den = 1
for a in range(n):
    for b in range(n):
        for x in C[a][b]:
            x = sp.expand(x)
            assert sp.degree(x, al) <= 1 if x != 0 else True
            for t in (x.subs(al, 0), x.coeff(al, 1)):
                den = sp.ilcm(den, sp.fraction(sp.Rational(t))[1])
C0 = [[[int(den * sp.expand(x).subs(al, 0)) for x in C[a][b]] for b in range(n)] for a in range(n)]
C1 = [[[int(den * sp.expand(x).coeff(al, 1)) for x in C[a][b]] for b in range(n)] for a in range(n)]
# spanning: qd * P(i,j) = sum (Q0 + α Q1) B
L0idx = [k for k, l in enumerate(lab) if l[0] == "L0"]
QP = {}
qd = 1
for i in range(4):
    for j in range(4):
        q = coords(P(i, j))
        assert all(q[k] == 0 for k in range(n) if k not in L0idx)
        QP[(i, j)] = q
        for x in q:
            x = sp.expand(x)
            assert sp.degree(x, al) <= 1 if x != 0 else True
            for t in (x.subs(al, 0), x.coeff(al, 1)):
                qd = sp.ilcm(qd, sp.fraction(sp.Rational(t))[1])
Q0 = {k: [int(qd * sp.expand(x).subs(al, 0)) for x in v] for k, v in QP.items()}
Q1 = {k: [int(qd * sp.expand(x).coeff(al, 1)) for x in v] for k, v in QP.items()}
# Lie algebra over Q(α): abelian ideal
Cs = [[[sp.expand(x) for x in C[a][b]] for b in range(n)] for a in range(n)]


def brv(v, w):
    out = [0] * n
    for a in range(n):
        if v[a] == 0: continue
        for b in range(n):
            if w[b] == 0: continue
            for k in range(n):
                out[k] += v[a] * w[b] * Cs[a][b][k]
    return [sp.expand(x) for x in out]


G = sp.Matrix(n, n, lambda i, j: sp.expand(sum(Cs[j][m][k] * Cs[i][k][m] for m in range(n) for k in range(n))))
print("Killing rank (generic):", G.rank(), " det:", sp.factor(G.det()))
R = [list(v) for v in G.nullspace()]
V = sp.Matrix(R).rref()[0]
V = [list(V.row(i)) for i in range(V.rows) if any(x != 0 for x in V.row(i))]
while True:
    W = [brv(x, y) for x in V for y in V]
    W = [w for w in W if any(t != 0 for t in w)]
    if not W: break
    M = sp.Matrix(W).rref()[0]
    V = [list(M.row(i)) for i in range(M.rows) if any(x != 0 for x in M.row(i))]
print("abelian ideal dim", len(V))
for v in V: print([sp.simplify(x) for x in v])
json.dump(dict(n=n, lab=lab, B0=B0, B1=B1, crd=crd, den=int(den), C0=C0, C1=C1, qd=int(qd),
               Q0={f"{i},{j}": v for (i, j), v in Q0.items()}, Q1={f"{i},{j}": v for (i, j), v in Q1.items()},
               V=[[str(x) for x in v] for v in V]),
          open(os.path.join(here, "a14_ak.json"), "w"))
print("n", n, "den", den, "qd", qd, "crd", crd)
