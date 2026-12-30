"""Prop 17: data for the Lean model of K(A) (exactly the bracket of Section4AK.lean).

Elements of E = S~ x A~ x (End A x End A) x A x S are tuples (sm, am, T, Te, ap, sp) (S-parts stored as
4-vectors).  Over the field, with c = cZ / D, one = e_0, the doubled half-bracket is
  brh2(u, w) = psi(u.ap, w.ap)                              -> sp
             + psi(u.am, w.am)                              -> sm
             + 2 (V(u.ap, w.am), -V(w.am, u.ap))             -> (T, Te)
             + 2 u.sp * w.am                                -> ap
             + 2 u.sm * w.ap                                -> am
             + (V(1, t s) - V(s, t), -V(t s, 1) + V(t, s))   -> (T, Te)   (s = u.sp, t = w.sm)
             + 2 u.T w.ap -> ap,  2 u.Te w.am -> am
             + psi(u.T w.sp, 1) + psi(w.sp, u.T 1)          -> sp
             + psi(u.Te w.sm, 1) + psi(w.sm, u.Te 1)        -> sm
             + 2 (u.T w.T, u.Te w.Te)                       -> (T, Te)
and br = (brh2(u, w) - brh2(w, u)) / 2.
Integer version (Lean `brZ`): D^3 * br2 evaluated with cZ, each term multiplied by the power of D
that its degree in c leaves over.

Basis of K(A) (integer vectors): sm = e_i (i >= h), am = e_i, L0 = (VZ(e_i,e_j), -VZ(e_j,e_i)) for
chosen pairs, ap = e_i, sp = e_i (i >= h).  Structure constants: brZ(b_a, b_b) = 2 D^3 / den * sum_k
Cz[a][b][k] b_k.

Run: python -I -X utf8 scripts/ak_cert.py [names]   -> scripts/ak_cert.json
"""
import os, re, sys, json, itertools
import sympy as sp
from fractions import Fraction as Fr

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.dirname(here)
src = open(os.path.join(root, "Structurable", "Section2Data.lean"), encoding="utf-8").read()
SPECS = {}
for m in re.finditer(r"def (\w+) : Spec := ⟨(\d+), (\d+), \[(.*?)\]⟩", src, re.S):
    name, h, D, body = m.group(1), int(m.group(2)), int(m.group(3)), m.group(4)
    prods = [tuple(int(v) for v in t.split(",")) for t in re.findall(r"\(([-\d, ]+)\)", body)]
    SPECS[name] = (h, D, prods)

def cZ_of(h, D, prods):
    c = [[[0] * 4 for _ in range(4)] for _ in range(4)]
    for i in range(4):
        for j in range(4):
            for k in range(4):
                if i == 0: c[i][j][k] = D if j == k else 0
                elif j == 0: c[i][j][k] = D if i == k else 0
    for (i, j, k, a) in prods:
        c[i - 1][j - 1][k - 1] += a
    s = [1 if i < h else -1 for i in range(4)]
    return c, s

R4 = range(4)
def E(i): return [1 if k == i else 0 for k in R4]
def add(*vs): return [sum(t) for t in zip(*vs)]
def sc(a, v): return [a * t for t in v]
def madd(*ms): return [[sum(t) for t in zip(*rows)] for rows in zip(*ms)]
def msc(a, m): return [[a * t for t in r] for r in m]
ZV = [0] * 4
ZM = [[0] * 4 for _ in R4]

class Alg:
    def __init__(self, c, s, scale):
        self.c, self.s, self.l = c, s, scale         # field-level c = scale * c
    def mul(self, x, y):
        return [self.l * sum(x[i] * y[j] * self.c[i][j][k] for i in R4 for j in R4) for k in R4]
    def bar(self, x): return [self.s[i] * x[i] for i in R4]
    def V(self, x, y, z):
        return add(self.mul(self.mul(x, self.bar(y)), z), self.mul(self.mul(z, self.bar(y)), x),
                   sc(-1, self.mul(self.mul(z, self.bar(x)), y)))
    def Vm(self, x, y):   # M[u][v] = coord u of V(x,y)(e_v)
        cols = [self.V(x, y, E(v)) for v in R4]
        return [[cols[v][u] for v in R4] for u in R4]
    def psi(self, x, y): return add(self.mul(x, self.bar(y)), sc(-1, self.mul(y, self.bar(x))))
def app(M, x): return [sum(M[u][v] * x[v] for v in R4) for u in R4]
def mm(A, B): return [[sum(A[u][k] * B[k][v] for k in R4) for v in R4] for u in R4]

# element: (sm, am, T, Te, ap, sp)
def brh2(A, u, w):
    sm1, am1, T1, Te1, ap1, sp1 = u
    sm2, am2, T2, Te2, ap2, sp2 = w
    one = E(0)
    r_sm = add(A.psi(am1, am2), A.psi(app(Te1, sm2), one), A.psi(sm2, app(Te1, one)))
    r_am = add(sc(2, A.mul(sm1, ap2)), sc(2, app(Te1, am2)))
    ts = A.mul(sm2, sp1)
    r_T = madd(msc(2, A.Vm(ap1, am2)), A.Vm(one, ts), msc(-1, A.Vm(sp1, sm2)), msc(2, mm(T1, T2)))
    r_Te = madd(msc(-2, A.Vm(am2, ap1)), msc(-1, A.Vm(ts, one)), A.Vm(sm2, sp1), msc(2, mm(Te1, Te2)))
    r_ap = add(sc(2, A.mul(sp1, am2)), sc(2, app(T1, ap2)))
    r_sp = add(A.psi(ap1, ap2), A.psi(app(T1, sp2), one), A.psi(sp2, app(T1, one)))
    return (r_sm, r_am, r_T, r_Te, r_ap, r_sp)

def flat(u):
    sm, am, T, Te, ap, sp = u
    return list(sm) + list(am) + [x for r in T for x in r] + [x for r in Te for x in r] + list(ap) + list(sp)
def unflat(v):
    return (v[0:4], v[4:8], [v[8 + 4 * u: 12 + 4 * u] for u in R4], [v[24 + 4 * u: 28 + 4 * u] for u in R4], v[40:44], v[44:48])

def br(A, u, w):
    a, b = flat(brh2(A, u, w)), flat(brh2(A, w, u))
    return [Fr(x - y) / 2 for x, y in zip(a, b)]

def basis(A_int, h):
    """integer basis vectors (flat 48) and labels"""
    B, lab = [], []
    for i in range(h, 4):
        B.append(flat((E(i), ZV, ZM, ZM, ZV, ZV))); lab.append(("sm", i))
    for i in R4:
        B.append(flat((ZV, E(i), ZM, ZM, ZV, ZV))); lab.append(("am", i))
    # Instr pairs with integer table (D^2 * field pairs)
    pairs = []
    for i in R4:
        for j in R4:
            P = flat((ZV, ZV, A_int.Vm(E(i), E(j)), msc(-1, A_int.Vm(E(j), E(i))), ZV, ZV))
            M = sp.Matrix(pairs + [P])
            if M.rank() > len(pairs):
                pairs.append(P); B.append(P); lab.append(("L0", i, j))
    for i in R4:
        B.append(flat((ZV, ZV, ZM, ZM, E(i), ZV))); lab.append(("ap", i))
    for i in range(h, 4):
        B.append(flat((ZV, ZV, ZM, ZM, ZV, E(i)))); lab.append(("sp", i))
    return B, lab

def run(name):
    h, D, prods = SPECS[name]
    c, s = cZ_of(h, D, prods)
    A = Alg(c, s, Fr(1, D))           # the algebra tableK
    Ai = Alg(c, s, 1)                 # integer table cZ (for the L0 basis vectors)
    B, lab = basis(Ai, h)
    n = len(B)
    Bm = sp.Matrix(B).T               # 48 x n
    # coordinates: pick n independent rows (coordinates) of Bm
    _, rows = Bm.T.rref()             # pivot columns of B (as rows) = coordinate indices
    crd = list(rows)
    Sub = sp.Matrix([[Bm[r, k] for k in range(n)] for r in crd])     # n x n
    Sinv = Sub.inv()
    C = []
    for a in range(n):
        row = []
        for b in range(n):
            v = br(A, unflat([Fr(x) for x in B[a]]), unflat([Fr(x) for x in B[b]]))
            vs = sp.Matrix([sp.Rational(x.numerator, x.denominator) for x in v])
            coef = Sinv * sp.Matrix([vs[r] for r in crd])
            assert (Bm * coef - vs).is_zero_matrix, (name, a, b)
            row.append([sp.nsimplify(x) for x in coef])
        C.append(row)
    den = sp.ilcm(*[sp.fraction(x)[1] for r in C for col in r for x in col] + [1])
    Cz = [[[int(den * x) for x in col] for col in r] for r in C]
    nnz = max(sum(1 for x in Cz[a][b] if x) for a in range(n) for b in range(n))
    return dict(name=name, h=h, D=D, n=n, lab=lab, B=B, crd=crd, den=int(den), Cz=Cz, nnz=nnz)

if __name__ == "__main__":
    names = sys.argv[1:] or sorted(SPECS)
    out = {}
    path = os.path.join(here, "ak_cert.json")
    if os.path.exists(path): out = json.load(open(path))
    for nm in names:
        r = run(nm)
        out[nm] = r
        print(nm, "n", r["n"], "D", r["D"], "den", r["den"], "max nnz", r["nnz"], flush=True)
        json.dump(out, open(path, "w"))
