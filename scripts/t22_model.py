"""Sympy model of the general type-(2,2) table (prod22 of Section2Th22.lean), with an extra
parameter beta = coefficient of e2 in e2e2 (before normalization)."""
import sympy as sp
from complete_lib import *

names = 'a p3 q3 l33 l43 p4 q4 l34 l44 u1 u2 v1 v2 w1 w2 r3 r4'.split()


def prod22(P, beta=0):
    a, p3, q3, l33, l43, p4, q4, l34, l44, u1, u2, v1, v2, w1, w2, r3, r4 = P
    one = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
    c = [one,
         [[0, 1, 0, 0], [a, beta, 0, 0], [p3, q3, l33, l43], [p4, q4, l34, l44]],
         [[0, 0, 1, 0], [-p3, -q3, l33, l43], [u1, u2, 0, 0], [w1, w2, r3, r4]],
         [[0, 0, 0, 1], [-p4, -q4, l34, l44], [w1, w2, -r3, -r4], [v1, v2, 0, 0]]]
    return [[[sp.sympify(c[i][j][k]) for k in N4] for j in N4] for i in N4]


S22 = [1, 1, -1, -1]


def params_of(c):
    """Read P22 parameters from a table of T22 shape (checks the shape)."""
    P = [c[1][1][0], c[1][2][0], c[1][2][1], c[1][2][2], c[1][2][3], c[1][3][0], c[1][3][1],
         c[1][3][2], c[1][3][3], c[2][2][0], c[2][2][1], c[3][3][0], c[3][3][1], c[2][3][0],
         c[2][3][1], c[2][3][2], c[2][3][3]]
    ref = prod22(P)
    bad = [(i, j, k) for i in N4 for j in N4 for k in N4 if sp.simplify(ref[i][j][k] - c[i][j][k]) != 0]
    return [sp.simplify(x) for x in P], bad


if __name__ == '__main__':
    syms = sp.symbols(names)
    c = prod22(syms)
    v = ID(c, S22, e(2), e(0), e(1), e(1))
    print('ID(e3,e1,e2,e2) =', [sp.factor(x) for x in v])
