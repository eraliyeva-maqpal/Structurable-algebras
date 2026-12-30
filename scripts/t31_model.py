"""Sympy model of the general type-(3,1) table (prod31 of Section2Lem31.lean)."""
import sympy as sp
from complete_lib import *

names31 = 'a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 g1 g2 g3 g4 g5 g6 lam'.split()
S31 = [1, 1, 1, -1]


def prod31(P):
    a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6, g1, g2, g3, g4, g5, g6, lam = P
    one = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
    c = [one,
         [[0, 1, 0, 0], [a1, b1, g1, 0], [a2, b2, g2, lam], [a4, b4, g4, 0]],
         [[0, 0, 1, 0], [a2, b2, g2, -lam], [a3, b3, g3, 0], [a5, b5, g5, 0]],
         [[0, 0, 0, 1], [-a4, -b4, -g4, 0], [-a5, -b5, -g5, 0], [a6, b6, g6, 0]]]
    return [[[sp.sympify(c[i][j][k]) for k in N4] for j in N4] for i in N4]


def params31(c):
    P = [c[1][1][0], c[1][2][0], c[2][2][0], c[1][3][0], c[2][3][0], c[3][3][0],
         c[1][1][1], c[1][2][1], c[2][2][1], c[1][3][1], c[2][3][1], c[3][3][1],
         c[1][1][2], c[1][2][2], c[2][2][2], c[1][3][2], c[2][3][2], c[3][3][2], c[1][2][3]]
    ref = prod31(P)
    bad = [(i, j, k) for i in N4 for j in N4 for k in N4
           if sp.simplify(ref[i][j][k] - c[i][j][k]) != 0]
    return [sp.simplify(x) for x in P], bad


def all_ID(c, s):
    eqs = set()
    for i in N4:
        for j in N4:
            for k in N4:
                for l in N4:
                    for x in ID(c, s, e(i), e(j), e(k), e(l)):
                        x = sp.expand(x)
                        if x != 0:
                            eqs.add(x)
    return list(eqs)
