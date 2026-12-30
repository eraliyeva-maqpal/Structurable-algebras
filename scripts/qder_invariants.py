"""Generalised-derivation invariants for Theorem 16.

Q(a,b,c) = { T in End(A) : a T(xy) = b T(x) y + c x T(y)  for all x, y },
Qbar(a,b,c) = { T in Q(a,b,c) : T commutes with the involution }.
Q(1,1,1) = Der, Qbar(1,1,1) = Der-bar (the paper's invariant (1)).
Conjugation by an isomorphism of algebras with involution maps Q onto Q, so dim Q is an
invariant.  Run: python -I scripts/qder_invariants.py
"""
import itertools, os, json
import sympy as sp
import importlib.util
here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("inv", os.path.join(here, "invariants_data.py"))
inv = importlib.util.module_from_spec(spec); spec.loader.exec_module(inv)
Tab, al = inv.T, inv.al

def qdim(c, s, a, b, cc, bar):
    d = sp.Matrix(4, 4, lambda i, j: sp.Symbol("d%d%d" % (i, j)))
    syms = list(d)
    eqs = []
    for i in range(4):
        for j in range(4):
            for l in range(4):
                # coordinate l of  a T(e_i e_j) - b T(e_i) e_j - c e_i T(e_j)
                q = a * sum(c[i][j][k] * d[l, k] for k in range(4))
                q -= b * sum(d[m, i] * c[m][j][l] for m in range(4))
                q -= cc * sum(d[m, j] * c[i][m][l] for m in range(4))
                eqs.append(sp.expand(q))
    if bar:
        eqs += [d[i, j] for i in range(4) for j in range(4) if s[i] != s[j]]
    M = sp.Matrix([[sp.diff(q, v) for v in syms] for q in eqs])
    return 16 - M.rank(simplify=True)

COEF = [(1, 1, 1), (1, 1, 0), (1, 0, 1), (0, 1, -1), (2, 1, 1), (1, 1, -1), (1, -1, 1), (0, 1, 1), (3, 1, 1), (1, 2, 1)]

def allq(name, alpha=None):
    h, c, s = Tab[name]
    if alpha is not None:
        c = [[[sp.sympify(x).subs(al, alpha) for x in r] for r in q] for q in c]
    return {(abc, bar): qdim(c, s, *abc, bar) for abc in COEF for bar in (False, True)}

if __name__ == "__main__":
    R = {}
    for n in sorted(Tab):
        if n == "A14":
            r0, r1, r2 = allq(n, 0), allq(n, 1), allq(n, sp.Rational(7, 3))
            R[n] = {k: (r0[k] if r0[k] == r1[k] == r2[k] else None) for k in r0}
        else:
            R[n] = allq(n)
        print(n, [R[n][k] for k in sorted(R[n])], flush=True)
    keys = sorted(R["J01"])
    print("keys:", keys)
    for g in "JABS":
        names = [n for n in sorted(R) if n[0] == g]
        for x, y in itertools.combinations(names, 2):
            if not any(R[x][k] is not None and R[y][k] is not None and R[x][k] != R[y][k] for k in keys):
                print("UNSEPARATED", x, y)
    json.dump({n: {str(k): v for k, v in R[n].items()} for n in R}, open(os.path.join(here, "qder_invariants.json"), "w"))
