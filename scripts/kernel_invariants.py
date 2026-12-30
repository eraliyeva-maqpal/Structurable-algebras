"""Kernel-dimension invariants for Theorem 16.

Invariant  N(Y, w, X, T) = dim { a in Y : w(a, x) in T for all x in X },
w in {ax, xa, [a,x], a.x}, X, Y in {A, H, S}, T in {0, H, S, K e1}.
These subspaces are mapped onto each other by isomorphisms of algebras with involution
(which fix e1, H, S), so their dimensions are invariants.
Also dim Der, dim Der-bar.  Run: python -I scripts/kernel_invariants.py
"""
import itertools, os, sys
import sympy as sp
import importlib.util
here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("inv", os.path.join(here, "invariants_data.py"))
inv = importlib.util.module_from_spec(spec); spec.loader.exec_module(inv)
T, mul, al = inv.T, inv.mul, inv.al

def E(i): v = [0] * 4; v[i] = 1; return v

def kdim(c, h, Y, w, X, tgt):
    a = sp.symbols("a0:4")
    idxY = {"A": range(4), "H": range(h), "S": range(h, 4)}[Y]
    vec = [a[i] if i in idxY else 0 for i in range(4)]
    m = lambda x, y: inv.mul(c, x, y)
    eqs = []
    for j in {"A": range(4), "H": range(h), "S": range(h, 4)}[X]:
        x = E(j)
        if w == "ax": v = m(vec, x)
        elif w == "xa": v = m(x, vec)
        elif w == "[a,x]": v = [p - q for p, q in zip(m(vec, x), m(x, vec))]
        else: v = [p + q for p, q in zip(m(vec, x), m(x, vec))]
        ks = {"0": range(4), "H": range(h, 4), "S": range(h), "1": range(1, 4)}[tgt]
        eqs += [sp.expand(v[k]) for k in ks]
    vars_ = [a[i] for i in idxY]
    if not eqs or not vars_: return len(vars_)
    M = sp.Matrix([[sp.diff(q, v) for v in vars_] for q in eqs])
    return len(vars_) - M.rank(simplify=True)

KEYS = [(Y, w, X, t) for Y in "AHS" for w in ["ax", "xa", "[a,x]", "a.x"] for X in "AHS" for t in "0HS1"]

def allk(name, alpha=None):
    h, c, s = T[name]
    if alpha is not None:
        c = [[[sp.sympify(x).subs(al, alpha) for x in r] for r in q] for q in c]
    return {k: kdim(c, h, *k) for k in KEYS}

if __name__ == "__main__":
    import json
    R = {n: allk(n) for n in sorted(T) if n != "A14"}
    a0, a1, a2 = allk("A14", 0), allk("A14", 1), allk("A14", sp.Rational(7, 3))
    R["A14"] = {k: (a0[k] if a0[k] == a1[k] == a2[k] else None) for k in KEYS}
    print("A14 keys depending on alpha:", [k for k in KEYS if R["A14"][k] is None])
    base = {}
    exec(open(os.path.join(here, "invariants.py"), encoding="utf-8").read().split("res = {}")[0].split("def inv(name):")[0])
    for g in "JABS":
        names = [n for n in sorted(R) if n[0] == g]
        for a, b in itertools.combinations(names, 2):
            sep = [k for k in KEYS if R[a][k] is not None and R[b][k] is not None and R[a][k] != R[b][k]]
            if not sep:
                print(g, "UNSEPARATED", a, b)
    json.dump({n: {"|".join(k): v for k, v in R[n].items()} for n in R}, open(os.path.join(here, "kernel_invariants.json"), "w"))
    print("done")
