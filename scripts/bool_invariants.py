"""Search for yes/no invariants separating the algebras of Theorem 7 (Theorem 16).

An invariant is a property  "w(x_1,...,x_k) in T  for all x_i in X_i",  where w is a
multilinear word of degree 2 or 3, X_i in {H, S} and T in {0, H, S, K e1}.
Each is preserved by isomorphisms of algebras with involution (they fix e1, H and S),
and is decided on basis vectors because w is multilinear.

Run: python -I scripts/bool_invariants.py
"""
import itertools, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sympy as sp
import importlib.util
spec = importlib.util.spec_from_file_location("inv", os.path.join(os.path.dirname(os.path.abspath(__file__)), "invariants_data.py"))
inv = importlib.util.module_from_spec(spec); spec.loader.exec_module(inv)
T, mul = inv.T, inv.mul

def sub(a, b): return [sp.expand(x - y) for x, y in zip(a, b)]
def add(a, b): return [sp.expand(x + y) for x, y in zip(a, b)]

W2 = {"xy": lambda m, x, y: m(x, y),
      "[x,y]": lambda m, x, y: sub(m(x, y), m(y, x)),
      "x.y": lambda m, x, y: add(m(x, y), m(y, x))}
W3 = {"(xy)z": lambda m, x, y, z: m(m(x, y), z),
      "x(yz)": lambda m, x, y, z: m(x, m(y, z)),
      "(x,y,z)": lambda m, x, y, z: sub(m(m(x, y), z), m(x, m(y, z))),
      "[x,y]z": lambda m, x, y, z: m(sub(m(x, y), m(y, x)), z),
      "z[x,y]": lambda m, x, y, z: m(z, sub(m(x, y), m(y, x))),
      "[[x,y],z]": lambda m, x, y, z: (lambda c: sub(m(c, z), m(z, c)))(sub(m(x, y), m(y, x))),
      "(x.y).z": lambda m, x, y, z: (lambda c: add(m(c, z), m(z, c)))(add(m(x, y), m(y, x))),
      "(x.y)z": lambda m, x, y, z: m(add(m(x, y), m(y, x)), z),
      "[x.y,z]": lambda m, x, y, z: (lambda c: sub(m(c, z), m(z, c)))(add(m(x, y), m(y, x))),
      "[x,y].z": lambda m, x, y, z: (lambda c: add(m(c, z), m(z, c)))(sub(m(x, y), m(y, x)))}

def in_target(v, tgt, h):
    if tgt == "0": return all(t == 0 for t in v)
    if tgt == "H": return all(v[k] == 0 for k in range(h, 4))
    if tgt == "S": return all(v[k] == 0 for k in range(h))
    if tgt == "1": return all(v[k] == 0 for k in range(1, 4))

def E(i): v = [0] * 4; v[i] = 1; return v

def props(name, sub_alpha=None):
    h, c, s = T[name]
    if sub_alpha is not None:
        c = [[[sp.sympify(x).subs(inv.al, sub_alpha) for x in r] for r in q] for q in c]
    m = lambda x, y: mul(c, x, y)
    basis = {"H": [E(i) for i in range(h)], "S": [E(i) for i in range(h, 4)]}
    out = {}
    for wn, w in W2.items():
        for X, Y in itertools.product("HS", repeat=2):
            vals = [w(m, x, y) for x in basis[X] for y in basis[Y]]
            for tgt in ["0", "H", "S", "1"]:
                out[(wn, X + Y, tgt)] = all(in_target(v, tgt, h) for v in vals)
    for wn, w in W3.items():
        for X, Y, Z in itertools.product("HS", repeat=3):
            vals = [w(m, x, y, z) for x in basis[X] for y in basis[Y] for z in basis[Z]]
            for tgt in ["0", "H", "S", "1"]:
                out[(wn, X + Y + Z, tgt)] = all(in_target(v, tgt, h) for v in vals)
    return out

if __name__ == "__main__":
    P = {n: props(n) for n in sorted(T)}
    # A14^alpha: the properties must not depend on alpha; check alpha symbolic vs alpha = 0, 1
    p0, p1 = props("A14", 0), props("A14", 1)
    diff = [k for k in P["A14"] if not (P["A14"][k] == p0[k] == p1[k])]
    print("A14 properties depending on alpha:", diff)
    for g in "JABS":
        names = [n for n in sorted(T) if n[0] == g]
        un = [(a, b) for a, b in itertools.combinations(names, 2) if P[a] == P[b]]
        print(g, "unseparated by yes/no invariants:", un)
