"""Plan for the Lean proof of Theorem 16: which invariant separates which pair.

Yes/no invariants (the `boolVec` of Section3*.lean):
  bilinear  w(x,y)   in T for all x in X, y in Y;     w in {xy, [x,y]}
  trilinear w(x,y,z) in T for all x in X, y in Y, z in Z; w in {(xy)z, x(yz)}
  X, Y, Z in {H, S},  T in {0, H, S}.
Pairs (of the same type) with equal boolVec need dimension invariants Q(a,b,c)
(Der = Q(1,1,1)) or a separate argument.
Run: python -I scripts/plan16.py   (writes scripts/plan16.json)
"""
import itertools, os, json, importlib.util
import sympy as sp
here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("inv", os.path.join(here, "invariants_data.py"))
inv = importlib.util.module_from_spec(spec); spec.loader.exec_module(inv)
Tab, mul, al = inv.T, inv.mul, inv.al

WORDS2 = ["mul", "comm"]
WORDS3 = ["lmul", "rmul"]
TG = ["0", "H", "S"]
def DESCS():
    out = []
    for w in WORDS2:
        for X, Y in itertools.product("HS", repeat=2):
            for t in TG: out.append((w, X + Y, t))
    for w in WORDS3:
        for X, Y, Z in itertools.product("HS", repeat=3):
            for t in TG: out.append((w, X + Y + Z, t))
    return out

def E(i): v = [0] * 4; v[i] = 1; return v
def ev(c, w, xs):
    m = lambda x, y: mul(c, x, y)
    if w == "mul": return m(*xs)
    if w == "comm": return [sp.expand(a - b) for a, b in zip(m(xs[0], xs[1]), m(xs[1], xs[0]))]
    if w == "lmul": return m(m(xs[0], xs[1]), xs[2])
    if w == "rmul": return m(xs[0], m(xs[1], xs[2]))

def boolvec(name, alpha=None):
    h, c, s = Tab[name]
    if alpha is not None:
        c = [[[sp.sympify(x).subs(al, alpha) for x in r] for r in q] for q in c]
    idx = {"H": range(h), "S": range(h, 4)}
    res = []
    for (w, XS, t) in DESCS():
        forb = {"0": range(4), "H": range(h, 4), "S": range(h)}[t]
        ok = True
        for combo in itertools.product(*[idx[X] for X in XS]):
            v = ev(c, w, [E(i) for i in combo])
            if any(sp.simplify(v[k]) != 0 for k in forb): ok = False; break
        res.append(ok)
    return res

if __name__ == "__main__":
    BV = {n: boolvec(n) for n in Tab if n != "A14"}
    b0, b1, b2 = boolvec("A14", 0), boolvec("A14", 1), boolvec("A14", sp.Rational(7, 3))
    # A14^alpha: keep only the descriptors whose value does not depend on alpha
    BV["A14"] = [u if u == v == w else None for u, v, w in zip(b0, b1, b2)]
    Q = json.load(open(os.path.join(here, "qder_invariants.json")))
    qprio = ["((1, 1, 1), False)", "((1, 1, 1), True)", "((0, 1, -1), False)"]
    plan = {"bool": [], "Q": {}, "adhoc": []}
    for g in "JABS":
        names = sorted(n for n in BV if n[0] == g)
        for x, y in itertools.combinations(names, 2):
            if any(u is not None and v is not None and u != v for u, v in zip(BV[x], BV[y])):
                plan["bool"].append((x, y)); continue
            k = next((k for k in qprio if "A14" not in (x, y) and Q[x][k] != Q[y][k]), None)
            if k: plan["Q"].setdefault(k, []).append((x, y))
            else: plan["adhoc"].append((x, y))
    print("pairs by boolVec:", len(plan["bool"]))
    for k, v in plan["Q"].items(): print("Q", k, len(v), v)
    print("adhoc:", plan["adhoc"])
    need = {}
    for k, v in plan["Q"].items():
        for p in v:
            for n in p: need.setdefault(n, set()).add(k)
    print("Q certificates needed:", sum(len(v) for v in need.values()), {n: sorted(v) for n, v in sorted(need.items())})
    json.dump({"descs": DESCS(), "bv": BV, "plan": plan, "need": {n: sorted(v) for n, v in need.items()}},
              open(os.path.join(here, "plan16.json"), "w"))
