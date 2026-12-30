"""Generic generator pieces for the completeness proofs: tables with symbolic fields kept as
Lean strings, values of ID as Lean lemmas, automatic derivations with sympy certificates,
changes of basis (via complete_lib.Gen.iso)."""
import sympy as sp, re
from complete_lib import *


class Model:
    """A parametrized family of 4-dim tables: `ctor ⟨f₁, …⟩` (+ extra args)."""

    def __init__(self, names, prod, sig, ctor, ctor_b=None, extra=(), syms=()):
        self.names, self.prod, self.sig, self.ctor, self.ctor_b = names, prod, sig, ctor, ctor_b
        self.extra = list(extra)
        self.SYM = {n: sp.Symbol(n) for n in list(names) + self.extra + list(syms)}

    def sympify(self, x):
        return sp.sympify(str(x).replace('^', '**'), locals=self.SYM)


class Tab:
    def __init__(self, model, fields, extra=None):
        self.m = model
        self.f = [str(x) for x in fields]
        self.x = None if extra is None else [str(x) for x in extra]

    def val(self):
        return [self.m.sympify(x) for x in self.f]

    def c(self):
        ex = None if self.x is None else [self.m.sympify(x) for x in self.x]
        return self.m.prod(self.val(), ex)

    def lean(self):
        P = '⟨' + ', '.join('(' + x + ')' for x in self.f) + '⟩'
        if self.x is None:
            return f'{self.m.ctor} {P}'
        return f'{self.m.ctor_b} {P} ' + ' '.join('(' + x + ')' for x in self.x)

    def free(self):
        vs = set()
        for x in self.f + (self.x or []):
            vs |= {str(s) for s in self.m.sympify(x).free_symbols}
        order = list(self.m.SYM)
        return [v for v in order if v in vs]

    def subst(self, var, val_lean):
        return self.subst_many({var: val_lean})

    def subst_many(self, d):
        """Simultaneous substitution of variables by Lean expressions."""
        ph = {}
        def g(x):
            for i, var in enumerate(d):
                pat = re.compile(r'(?<![\w₀-₉])' + re.escape(var) + r'(?![\w₀-₉])')
                x = pat.sub(f'@@{i}@@', x)
            for i, var in enumerate(d):
                x = x.replace(f'@@{i}@@', '(' + str(d[var]) + ')')
            return x
        return Tab(self.m, [g(x) for x in self.f], None if self.x is None else [g(x) for x in self.x])

    def binders(self):
        vs = self.free()
        return '{' + ' '.join(vs) + ' : K}' if vs else ''

    def hyp(self):
        L = self.lean()
        return f'(h : ∀ x y z w : TAlg ({L}), ID (sig ({L})) x y z w = 0)'


def lean_val(x):
    return lean_expr(x)[1:-1]


class Book:
    """Collects the generated Lean text of one proof (facts, isos, theorems)."""

    def __init__(self, simp, tag):
        self.G = Gen(simp)    # facts and theorems
        self.GI = Gen(simp)   # changes of basis
        self.n = 0
        self.tag = tag
        self.cache = {}

    # -- values of ID -------------------------------------------------------------------
    def fact(self, tab, ijkl, m):
        key = (tab.lean(), ijkl, m)
        if key in self.cache:
            return self.cache[key]
        self.n += 1
        nm = f'{self.tag}_f{self.n}'
        poly = self.G.fact(nm, tab.binders(), tab.lean(), tab.c(), tab.m.sig, ijkl, m)
        self.cache[key] = (nm, sp.expand(poly))
        return self.cache[key]

    # -- changes of basis -----------------------------------------------------------------
    def iso(self, name, src, tgt, M, hyps='', final=None, **kw):
        """`final` = (lean target, c, s, simp extra) for a final algebra; tgt a Tab otherwise."""
        if final is not None:
            tl, tc, ts, extra = final
            self.GI.iso_final(name, src.binders(), src.lean(), src.c(), src.m.sig, tl, tc, ts, M,
                              hyps=hyps, simp_extra=extra, **kw)
        else:
            self.GI.iso(name, src.binders(), src.lean(), src.c(), src.m.sig, tgt.lean(), tgt.c(),
                        tgt.m.sig, M, hyps=hyps, **kw)


def all_facts(tab):
    """All nonzero coordinates of ID on basis vectors: list of ((i,j,k,l), m, poly)."""
    c, s = tab.c(), tab.m.sig
    out = []
    for i in N4:
        for j in N4:
            for k in N4:
                for l in N4:
                    v = ID(c, s, e(i), e(j), e(k), e(l))
                    for m in N4:
                        x = sp.expand(v[m])
                        if x != 0:
                            out.append(((i, j, k, l), m, x))
    return out


_FACTS = {}


def facts_of(tab):
    key = tab.lean()
    if key not in _FACTS:
        _FACTS[key] = all_facts(tab)
    return _FACTS[key]


class Proof:
    """A proof script on a family `tab` under the hypothesis `h` (ID ≡ 0)."""

    def __init__(self, book, tab):
        self.b, self.tab, self.lines = book, tab, []
        self._facts = None

    def say(self, s):
        self.lines.append('  ' + s)

    def facts(self):
        if self._facts is None:
            self._facts = facts_of(self.tab)
        return self._facts

    def _use(self, ijkl, m):
        nm, poly = self.b.fact(self.tab, ijkl, m)
        self.say(f'have {nm} := {nm} h')
        return nm, poly

    def _set(self, var, val):
        F = self.facts()
        S = self.tab.m.SYM
        v = sp.sympify(val)
        self.tab = self.tab.subst(var, lean_val(v))
        new = []
        for (ijkl, m, x) in F:
            y = sp.expand(sp.together(x.subs(S[var], v)))
            y = sp.expand(sp.numer(sp.together(y))) if sp.denom(sp.together(y)) != 1 and False else y
            if y != 0:
                new.append((ijkl, m, y))
        self._facts = new
        _FACTS.setdefault(self.tab.lean(), new)

    def try_eq(self, var, val, pairs=False):
        S = self.tab.m.SYM
        v = self.tab.m.sympify(val)
        target = sp.expand(S[var] - v)
        for (ijkl, m, x) in self.facts():
            q = sp.cancel(x / target)
            if q.is_number and q != 0:
                nm, _ = self._use(ijkl, m)
                self.say(f'have e_{nm} : {var} = {lean_val(v)} := by linear_combination '
                         f'({lean_expr(1 / q)}) * {nm}')
                self.say(f'subst {var}')
                self._set(var, v)
                return True
        if not pairs:
            return False
        F = self.facts()
        lin = [(ijkl, m, x) for (ijkl, m, x) in F
               if len(x.as_ordered_terms()) <= 6 and sp.Poly(x, *S.values()).total_degree() <= 2]
        c1, c2 = sp.symbols('c1 c2')
        for a in range(len(lin)):
            for b2 in range(a + 1, len(lin)):
                ex = sp.expand(target - c1 * lin[a][2] - c2 * lin[b2][2])
                syms = sorted(ex.free_symbols - {c1, c2}, key=str)
                eqs = sp.Poly(ex, *syms).coeffs() if syms else [ex]
                sol = sp.solve(eqs, [c1, c2], dict=True)
                if sol:
                    s0 = sol[0]
                    k1 = sp.sympify(s0.get(c1, 0)).subs({c1: 0, c2: 0})
                    k2 = sp.sympify(s0.get(c2, 0)).subs({c1: 0, c2: 0})
                    n1, _ = self._use(lin[a][0], lin[a][1])
                    n2, _ = self._use(lin[b2][0], lin[b2][1])
                    self.say(f'have e_{n1} : {var} = {lean_val(v)} := by linear_combination '
                             f'({lean_expr(k1)}) * {n1} + ({lean_expr(k2)}) * {n2}')
                    self.say(f'subst {var}')
                    self._set(var, v)
                    return True
        return False

    def try_pow(self, var):
        S = self.tab.m.SYM
        for (ijkl, m, x) in self.facts():
            for n in (2, 3):
                q = sp.cancel(x / S[var] ** n)
                if q.is_number and q != 0:
                    nm, _ = self._use(ijkl, m)
                    self.say(f'obtain rfl : {var} = 0 := pow_eq_zero_iff (n := {n}) (by norm_num) |>.1 '
                             f'(by linear_combination ({lean_expr(1 / q)}) * {nm})')
                    self._set(var, 0)
                    return True
        return False

    def eq(self, var, val):
        if not self.try_eq(var, val, pairs=True):
            raise AssertionError(('no fact for', var, val, self.tab.lean()))

    def zero_pow(self, var):
        if not self.try_pow(var):
            raise AssertionError(('no power fact for', var))

    def solve(self, goals):
        """Derive all `goals` (var, value or 'pow0'), in an order found automatically."""
        todo = list(goals)
        while todo:
            done = None
            for pairs in (False, True):
                for g in todo:
                    var, val = g
                    ok = self.try_pow(var) if val == 'pow0' else self.try_eq(var, val, pairs=pairs)
                    if ok:
                        done = g
                        break
                if done:
                    break
            if not done:
                raise AssertionError(('no fact for any of', todo, self.tab.lean()))
            todo.remove(done)
        return self

def image(src, fam, M):
    """The table of `src` in the basis given by the rows of `M`, as an instance of the
    family `fam` (its free variables are read off from the fields that are bare variables)."""
    cn = new_table(src.c(), M)
    m = fam.m
    flat = lambda c: [c[i][j][k] for i in N4 for j in N4 for k in N4]
    # unknowns: free variables of fam
    fv = fam.free()
    syms = [m.SYM[v] for v in fv]
    ref = flat(fam.c())
    new = flat(cn)
    sol = {}
    for r, n in zip(ref, new):
        if r in syms and r not in sol:
            sol[r] = sp.simplify(n)
    missing = [s for s in syms if s not in sol]
    assert not missing, ('image: no bare field for', missing)
    for r, n in zip(ref, new):
        assert sp.simplify(r.xreplace(sol) - n) == 0, ('image mismatch', r, n, r.xreplace(sol))
    return fam.subst_many({str(s): lean_val(sol[s]) for s in syms})
