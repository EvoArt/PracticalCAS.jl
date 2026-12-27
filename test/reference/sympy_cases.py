"""Writes sympy.tsv: random problems for PracticalCAS with the answers of SymPy and mpmath.

    py -3 test/reference/sympy_cases.py

Same format as wolfram.tsv. The numbers are computed by mpmath to 30 digits: antiderivatives
are checked against its quadrature, so they don't rely on SymPy's integrator either.
"""
import os, random, sympy as S, mpmath as mp
mp.mp.dps = 30
R = random.Random(20261227)
x, y, a, b = S.symbols('x y a b', real=True)
PT = {x: S.Rational(7, 10), y: S.Rational(13, 10), a: S.Rational(6, 5), b: S.Rational(3, 5)}
def jl(e):
    class P(S.printing.str.StrPrinter):
        def _print_Rational(self, q): return f'({q.p}//{q.q})'
        def _print_Exp1(self, q): return 'exp(toterm(1))'
        def _print_Pi(self, q): return 'toterm(π)'
    return P().doprint(e).replace('**', '^').replace('/', '÷').replace('÷÷', '//').replace('÷', '/')
def num(e): return mp.mpmathify(S.N(S.sympify(e).subs(PT), 30))
fmt = lambda v: f'{mp.nstr(mp.re(v), 17)} {mp.nstr(mp.im(v), 17)}'
out = []
def add(g, kind, j, vs): out.append(f'{g}\t{kind}\t{j}\t' + ','.join(fmt(v) for v in vs))
q = lambda: S.Rational(R.randint(1, 5), R.choice((1, 1, 2, 3)))
def expr(d):
    if d == 0: return R.choice((x, x, y, a, b, q()))
    k = R.randint(0, 6)
    if k < 2: return expr(d - 1) + R.choice((1, -1)) * expr(d - 1)
    if k < 4: return expr(d - 1) * expr(d - 1)
    if k == 4: return expr(d - 1) / (1 + expr(d - 1)**2)
    if k == 5: return R.choice((S.sin, S.cos, S.atan, S.tanh))(expr(d - 1))
    return S.exp(-expr(d - 1)**2 / 5)
n = 0
while n < 120:                                      # derivatives
    f = expr(3)
    if not f.has(x): continue
    v = [num(f), num(f.diff(x)), num(f.diff(x, 2))] + ([num(f.diff(x, y))] if n % 2 else [])
    j = jl(f)
    add('random derivatives', 'list', f'(f = {j}; [f, diff(f, x), nderiv(f, x, 2)' + (', diff(diff(f, x), y)' if n % 2 else '') + '])', v); n += 1
def poly(d): return sum(R.randint(-4, 4) * x**i for i in range(d)) + R.choice((1, 2)) * x**d
def quad(f): return mp.quad(S.lambdify(x, f.subs({y: PT[y], a: PT[a], b: PT[b]}), 'mpmath'), [mp.mpf(1) / 3, mp.mpf(1) / 2, mp.mpf(7) / 10])
n = 0
while n < 150:                                      # antiderivatives of several families
    k = n % 6
    if k == 0:
        den = poly(R.randint(1, 2)) * poly(R.randint(1, 2))
        if any(0.3 < float(r) < 0.72 for r in S.real_roots(den)): continue
        f = poly(R.randint(0, 3)) / den
    elif k == 1: f = poly(R.randint(1, 3)) * S.exp(R.choice((-2, -1, 1, 3)) * x)
    elif k == 2: f = poly(R.randint(1, 2)) * R.choice((S.sin, S.cos))(R.randint(1, 4) * x + R.randint(0, 1))
    elif k == 3: f = x**R.randint(0, 3) * S.log(R.randint(1, 3) * x + R.randint(0, 2))**R.randint(1, 2)
    elif k == 4: f = S.sin(R.randint(1, 3) * x)**R.randint(1, 3) * S.cos(x)**R.randint(0, 3)
    else: f = S.diff(poly(1) * S.sqrt(x**2 + R.randint(1, 4)) + S.exp(-x) * R.choice((S.log(x), S.atan(x), S.sqrt(x))), x)
    add('random antiderivatives', 'list', f'between(integrate({jl(f)}, x), x, 1//3, 7//10)', [quad(f)]); n += 1
for i in range(40):                                 # limits of quotients at 0 and ∞
    u = [S.sin(R.randint(1, 4) * x), S.exp(R.randint(1, 3) * x) - 1, S.log(1 + R.randint(1, 4) * x), S.tan(x), x * S.cos(x), S.sqrt(1 + x) - 1, S.atan(2 * x)]
    f, g = R.sample(u, 2); d = f * g if i % 3 == 0 else f; e = R.choice(u) * (R.choice(u) if i % 3 == 0 else 1)
    add('random limits', 'list', f'limit(({jl(d)})/({jl(e)}), x, 0)', [num(S.limit(d / e, x, 0))])
for i in range(40):                                 # roots of polynomials
    d = 2 + i % 4; f = S.Poly(poly(d) + R.choice((1, 3)), x)
    if S.discriminant(f) == 0: continue
    add('random polynomial equations', 'set', f'solve({jl(f.as_expr())}, x)', f.nroots(n=25, maxsteps=500))
for i in range(30):                                 # factoring and partial fractions
    f = S.expand(poly(2) * poly(1) * poly(2)); g = poly(1) * (x**2 + R.randint(1, 5)) * (x + 5)
    h = poly(1); F = [m for _, m in S.factor_list(f)[1]]
    add('random polynomials', 'list', f'[factor({jl(f)}), apart(({jl(h)})/({jl(S.expand(g))}), x), degree({jl(f)}, x), length(factor_list({jl(f)})[2])]', [num(f), num(h / g), S.degree(f, x), len(F)])
for i in range(40):                                 # matrices
    d = 2 + i % 3; m = S.Matrix(d, d, lambda *_: S.Rational(R.randint(-4, 4), R.choice((1, 2)))); j = 'Term[' + '; '.join(' '.join(jl(e) for e in m.row(r)) for r in range(d)) + ']'
    if m.det() == 0: continue
    ev = mp.eig(mp.matrix(m.tolist()), left=False, right=False)
    ex = mp.expm(mp.matrix((m / 3).tolist()))
    add('random matrices', 'list', f'(A = {j}; [det(A); vec(inv(A)); vec(matpow(A, 5))])', [num(v) for v in [m.det(), *m.inv().T, *(m**5).T]])
    if d < 4: add('random matrices', 'list', f'matexp({j}, 1//3)', list(ex.T)); add('random matrices', 'set', f'eigvals({j})', ev)
here = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here, 'sympy.tsv'), 'w', encoding='utf-8', newline='\n') as o:
    o.write(f'# written by sympy_cases.py; answers from SymPy {S.__version__} and mpmath {mp.__version__}\n# at x = 7//10, y = 13//10, a = 6//5, b = 3//5\n' + '\n'.join(out) + '\n')
print(len(out), 'problems')
