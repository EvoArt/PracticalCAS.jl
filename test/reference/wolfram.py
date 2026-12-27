"""Writes wolfram.tsv: problems for PracticalCAS with the answers of the Wolfram Language.

    py -3 test/reference/wolfram.py [path to wolfram.exe]

Needs Mathematica (or the free Wolfram Engine); the tests only need the file it writes.
Each line is: group, kind, Julia code, answer. The answer is a list of numbers, the value of
the result at the sample point below, so it doesn't depend on the form either system
prefers. Kind `list` compares in order, `set` in any order.
"""
import re, subprocess, sys, tempfile, os
HERE = os.path.dirname(os.path.abspath(__file__))
WOLFRAM = sys.argv[1] if len(sys.argv) > 1 else r"C:\Program Files\Wolfram Research\Mathematica\14.0\wolfram.exe"
POINT = dict(x='7/10', y='13/10', a='6/5', b='3/5', c='17/10', r='4/5', K='5/2', n='2/5', t='11/10', p='3/10', s='1/5', V='2', G='3')

FUN = dict(Exp='exp', Log='log', Sin='sin', Cos='cos', Tan='tan', Sqrt='sqrt', ArcTan='atan', ArcSin='asin', ArcCos='acos', Sinh='sinh',
           Cosh='cosh', Tanh='tanh', Erf='erf', Erfi='erfi', ExpIntegralEi='Ei', SinIntegral='Si', CosIntegral='Ci', Gamma='gamma',
           Abs='abs', Binomial='binomial')
def jl(w):
    "a Wolfram expression (without lists) as Julia code"
    w = re.sub(r'\b([A-Z][A-Za-z]+)\[', lambda m: FUN[m[1]] + '(', w).replace(']', ')')
    w = w.replace('Infinity', '∞').replace('Pi', 'toterm(π)')
    return re.sub(r'(?<![\w.])(\d+)/(\d+)', r'\1//\2', w)
def jmat(rows): return 'Term[' + '; '.join(' '.join(f'({jl(e)})' for e in row) for row in rows) + ']'
def wmat(rows): return '{' + ','.join('{' + ','.join(row) + '}' for row in rows) + '}'
def M(s): return [r.split() for r in s.split(';')]

C = []                              # group, kind, Julia, Wolfram
def add(g, kind, j, w): C.append((g, kind, j, w))

for f in """x^5 - 3*x^2 + 1/2 | 1/x | 1/(x^2+1) | 1/(x^2-4) | 1/(x^3+1) | 1/(x^4+1) | 1/(x^4+x^2+1) | 1/(x^6+1) | x/(x^2+2*x+5) | (x^3+1)/(x^2+3*x+2)
 x^4/(x^2+1)^2 | 1/(x^2+1)^3 | 1/(x*(x+1)^2) | (2*x+3)/(x^2+x+1)^2 | 1/(x^5+x) | 1/(x^2-2) | 1/(x^3+x+1) | x^2/(x^6+4)
 Exp[-2*x] | x*Exp[x] | x^3*Exp[-x] | Exp[-x^2] | x*Exp[-x^2] | x^2*Exp[-x^2] | Exp[x^2] | Exp[x]/x | Exp[x]*Sin[x] | x*Exp[x]*Sin[x] | Exp[-x]*Cos[3*x]
 1/(1+Exp[x]) | Exp[x]/(1+Exp[2*x]) | 1/(1+Exp[-x])^2 | Exp[2*x]/(1+Exp[x]) | Exp[Sqrt[x]] | 1/(Exp[x]+Exp[-x]) | Exp[1/x]/x^2 | (1+x)*Exp[x]*Log[x] | 2^x | x*2^x
 Log[x] | x*Log[x] | Log[x]^2 | Log[x]/x | Log[x]/x^2 | 1/(x*Log[x]) | Log[x^2+1] | x^2*Log[x+1] | Log[x+1]/x^2 | Log[x+Sqrt[x^2+1]] | x^3*Log[x]^2 | Log[1+Sqrt[x]]
 Sin[x]^2 | Sin[x]^3 | Sin[x]^2*Cos[x]^3 | Cos[x]^4 | Tan[x] | Tan[x]^2 | Tan[x]^3 | 1/Sin[x] | 1/Cos[x] | 1/Cos[x]^3 | 1/(2+Cos[x]) | 1/(1+Sin[x]) | Sin[x]/(1+Cos[x]^2) | 1/(3+5*Sin[x])
 x*Sin[x] | x^2*Cos[2*x] | x*Sin[x]^2 | Sin[2*x]*Cos[3*x] | Sin[x]/x | Cos[x]/x | Sin[Log[x]] | x/Cos[x]^2 | Sin[x]/(Sin[x]+Cos[x]) | Sin[Sqrt[x]] | Sin[x]*Exp[Cos[x]] | 1/(1+Tan[x])
 ArcTan[x] | x*ArcTan[x] | ArcSin[x] | x*ArcSin[x] | ArcTan[x]/x^2 | ArcSin[x]^2 | ArcTan[Sqrt[x]] | x^2*ArcTan[x] | ArcCos[x]
 Sqrt[x] | Sqrt[1-x^2] | Sqrt[x^2+1] | 1/Sqrt[x^2+1] | 1/Sqrt[1-x^2] | x^2/Sqrt[1-x^2] | x*Sqrt[x+1] | 1/(x*Sqrt[x+1]) | Sqrt[x^2+2*x+3] | x^3/Sqrt[x^2+1] | 1/(1+Sqrt[x]) | Sqrt[x]/(1+x) | 1/(x^2*Sqrt[x^2+1]) | Sqrt[(1-x)/(1+x)] | 1/(x^(1/2)+x^(1/3)) | (x+1)^(1/3) | 1/(1-x^2)^(3/2) | x*(1+x^2)^(5/2) | Sqrt[1+Exp[x]]
 Sinh[x] | Cosh[x]^2 | Tanh[x] | x*Sinh[x] | 1/Cosh[x]^2 | 1/Cosh[x] | Tanh[x]^2 | Exp[x]*Sinh[x]
 Erf[x] | x*Erf[x] | Exp[-x^2]*Erf[x] | Exp[-x^2]/x | Log[Log[x+2]]/(x+2) | Exp[a*x]*Cos[b*x] | 1/(a+b*x)^2 | x/(a+b*x) | 1/(a^2+b^2*x^2) | x^2*Exp[-a*x] | 1/(x*(K-x)) | 1/(r*x*(1-x/K)) | Exp[-(x-a)^2/(2*b^2)] | Sin[a*x+b]^2 | Log[a*x+b] | 1/(a+b*Exp[-r*x]) | x^a | x^a*Log[x]""".replace('\n', '|').split('|'):
    f = f.strip()
    add('antiderivatives', 'list', f'between(integrate({jl(f)}, x), x, 1//3, 7//10)', f'NIntegrate[({f})/.nox,{{x,1/3,7/10}},WorkingPrecision->30]')

for f in """Exp[-x], 0, Infinity | x^4*Exp[-x], 0, Infinity | Exp[-x^2], -Infinity, Infinity | x^2*Exp[-x^2], -Infinity, Infinity | 1/(x^2+1), -Infinity, Infinity | 1/(x^4+1), 0, Infinity | 1/x^2, 1, Infinity
 Exp[-a*x]*Sin[b*x], 0, Infinity | x*Exp[-r*x], 0, Infinity | Exp[-x]*Cos[x], 0, Infinity | Log[x], 0, 1 | x^3*Log[x], 0, 1 | 1/Sqrt[x], 0, 4 | 1/Sqrt[1-x^2], 0, 1 | Sqrt[4-x^2], -2, 2 | Sin[x]^4, 0, Pi | 1/(2+Cos[x]), 0, Pi | 1/(2+Cos[x]), 0, 2*Pi | 1/(5+4*Sin[x]), 0, 2*Pi
 x*Sin[x], 0, Pi | Abs[x-1], 0, 3 | Exp[-Abs[x]], -Infinity, Infinity | Sin[x]/x, 0, Infinity | x^2/(Exp[x]+Exp[-x])^0, 0, 2 | 1/(x^2+2*x+2), -Infinity, Infinity | x/(x^3+1), 0, Infinity | Exp[-x^2/(2*b^2)], 0, Infinity | x^2*(1-x)^3, 0, 1 | Exp[-x^2+a*x], -Infinity, Infinity | 1/(1+x)^3, 0, Infinity | Tanh[x], -1, 2 | Erf[x], 0, 2 | 1/(1+Exp[x]), 0, Infinity | Log[1+x]/x^2, 1, Infinity | x^2*Exp[-x]*Sin[x], 0, Infinity""".replace('\n', '|').split('|'):
    f, lo, hi = f.rsplit(',', 2)
    add('definite integrals', 'list', f'integrate({jl(f.strip())}, x, {jl(lo.strip())}, {jl(hi.strip())})', f'Integrate[{f},{{x,{lo},{hi}}},Assumptions->pos]')

for f in """x^x | x^2*Exp[-x]*Sin[3*x] | Log[Sin[x]] | ArcTan[x/(1+x^2)] | Sqrt[1+Sqrt[x]] | Exp[-x^2/2]*Erf[x] | Tan[x]/x | (x^2+1)^(1/3) | Sinh[x]*Cosh[2*x] | Exp[Sin[x]^2] | ArcSin[x^2] | ArcCos[x/2] | Log[x+Sqrt[1+x^2]] | Tanh[x]^3
 a*x/(b+x) | r*x*(1-x/K) | a*x^2/(1+a*b*x^2) | Exp[r*(1-x/K)]*x | x^y*y^x | Sin[x*y]/(x+y) | SinIntegral[x]*x | ExpIntegralEi[2*x] | CosIntegral[x^2] | Erfi[x]/x | Log[x]/Log[y] | 2^(x*y)""".replace('\n', '|').split('|'):
    f = f.strip()
    for m in (1, 2, 4): add('derivatives', 'list', f'nderiv({jl(f)}, x, {m})', f'D[{f},{{x,{m}}}]')
    add('derivatives', 'list', f'nderiv(diff({jl(f)}, y), x, 1)', f'D[{f},x,y]')
    add('Taylor series', 'list', f'taylor({jl(f)}, x, 1//2, 4)', f'Normal[Series[{f},{{x,1/2,4}}]]')
for f in 'Exp[x] | Sin[x]/x | (Exp[x]-1)/x | Log[1+x] | 1/(1-x-x^2) | Tan[x] | Exp[Sin[x]] | Cos[x]^(1/2) | ArcTan[x] | (1-Cos[x])/x^2 | Sqrt[1+a*x] | x/(Exp[x]-1) | Erf[x] | 1/(1+a*x)^b'.split('|'):
    add('Taylor series', 'list', f'taylor({jl(f.strip())}, x, 0, 6)', f'Normal[Series[{f},{{x,0,6}}]]')

for f in """Sin[x]/x, 0 | (1-Cos[x])/x^2, 0 | (Exp[x]-1-x)/x^2, 0 | (Tan[x]-x)/x^3, 0 | (Tan[x]-Sin[x])/x^3, 0 | (x^3-8)/(x-2), 2 | (Sqrt[x+4]-2)/x, 0 | (a^x-b^x)/x, 0 | (Sin[a*x])/(Sin[b*x]), 0 | Log[1+a*x]/x, 0 | (1+a*x)^(1/x), 0
 (1+a/x)^x, Infinity | (1+1/x)^(x^2)/Exp[x], Infinity | Log[x]/x, Infinity | x^3*Exp[-x], Infinity | Sqrt[x^2+a*x]-x, Infinity | (3*x^3-2*x)/(5*x^3+1), Infinity | x*(Log[x+1]-Log[x]), Infinity | ArcTan[x], Infinity | ArcTan[x], -Infinity | (2^x+3^x)^(1/x), Infinity | x^(1/x), Infinity
 x*Sin[1/x], Infinity | Erf[x], Infinity | Tanh[a*x], Infinity | (Log[x]-Log[a])/(x-a), a | (x^b-a^b)/(x-a), a | (Cos[x]-1+x^2/2)/x^4, 0 | (Exp[x]-Exp[-x]-2*x)/(x-Sin[x]), 0 | (1/x-1/Sin[x]), 0 | (1/x-1/(Exp[x]-1)), 0 | (Cos[x])^(1/x^2), 0 | K/(1+(K-1)*Exp[-r*x]), Infinity | (1-(1-a*x)^b)/x, 0 | (Exp[a*x]-1)/(Exp[b*x]-1), 0 | x^2/(Sqrt[x^4+3]+x), Infinity | (1-Exp[-2*a*x])/(1-Exp[-2*b*x]), 0""".replace('\n', '|').split('|'):
    f, z = f.rsplit(',', 1)
    add('limits', 'list', f'limit({jl(f.strip())}, x, {jl(z.strip())})', f'Limit[{f},x->{z},Assumptions->pos]')
for f, z, d in (('Abs[x]/x', '0', 'right'), ('Abs[x]/x', '0', 'left'), ('x^x', '0', 'right'), ('x*Log[x]', '0', 'right'), ('Exp[-1/x]/x^2', '0', 'right'), ('Sqrt[x]*Log[x]^2', '0', 'right'), ('ArcTan[1/x]', '0', 'left'), ('Exp[1/x]', '0', 'left')):
    add('limits', 'list', f'limit({jl(f)}, x, {z}; dir = :{d})', f'Limit[{f},x->{z},Direction->"{"FromAbove" if d == "right" else "FromBelow"}"]')

for f in """k, 1, N | k^2, 1, N | k^5, 1, N | k^3-2*k, 2, N | (1/2)^k, 0, N | k*(1/2)^k, 0, N | k^2*3^k, 1, N | 1/(k*(k+1)), 1, N | 1/(k*(k+2)), 1, N | p^k, 0, N | k*p^k, 1, N | (a+b*k)*p^k, 0, N
 (1/2)^k, 0, Infinity | k*(1/3)^k, 0, Infinity | k^2*(1/2)^k, 1, Infinity | p^k, 1, Infinity | k*p^k, 0, Infinity | k^2*p^k, 0, Infinity | 1/k^2, 1, Infinity | 1/k^4, 1, Infinity | 1/(k*(k+1)), 1, Infinity | 1/(k*(k+3)), 1, Infinity""".replace('\n', '|').split('|'):
    f, lo, hi = [q.strip() for q in f.rsplit(',', 2)]
    j = f'summation({jl(f)}, k, {lo}, {"m" if hi == "N" else "∞"})'
    add('sums', 'list', j + (' |> (q -> subs(q, m => 9))' if hi == 'N' else ''), f'Sum[{f},{{k,{lo},{"9" if hi == "N" else hi}}}]')
for j, w in (('r^k/factorial(k), k, 0, ∞', 'r^k/k!,{k,0,Infinity}'), ('k*r^k/factorial(k), k, 0, ∞', 'k*r^k/k!,{k,0,Infinity}'), ('binomial(8, k)*p^k*(1-p)^(8-k)*k, k, 0, 8', 'Binomial[8,k]*p^k*(1-p)^(8-k)*k,{k,0,8}'),
             ('binomial(8, k)*p^k*(1-p)^(8-k)*k^2, k, 0, 8', 'Binomial[8,k]*p^k*(1-p)^(8-k)*k^2,{k,0,8}')):
    add('sums', 'list', f'summation({j})', f'Sum[{w}]')

for f in """x^2-3*x+1 | x^2+x+1 | a*x^2+b*x-c | x^3-6*x^2+11*x-6 | x^3-2 | x^3-3*x+1 | x^3+x+1 | x^4-5*x^2+4 | x^4+1 | x^4+x+1 | x^5-x-1 | x^6-1 | 2*x^3-x^2-8*x+4 | x^4-10*x^2+1 | (x^2+1)*(x-3)^1 | x^3+a*x""".replace('\n', '|').split('|'):
    f = f.strip()
    add('polynomial equations', 'set', f'solve({jl(f)}, x)', f'DeleteDuplicates[x/.Solve[({f})==0,x]]')
for eq in """Exp[2*x]==5 | Exp[x]+Exp[-x]==4 | Log[x]+Log[x+1]==1 | Sqrt[x+3]==x-1 | a*Exp[-b*x]==c/10 | x/(a+x)==b/2 | 2^x==7 | Log[x]^2==4 | 1/x+1/(x+1)==1 | Sqrt[x]+x==6 | r*(1-x/K)==a*x/(1+x) | Exp[-r*x]==1/2 | x^(3/2)==5 | (x^2-1)/(x+2)==a""".replace('\n', '|').split('|'):
    l, rr = eq.strip().split('==')
    add('equations', 'set', f'solve({jl(l)} ~ {jl(rr)}, x)', f'DeleteDuplicates[x/.Quiet[Solve[({l}=={rr})/.nox,x,Reals]]]')
for eqs in """x+y-a, x-y-b | x^2+y^2-1, x-y | x*y-1, x+y-3 | x*(1-x-a*y/3), y*(1-y-b*x) | x^2-y, y^2-x | x*(r-r*x/K-y), y*(b*x-c/3) | x+2*y-3, 2*x-y+1 | x^2-y^2-a, x*y-b""".replace('\n', '|').split('|'):
    e, g = eqs.strip().split(', ')
    add('systems', 'set', f'[complex(evalf(s[x], PT...)) + 10*evalf(s[y], PT...) for s in solve([{jl(e)}, {jl(g)}], [x, y])]', f'(x+10y)/.Solve[{{{e}==0,{g}==0}},{{x,y}}]')

mats = ['1 2;3 4', 'a b;c 1', '2 1 0;1 3 1;0 1 4', '0 1 0;0 0 1;1 -3 3', '1-p p;p/2 1-p/2', '0 2 3;1/2 0 0;0 1/3 0', '1 2 3;4 5 6;7 8 10', 'a 0 b;0 1 0;b 0 a', '0 1;-1 0', '-r 0;r -a', '2 1;0 2', '1/2 1/4 1/4;1/3 1/3 1/3;1/5 2/5 2/5']
for m in mats:
    j, w, d = jmat(M(m)), wmat(M(m)), len(M(m))
    add('matrices', 'list', f'det({j})', f'Det[{w}]'); add('matrices', 'set', f'eigvals({j})', f'Eigenvalues[{w}]')
    add('matrices', 'list', f'inv({j})', f'Transpose[Inverse[{w}]]') if m != '' else 0
    add('matrices', 'list', f'charpoly({j}, x)', f'(-1)^{d}*CharacteristicPolynomial[{w},x]')
    add('matrices', 'list', f'matpow({j}, 7)', f'Transpose[MatrixPower[{w},7]]'); add('matrices', 'list', f'matexp({j}, t)', f'Transpose[MatrixExp[({w})*t]]')
    if d == 2: add('matrices', 'list', f'subs(matpow({j}, k), k => 6)', f'Transpose[MatrixPower[{w},6]]')

for f, w, ic in (('r*n*(1-n/K)', 'r*u[t]*(1-u[t]/K)', '1/3'), ('a-b*n', 'a-b*u[t]', '2'), ('-a*n^2', '-a*u[t]^2', '2'), ('r*n*(1-n/K)-b*n', 'r*u[t]*(1-u[t]/K)-b*u[t]', '1/3'), ('n*t', 'u[t]*t', '1/2'),
                 ('-n+exp(-t)', '-u[t]+Exp[-t]', '2'), ('-n+sin(t)', '-u[t]+Sin[t]', '1'), ('a*n*(1-n)', 'a*u[t]*(1-u[t])', '1/10'), ('(1-n)*(2-n)', '(1-u[t])*(2-u[t])', '1/2'), ('-r*n*log(n/K)', '-r*u[t]*Log[u[t]/K]', '1/3'), ('1+n^2', '1+u[t]^2', '1/10'), ('-sqrt(n)', '-Sqrt[u[t]]', '4'), ('n/(1+t)', 'u[t]/(1+t)', '2')):
    ti = '1/3'
    add('differential equations', 'list', f'subs(dsolve({jl(f)}, n, t; ic = {jl(ic)}), t => 1//3)', f'NDSolveValue[{{u\'[t]==({w})/.nots,u[0]=={ic}}},u[1/3],{{t,0,1/3}},WorkingPrecision->30,PrecisionGoal->16,AccuracyGoal->16]')
for m, ic in (('-1 1;1 -2', '1 0'), ('0 1;-1 0', '1 1/2'), ('-a b;0 -c', '1 2'), ('1 2;2 1', '1 0'), ('-1 1;0 -1', '1 1')):
    A, v = M(m), ic.split()
    rows = ', '.join(f'({jl(A[i][0])})*x + ({jl(A[i][1])})*y' for i in (0, 1))
    add('differential equations', 'list', f'(s = dsolve([{rows}], [x, y], t; ic = [{jl(v[0])}, {jl(v[1])}]); s isa AbstractDict ? [s[x], s[y]] : s)', f'MatrixExp[({wmat(A)})*t].{{{v[0]},{v[1]}}}')
for f, w, ic in (('r*n', 'r*u', '2'), ('a*n+b', 'a*u+b', '1/2'), ('r*n/(1+(r-1)*n/K)', 'r*u/(1+(r-1)*u/K)', '1/3'), ('n/(1+a*n)', 'u/(1+a*u)', '1/2'), ('n/2+1', 'u/2+1', '5')):
    add('recurrences', 'list', f'subs(rsolve({jl(f)}, n, t; ic = {jl(ic)}), t => 6)', f'Nest[Function[u,{w}],{ic},6]')

for f in ('Erf', 'Erfi', 'ExpIntegralEi', 'SinIntegral', 'CosIntegral', 'Gamma'):
    for v in ('1/100', '1/3', '1', '5/2', '4', '7', '12', '30') + (() if f == 'CosIntegral' else ('-1/3', '-5/2', '-13/2')):
        if f == 'Erfi' and v == '30': continue
        add('special functions', 'list', f'{FUN[f]}(toterm({jl(v)}))', f'{f}[{v}]')

pt = '{' + ','.join(f'{k}->{v}' for k, v in POINT.items()) + '}'
wl = [f'pt={pt}; nox=DeleteCases[pt,x->_]; nots=DeleteCases[pt,t->_]; pos=And@@(#>0&/@{{{",".join(POINT)}}})&&p<1; out={{}};',
      'num[z_]:=Module[{w=N[z,20]},If[NumericQ[w],ToString[CForm[N[Re[w]]],CharacterEncoding->"ASCII"]<>" "<>ToString[CForm[N[Im[w]]]],"FAIL"]];',
      'one[i_,e_]:=Module[{v=Quiet[TimeConstrained[e/.pt,20,$Failed]]},AppendTo[out,ToString[i]<>"\\t"<>StringRiffle[num/@Flatten[{v}],","]]];', 'SetAttributes[one,HoldRest];']
wl += [f'one[{i},{w}];' for i, (_, _, _, w) in enumerate(C)]
if __name__ == '__main__':
    d = tempfile.mkdtemp(); src, res = os.path.join(d, 'q.wl').replace('\\', '/'), os.path.join(d, 'a.txt').replace('\\', '/')
    open(src, 'w').write('\n'.join(wl + [f'Export["{res}",StringRiffle[out,"\\n"],"Text"]; Export["{res}.v",$Version,"Text"];']))
    subprocess.run([WOLFRAM, '-noprompt', '-run', f'Get["{src}"]; Exit[]'], stdin=subprocess.DEVNULL, check=False)
    ans = dict(l.split('\t') for l in open(res).read().split('\n'))
    bad = 0
    with open(os.path.join(HERE, 'wolfram.tsv'), 'w', encoding='utf-8', newline='\n') as o:
        o.write('# written by wolfram.py; answers from Wolfram Language ' + open(res + '.v').read().strip() + '\n')
        o.write('# at ' + ', '.join(f'{k} = {jl(v)}' for k, v in POINT.items()) + '\n')
        for i, (g, kind, j, w) in enumerate(C):
            a = ans.get(str(i), 'FAIL')
            if 'FAIL' in a or a == '': bad += 1; print('no answer:', w, a); continue
            o.write(f'{g}\t{kind}\t{j}\t{a}\n')
    print(len(C), 'problems,', bad, 'without an answer')
