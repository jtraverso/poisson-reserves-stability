"""Exact finite tests for Section 7.3. Run with certo-math==0.41.0."""
from fractions import Fraction as F
from importlib.metadata import version
from math import comb, factorial, prod
from certo.certificate import polynomial_nonneg_certificate, verify
from certo.polynomials import Poly

def test(n):
    p = Poly(('x',), {(0,): F(n)} if n else {})
    return verify(polynomial_nonneg_certificate(dict(parameters=['x'],
        poly=p.serialize(),box={'x':['0','1']},holds=True,tree=None))).ok

def score(x,y):
    # Successive multiplication, independent of the binomial sum in Lean.
    v = [1]+[0]*16
    for w in [25]*x+[69]*y:
        for i in range(16,0,-1):
            v[i] += w*v[i-1]
    return v[16]

assert not test(-1)
cut = comb(21,16)*69**16
front = [(42-2*y,y) for y in range(9,22)]
count = 0
for x in range(25):
    for y in range(25):
        if x+2*y >= 42:
            assert test(score(x,y)-cut)
            count += 1
assert [pt for pt in front if score(*pt)==cut]==[(0,21)]
mu = F(384425,36099)
g = F(18351,200000*48)
def profile(j):
    return prod(1-a*g for a in range(j))
u = (47*mu)**16*profile(16)/(factorial(16)*cut)
v = F(4,7)**42*sum((mu*F(45,32))**j*profile(j)/factorial(j) for j in range(49))
assert test(109462*u.denominator-10**9*u.numerator-1)
assert test(F(69,100)*v-u)
print('Certo Math', version('certo-math'), 'PASS, states',count,'negative control rejected')
print('Minimum score',cut,'at (0,21)')
print('Coefficient bound',u, float(u))
print('Truncated mgf at 7/4',float(v),'relative reduction',float(1-u/v))
