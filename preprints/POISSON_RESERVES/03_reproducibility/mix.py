"""Check two fixed coefficient tests and the weighted bound using exact arithmetic."""
from fractions import Fraction as F
from importlib.metadata import version
from math import factorial, prod
from certo.certificate import polynomial_nonneg_certificate, verify
from certo.polynomials import Poly

def check(n):
    p = Poly(('x',), {(0,): F(n)} if n else {})
    return verify(polynomial_nonneg_certificate(dict(parameters=['x'],
        poly=p.serialize(),box={'x':['0','1']},holds=True,tree=None))).ok

def coeff(x,y,j,a,b):
    v = [1]+[0]*j
    for w in [a]*x+[b]*y:
        for i in range(j,0,-1):
            v[i] += w*v[i-1]
    return v[j]

def moment(j,a,b):
    return (F(384425,72198)*(a+b))**j * prod(1-i*F(18351,9600000)
        for i in range(j)) / factorial(j)

u = (15,8,27)
v = (16,11,29)
points = [(x,y) for x in range(25) for y in range(25) if x+2*y >= 42]
M,N = moment(*u),moment(*v)
A,B = [dict((p,coeff(*p,*t)) for p in points) for t in (u,v)]

cut = 8467462375634925211258866055
assert not check(-1)
assert len(points) == 244
for p in points:
    assert check(23*A[p]+B[p]-cut)
assert [p for p in points if 23*A[p]+B[p]==cut]==[(10,16)]
bound = (23*M+N)/cut
assert check(99537*bound.denominator-10**9*bound.numerator-1)
old = moment(16,25,69)/coeff(0,21,16,25,69)
assert check(91*old-100*bound)
print('Certo Math',version('certo-math'),'PASS, negative control rejected')
print(len(points),'event states, minimum',cut,'at (10,16)')
print('Exact bound',bound)
print('Decimal',float(bound),'relative reduction from R3',float(1-bound/old))
