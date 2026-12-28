"""Outward enclosure of the Poisson minimum in Table 4. Python 3.12."""
from fractions import Fraction as Q
from math import factorial
from certo.certificate import polynomial_nonneg_certificate, verify
from certo.polynomials import Poly

def positive(q):
    n = q.numerator - 1
    p = Poly(('x',), {(0,): Q(n)} if n else {})
    return verify(polynomial_nonneg_certificate(dict(parameters=['x'],
        poly=p.serialize(), box={'x':['0','1']}, holds=True, tree=None))).ok

def series(x):
    return sum(x**k/factorial(k) for k in range(81))

mu = Q(384425,36099)
l,h = Q('1.75161511328'),Q('1.75161511329')
def derivative(u): return mu*u*(2*u+1)-84
def x(u): return mu*(u+u*u-2)/2
assert not positive(Q(0))
assert positive(-derivative(l)) and positive(derivative(h))
assert positive(x(l)) and positive(82-x(h))
low = series(x(l))/h**42
high = (series(x(h))+x(h)**81/factorial(81)/(1-x(h)/82))/l**42
assert positive(low-Q('0.000197756')) and positive(Q('0.000197757')-high)
print('PASS, derivative bracket and Taylor bounds, 6 strict signs with Certo')
print('Enclosure (rounded here for display)',float(low),float(high))
