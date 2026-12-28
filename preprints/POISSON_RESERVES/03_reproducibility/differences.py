"""Equation (8). Build the forward differences independently from the defining product."""
from fractions import Fraction as Q

cases = 0
for d in (5, 13, 47, 167, 191):
    j = (d + 1) // 2
    rho = [Q(1)]
    for r in range(j):
        rho.append(rho[-1] * d / (d - 2*r))
    delta = [rho]
    for _ in range(j):
        row = delta[-1]
        delta.append([y - x for x, y in zip(row, row[1:])])
    assert delta[1][0] == 0
    for r in range(j-1):
        assert d*delta[2][r] == 2*rho[r+2] + 2*r*delta[1][r+1]
    for n in range(1, j):
        for r in range(j-n):
            lhs = (d-2*r-2*n)*delta[n+1][r]
            rhs = 2*(r+2*n)*delta[n][r] + 2*n*delta[n-1][r]
            assert lhs == rhs and lhs >= 0, (d,r,n)
            cases += 1
    # At r=n=1, omitting the product-rule term changes the answer.
    assert (d-4)*delta[2][1] - (4*delta[1][1] + 2*rho[1]) == Q(4,d-2)
assert cases == 8346
assert Q(66,125)*Q(125,528) == Q(1,8)
assert Q(80265185000000,2900000**2) == Q(1001,1000)*Q(553,58)
print('PASS forward differences',cases,'cases, second difference and root constants')
