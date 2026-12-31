"""Recompute the comparisons in Sections 4–6 and Appendix A with exact fractions."""
from fractions import Fraction as Q
from math import comb, factorial, prod

mu, g = Q(384425,1732752), Q(18351,200000)
z = Q(191644,861831)
u, b = z-Q(1,8), (6*z-1)/16
D = [prod(191-2*i for i in range(j)) for j in range(97)]
assert z-u/191-b/D[2] == mu and 1-mu/z < Q(1,48)
def fall(n,j):
    return comb(n,j)*factorial(j)
def conv(f,h):
    a = [0]*(len(f)+len(h)-1)
    for i,x in enumerate(f):
        for j,y in enumerate(h):
            a[i+j] += x*y
    return a
def caps(n,c):
    a = [Q(1)]
    for j in range(n):
        a.append(a[-1]*n*mu*(1-j*c/n))
    return a
def worst(n,L,c):
    B = caps(n,c)
    return min((B[j]/fall(L,j),j) for j in range(1,L+1))
def witness(n,L,v,limit):
    a = int(n*mu)
    p = n*mu-a-(L-a)*v
    assert min(p,v,1-p-v)>0
    for j in range(1,limit+1):
        assert (1-p-v)*fall(a,j)+p*fall(a+1,j)+v*fall(L,j)<=B[j]
def risks(P,L):
    return sum(P[L:]),sum((i-L+1)*P[i] for i in range(L,len(P)))

c = [sum(Q(-1,4)**i*Q(48,48-i)*comb(48-i,i)*comb(48-2*i,a-2*i)
         for i in range(1+a//2))/comb(48,a) for a in range(49)]
h = [sum(comb(r,a)*u**(r-a)*b**a*c[a]/D[r+a] for a in range(r+1)) for r in range(49)]
M = [comb(48,j)*sum((-1)**r*comb(j,r)*z**(j-r)*h[r] for r in range(j+1)) for j in range(49)]
assert min(M)>0 and M[1]==48*mu
for n,L,budget,lo,bad,success in [(48,26,Q(1,5000),823170908,Q(21,100000),26),
                                   (96,52,Q(7,10**8),626120607,Q(8,10**8),51)]:
    B = caps(n,g)
    vmax = worst(n,L,Q(0))[0]
    assert all(B[j]>vmax*fall(L,j) for j in range(1,L+1) if 2*j<L+1)
    witness(n,L,vmax,int(n*mu)+1)
    witness(n,L-1,bad,n)
    assert worst(n,L-1,g)[0]>bad>budget
    assert worst(n,L,Q(lo,10**10))[0]>budget>worst(n,L,Q(lo+1,10**10))[0]
    ceiling = Q(58,553)
    cap, order = worst(n,L-1,ceiling)
    lower, expected = (Q(47,10**5),15) if n==48 else (Q(14,10**8),31)
    assert order==expected and cap>lower>budget
    B = caps(n,ceiling)
    witness(n,L-1,cap,n)
    print("Common ceiling",n,L-1,order,format(float(cap),".9e"))
    B = caps(n,g)
    for rate in [Q(0),Q(1,91),g]:
        prob,j=worst(n,L,rate)
        print("Table 2",n,j,format(float(prob),".8e"))
    binom=[comb(n,i)*z**i*(1-z)**(n-i) for i in range(n+1)]
    print("Proposal bound",n,*map(float,risks(binom,L)))
    assert max(risks(binom,L))<budget
    A = M if n==48 else conv(M,M)
    P = [sum((-1)**(j-i)*comb(j,i)*A[j] for j in range(i,n+1)) for i in range(n+1)]
    assert sum(P)==1 and all(x>=Q(1,8)**i*Q(2,3)**(n-i) for i,x in enumerate(P))
    assert all(sum(comb(i,j)*x for i,x in enumerate(P))==a for j,a in enumerate(A))
    for d in [success,success+1]:
        pr,cost=risks(P,n-d+1)
        print("Table 3",n,d,format(float(pr),".6e"),format(float(cost),".6e"))
        if d==success:
            assert cost < (Q(11,10**5) if n==48 else Q(4,10**8)) < budget
        else:
            assert pr > (Q(24,10**5) if n==48 else Q(8,10**8)) > budget

q = [(i+1)*M[i+1]/(mu*M[i]) for i in range(48)]+[Q(0)]
C = 48-q[1]
assert C==Q(93761519147114212373024673,93761766490885167566443750)
assert all(q[i]>q[i+1] and q[i]<=48-C*i for i in range(48))
assert all(q[i]/(48-i)<q[i+1]/(47-i) for i in range(47))
loss=[48-C*i-q[i] for i in range(49)]
coeff=[]
for ell in range(4):
    j=48-ell
    v=loss[j]/(fall(j,2)*factorial(ell))
    coeff.append(v)
    loss=[x-v*fall(i,2)*fall(48-i,ell) for i,x in enumerate(loss)]
    assert min(loss)>=0
    print("Transition",ell+2,format(float(v*fall(47,ell+1)),".14e"))
u,v,w,s=coeff
assert u>=240*v and v>=1000*w and w>=1000*s and s>0


# Uniform low-order check in the high-threshold theorem.
checks=0
for a in range(10,128):
    low=1-Q(2*a-1,4*(a+1)**2)
    top=Q((a+1)**a,fall(2*a+1,a))
    for j in range(2,a+2):
        assert low+top<=1,(a,j)
        checks+=1
        low*=Q(a+1-j,1)/(a-Q(j,2))
        top*=Q(2*a+3-j,a+1)
print("Low orders",checks,"PASS")
def prob(n,p):
    return [comb(n,i)*p**i*(1-p)**(n-i) for i in range(n+1)]
for n,limit,d in [(48,Q(1,5000),26),(96,Q(7,10**8),51)]:
    A=M if n==48 else conv(M,M)
    exact=[factorial(i)*x for i,x in enumerate(A)]
    assert all(x<=y for x,y in zip(exact,caps(n,C)))
    for name,B in [("C",caps(n,C)),("envelope",exact)]:
        for demand in (d-1,d):
            L=n-demand+1
            v,j=min((B[i]/fall(L,i),i) for i in range(1,L+1))
            assert 2*j>=L+1
            witness(n,L,v,n)
            assert (v<limit if demand<d else v>limit)
            print(name,n,L,j,format(float(v),".8e"))
    L=n-d+1
    yes=risks(prob(n,z),L)
    no=risks(prob(n,z),L-1)[0]-n*(z-mu)*risks(prob(n-1,z),L-2)[0]
    assert max(yes)< (Q(11,10**5) if n==48 else Q(4,10**8)) < limit < (Q(23,10**5) if n==48 else Q(77,10**9)) < no
    print("Proposal comparison",n,float(max(yes)),float(no))
print("PASS")