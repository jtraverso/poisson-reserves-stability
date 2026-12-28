"""Exact pair inclusion reader using the proved mixed-bank formula G.2.

Lambda coefficients are rational. No bank is sampled; auxiliary atoms are
summed exactly. This is not a Lean audit.
"""
from fractions import Fraction as F
from itertools import product,permutations,combinations
from functools import lru_cache
import sympy as S

def mul(a,b):
    out=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out

def bankq(d,k):
    out=F(1)
    for u in range(k):
        assert d-2*u>0
        out/=d-2*u
    return out

def avoidance(d,k,b):
    pol=[F(1)]
    for _ in range(k-b):pol=mul(pol,[1,-1])
    for _ in range(b):pol=mul(pol,[1,-1,-1])
    return sum(v*bankq(d,j) for j,v in enumerate(pol) if v)

class TwoBlocks:
    def __init__(self,shared,d,phase='rescue'):
        assert phase in ('rescue','redirection')
        self.shared=shared;self.d=d;self.phase=phase
        self.rows=[tuple(range(3)),tuple(range(shared))+tuple(range(3,6-shared))]
        self.allrows=tuple(range(6-shared))
        self.request={r:tuple(i for i in range(2) if r in self.rows[i]) for r in self.allrows}
        self.edges=tuple((i,r,c) for i in range(2) for r in self.rows[i] for c in range(2))
        self.us=[tuple(permutations(rr,2)) for rr in self.rows]
        self.zs=list(product(*(rs if len(rs)==2 else rs+(None,) for rs in self.request.values())))
        self.L=1-F(1,d)-F(3,8*d*(d-2))
        self.private=[F(1,3),1/(6*d*self.L)] if phase=='rescue' else [F(0),F(1,3)]
    @staticmethod
    def compatible(es):
        return len({r for i,r,c in es})==len(es) and len({(i,c) for i,r,c in es})==len(es)
    def maximal_supports(self):
        ans=[]
        for n in range(1,5):
            for ss in combinations(self.edges,n):
                if not self.compatible(ss):continue
                if any(self.compatible(ss+(e,)) for e in self.edges if e not in ss):continue
                ans.append(ss)
        return ans
    @lru_cache(None)
    def inclusion(self,ss):
        assert self.compatible(ss)
        accum=[F(0)]*(len(ss)+1)
        for u in product(*self.us):
            if any(u[i][c]!=r for i,r,c in ss):continue
            maps=[{r:c for c,r in enumerate(uu)} for uu in u]
            for B in product((0,1),repeat=2):
                prior=F(1,36)*F(1,2**len(self.allrows))
                for bb in B:prior*=F(3,4) if bb else F(1,4)
                for zz in self.zs:
                    Z=dict(zip(self.allrows,zz))
                    pin=[sum(Z[r]==i for r in u[i]) if B[i] else 0 for i in range(2)]
                    triggers=0;births=[];pol=[F(1)];impossible=False
                    for i,r,c in ss:
                        other=Z[r]
                        if other==i:
                            if not B[i]:births.append(i)
                        elif other is None:
                            births.append(i);pol=mul(pol,self.private)
                        elif r not in maps[other]:
                            births.append(i)
                            if self.phase=='redirection':pol=mul(pol,[0,1])
                        elif B[other] or self.phase=='redirection':impossible=True;break
                        else:triggers+=1;pol=mul(pol,[0,1])
                    if impossible:continue
                    k=len(births);b=sum(pin[i]==1 for i in births)
                    assert triggers+k+b<=(self.d+1)//2
                    f=bankq(self.d,triggers)*avoidance(self.d-2*triggers,k,b) if k else bankq(self.d,triggers)
                    assert f>=0
                    for j,v in enumerate(pol):accum[j]+=prior*f*v
        return tuple(accum)
    def value(self,ss,t):
        return sum(v*t**j for j,v in enumerate(self.inclusion(tuple(ss))))
    def marginal_poly(self):
        d=self.d
        return (F(2,9)-F(7,72*d)-F(1,48*d*(d-2)),F(1,36*d)) if self.phase=='rescue' else (F(1,6)-F(1,24*d),self.L/18)
    def matrix(self,ss,t):
        pp=self.marginal_poly();p=pp[0]+pp[1]*t
        return S.Matrix([[S.Rational(1) if i==j else 1-S.Rational(self.value((ss[i],ss[j]),t)/p**2) for j in range(len(ss))] for i in range(len(ss))])

if __name__=='__main__':
    for sh in [2,3]:
        net=TwoBlocks(sh,7)
        for e in net.edges:
            got=net.inclusion((e,))
            expected=(F(2,9)-F(7,72*7)-F(1,48*7*5),F(1,36*7))
            assert got==expected,(e,got,expected)
        supports=net.maximal_supports()
        print('class',sh,'supports',len(supports),'ranks',sorted(set(map(len,supports))))
        for t in [F(0),F(1,2),F(1)]:
            vals=[]
            for ss in supports:
                M=net.matrix(ss,t)
                assert M.is_positive_definite
                v=M.inv()*S.ones(len(ss),1)
                assert all(x>0 for x in v)
                vals.append((S.Rational(1)/sum(v),ss))
            w=min(vals,key=lambda x:x[0])
            print('lambda',str(t),'gamma_times_s',str(2*w[0]),float(2*w[0]),'at',w[1])
