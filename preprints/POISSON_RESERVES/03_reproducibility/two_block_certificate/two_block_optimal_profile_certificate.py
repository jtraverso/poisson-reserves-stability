"""Exact certificates for both complete paths at s=2,d=7.

All real times are covered by Bernstein coefficients, not time sampling.
The local atom formula used by the reader is G.2 from the inspected source.
"""
from two_block_pair_oracle import *
from math import comb
from pathlib import Path
import json

GAMMA=F(22425197419,365142833064)

def power(a,n):
    out=[F(1)]
    for _ in range(n):out=mul(out,a)
    return out

def bernstein(a,n=None):
    if n is None:n=len(a)-1
    a=list(a)+[F(0)]*(n+1-len(a))
    return [sum(a[i]*F(comb(k,i),comb(n,i)) for i in range(k+1)) for k in range(n+1)]

def matrix_minors(M):
    ans=[]
    for k in range(1,M.rows+1):
        for ids in combinations(range(M.rows),k):
            ans.append(M.extract(ids,ids).det())
    return ans

rows=[];counts={'marginal_identities':0,'maximal_supports':0,'bernstein_matrices':0,'principal_minors':0,'scalar_polynomials':0,'scalar_bernstein_coefficients':0}
for phase in ['redirection','rescue']:
    for shared in [2,3]:
        net=TwoBlocks(shared,7,phase)
        pp=net.marginal_poly();pp2=power(pp,2)
        for e in net.edges:
            assert net.inclusion((e,))==pp
            counts['marginal_identities']+=1
        for ss in net.maximal_supports():
            counts['maximal_supports']+=1
            n=len(ss)
            pair={}
            for i,j in combinations(range(n),2):pair[i,j]=net.inclusion((ss[i],ss[j]))
            N=[S.Matrix(n,n,lambda i,j:S.Rational((1-GAMMA)*pp2[k]-(pair[min(i,j),max(i,j)][k] if i!=j else 0))) for k in range(3)]
            Bs=[N[0],N[0]+N[1]/2,N[0]+N[1]+N[2]]
            minors=[matrix_minors(B) for B in Bs]
            assert all(x>=0 for rr in minors for x in rr),(phase,shared,ss,'matrix',min(x for rr in minors for x in rr))
            counts['bernstein_matrices']+=3
            counts['principal_minors']+=sum(map(len,minors))
            certificate={'phase':phase,'shared_rows':shared,'support':ss,'matrix_bernstein_minors':[[str(x) for x in rr] for rr in minors],'higher':[]}
            for j in range(3,n+1):
                for subset in combinations(ss,j):
                    if n==4 and j==3:
                        private=sum(len(net.request[r])==1 for i,r,c in subset)
                        target=F(27,16) if private==2 else F(81,32)
                    elif j==3:target=F(81,32)
                    else:target=F(81,16)
                    jp=net.inclusion(subset);p_pow=power(pp,j)
                    gap=[target*x-y for x,y in zip(p_pow,jp)]
                    bs=bernstein(gap,j)
                    assert all(x>=0 for x in bs),(phase,shared,subset,'scalar',bs)
                    counts['scalar_polynomials']+=1
                    counts['scalar_bernstein_coefficients']+=len(bs)
                    certificate['higher'].append({'subset':subset,'target_normalized_inclusion':str(target),'inclusion_polynomial':[str(x) for x in jp],'gap_bernstein':[str(x) for x in bs]})
            rows.append(certificate)

# The only nontrivial activity optimization for four-point supports.
t=S.symbols('t',real=True)
identity=S.Rational(4,5)-S.Rational(81,64)*t*(1-t)*(3-t)-(S.Rational(11,11520)+S.Rational(81,64)*(t-S.Rational(25,54))**2+S.Rational(9,64)*(19-9*t)*(t-S.Rational(4,9))**2)
assert S.expand(identity)==0
assert F(4,5)<(1-GAMMA)*(1-2*GAMMA)
assert F(9,16)<(1-GAMMA)*(1-2*GAMMA)
assert F(243,512)<(1-GAMMA)*(1-2*GAMMA)*(1-3*GAMMA)

receipt={'status':'PASS_EXACT_RATIONAL','lean_verified':False,'scope':'s=2,d=7; both complete paths; every real time; all activities through rank; zero tail by support','reserve':str(GAMMA),'counts':counts,'activity_cubic_identity':'PASS','rows':rows}
dest=Path(__file__).with_name('two-block-optimal-profile-certificate.json')
dest.write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({k:v for k,v in receipt.items() if k!='rows'},indent=2))
