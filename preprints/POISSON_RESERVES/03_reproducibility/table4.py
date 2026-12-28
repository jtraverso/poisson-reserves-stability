"""Rows 1-6 of Table 4, using exact fractions and directed rounding."""
from fractions import Fraction as F
from math import prod
mu=F(384425,36099)
g=F(18351,200000)
for stages,rate,j,printed,direction in [
 (1,0,16,'0.000246154190',1),
 (1,F(1,91*48),16,'0.000239475963',1),
 (1,g/48,16,'0.000195248083',1),
 (2,F(1,91*96),31,'9.063413e-8',-1),
 (2,F(1,1048),32,'6.010737e-8',1),
 (2,g/96,32,'6.005924e-8',1)]:
    bounds=[prod(stages*mu*(1-i*rate)/(26*stages-i) for i in range(k)) for k in range(1,26*stages+1)]
    value=min(bounds)
    print(stages,bounds.index(value)+1,float(value),printed,direction*(F(printed)-value)>0)
    assert value==bounds[j-1] and direction*(F(printed)-value)>0
