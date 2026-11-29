"""Exact combinatorial model for pandigital cubes and their near misses (C1).

For a uniform b-digit string with nonzero leading digit, conditioned on its digit
sum mod b-1, computes the probability of 0, 1 and 2 repeated digits ("def0..def2")
by enumerating digit multisets that keep the digit sum class. Multiplied by the
number of n in the valid residue classes, this predicts the counts of
pandigital_cubes.c before any edge correction. `obs` holds those counts.
python3 cube_model_nearmiss.py
"""
from math import factorial
from itertools import combinations
obs={14:(0,2,134),15:(0,0,228),16:(1,1,369),17:(7,10,2509),18:(1,3,1063),19:(10,14,5373),20:(7,7,2967),22:(12,18,8734),23:(20,16,14729),24:(18,27,25092)}
def icbrt_ceil(x):
    n=int(round(x**(1/3)))
    while n>1 and (n-1)**3>=x: n-=1
    while n**3<x: n+=1
    return n
def arr(b, mult):
    """arrangements of a multiset (dict value->mult, total b) with nonzero leading digit"""
    tot=factorial(b)
    for v,k in mult.items(): tot//=factorial(k)
    if mult.get(0,0)>0:
        m2=dict(mult); m2[0]-=1
        z=factorial(b-1)
        for v,k in m2.items(): z//=factorial(k)
        tot-=z
    return tot
def model(b):
    m=b-1; S=b*(b-1)//2
    total=(b-1)*b**(b-1)
    # def0
    c0=arr(b,{v:1 for v in range(b)})
    # def1: r twice, mm missing, r-mm == 0 mod m, r != mm
    c1=0
    for r in range(b):
        for mm in range(b):
            if r!=mm and (r-mm)%m==0:
                mult={v:1 for v in range(b) if v!=mm}; mult[r]=2; c1+=arr(b,mult)
    # def2
    c2=0
    for r in range(b):
        for m1,m2 in combinations([v for v in range(b) if v!=r],2):
            if (2*r-m1-m2)%m==0:
                mult={v:1 for v in range(b) if v not in (m1,m2)}; mult[r]=3; c2+=arr(b,mult)
    for r1,r2 in combinations(range(b),2):
        rest=[v for v in range(b) if v not in (r1,r2)]
        for m1,m2 in combinations(rest,2):
            if (r1+r2-m1-m2)%m==0:
                mult={v:1 for v in range(b) if v not in (m1,m2)}; mult[r1]=2; mult[r2]=2; c2+=arr(b,mult)
    return [c*m/total for c in (c0,c1,c2)]   # P(def=k | class), class prob ~ 1/m
tO=[0,0,0]; tE=[0,0,0]
print(" b   hits/E0       def1/E1       def2/E2")
for b in sorted(obs):
    lo=icbrt_ceil(b**(b-1)); hi=icbrt_ceil(b**b)-1
    m=b-1; T=(b*(b-1)//2)%m
    R=[r for r in range(m) if pow(r,3,m)==T]
    def cnt(x):
        q,rem=divmod(x+1,m); return q*len(R)+sum(1 for r in R if r<rem)
    Nv=cnt(hi)-cnt(lo-1)
    p=model(b); E=[Nv*x for x in p]; o=obs[b]
    for i in range(3): tO[i]+=o[i]; tE[i]+=E[i]
    print(f"{b:2d}  {o[0]:4d}/{E[0]:7.2f}  {o[1]:4d}/{E[1]:7.2f}  {o[2]:6d}/{E[2]:9.1f}  ratio2 {o[2]/E[2]:.3f}")
for i,name in enumerate(['hits','def1','def2']):
    print(f"pooled {name}: obs {tO[i]}  model {tE[i]:.1f}  ratio {tO[i]/tE[i]:.3f}")
