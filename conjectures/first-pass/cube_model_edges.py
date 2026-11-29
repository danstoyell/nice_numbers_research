"""Edge-refined random-model expectation for strictly pandigital cubes (C1).

E3(b) = (#n with n^3 of length b in the digit-sum residue classes mod b-1)
        x (b-1) x b!/b^b
        x [exact share of cube residues mod b^3 with 3 distinct last digits / random-string share]
        x [sampled share of n whose cube has 3 distinct leading digits / random-string share].
`obs` holds the exhaustive counts from pandigital_cubes.c. Run from anywhere:
python3 cube_model_edges.py   (a few minutes; the top-digit factor is sampled with seed 7)
"""
import random
from math import factorial
random.seed(7)
obs={16:1,17:7,18:1,19:10,20:7,22:12,23:20,24:18}
def icbrt_ceil(x):
    n=int(round(x**(1/3)))
    while n>1 and (n-1)**3>=x: n-=1
    while n**3<x: n+=1
    return n
def pdist(b,k):  # random-string prob that k given positions are distinct
    p=1.0
    for i in range(k): p*=(1-i/b)
    return p
def top_digits(x,b,L,j):
    return [(x//b**(L-1-i))%b for i in range(j)]
rows=[]; tot={'o':0,'c':0,'r':0}
for b in range(6,25):
    lo=icbrt_ceil(b**(b-1)); hi=icbrt_ceil(b**b)-1
    m=b-1; T=(b*(b-1)//2)%m
    R=[r for r in range(m) if pow(r,3,m)==T]
    if not R: continue
    def cnt(x):
        q,rem=divmod(x+1,m); return q*len(R)+sum(1 for r in R if r<rem)
    Nv=cnt(hi)-cnt(lo-1)
    E=Nv*m*factorial(b)/b**b
    # bottom: exact over residues mod b^k (independent of the mod-(b-1) class by CRT)
    k=3 if b<=16 else 2
    if b<=24: k=3
    M=b**k; good=0
    for t in range(M):
        c=pow(t,3,M); d=[(c//b**i)%b for i in range(k)]
        good+= len(set(d))==k
    cb=(good/M)/pdist(b,k)
    # top: sample n uniformly in [lo,hi], fraction with top j digits of n^3 distinct
    j=3; S=200000; g=0
    for _ in range(S):
        n=random.randint(lo,hi); x=n**3
        g+= len(set(top_digits(x,b,b,j)))==j
    # random-string value for top j digits with nonzero leader: leader uniform 1..b-1, rest uniform
    pt_rand=pdist(b,j)  # leader nonzero doesn't change distinctness prob by symmetry
    ct=(g/S)/pt_rand
    Er=E*cb*ct
    o=obs.get(b,0)
    rows.append((b,Nv,E,cb,ct,Er,o))
    if b>=10: tot['o']+=o; tot['c']+=E; tot['r']+=Er
print(" b  E_crude  bottom3  top3   E_ref   obs")
for b,Nv,E,cb,ct,Er,o in rows:
    print(f"{b:2d} {E:8.3f} {cb:7.3f} {ct:6.3f} {Er:7.3f} {o:5d}")
print(f"pooled 10-24: obs {tot['o']}  crude {tot['c']:.1f}  refined {tot['r']:.1f}  ratio {tot['o']/tot['r']:.3f}")
