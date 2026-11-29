"""(b-1)-adic and (b+1)-adic correction factors for pandigital cubes.
factor_q = q^K * sum_rho P_n(rho) * P_perm(rho) / base, where P_n is the law of n^3 mod q^K over
valid n (uniform residues in the valid classes mod b-1) and P_perm the law of a uniformly random
pandigital string (leading digit nonzero) mod q^K, estimated by Monte Carlo (4 million draws).
base = b-1 for q = b-1 (permutations always sit in the digit-sum class, which the model's (b-1)
multiplier already counts) and 1 for the odd part of b+1. factor = 1 exactly when permutations are
equidistributed mod q^K within that class, which is what the model assumes.
Run: python3 cube_model_adic.py   (several minutes)"""
import numpy as np, sys
rng=np.random.default_rng(11)
obsE={16:(1,1.592),17:(7,9.256),18:(1,3.199),19:(10,13.661),20:(7,6.621),22:(12,14.181),23:(20,21.102),24:(18,30.788),
      10:(0,1.181),11:(0,0.458),12:(0,0.591),14:(0,0.965),15:(0,1.248)}
def perm_hist(b,M,samples=4_000_000,chunk=500_000):
    pw=np.array([pow(b,i,M) for i in range(b)],dtype=np.int64)
    h=np.zeros(M,dtype=np.int64); done=0
    while done<samples:
        k=min(chunk,samples-done)
        P=np.argsort(rng.random((k,b)),axis=1).astype(np.int64)   # random permutations: P[j,i]=digit at position i
        P=P[P[:,b-1]!=0]                                           # leading digit (top position) nonzero
        v=(P*pw).sum(axis=1)%M
        h+=np.bincount(v,minlength=M); done+=k
    return h/h.sum()
def factor(b,q,K,valid):
    M=q**K
    x=np.arange(M,dtype=np.int64)
    mask=valid(x)
    cubes=(x[mask]**3)%M if M<2**20 else np.array([pow(int(t),3,M) for t in x[mask]])
    Pn=np.bincount(cubes,minlength=M)/mask.sum()
    Pp=perm_hist(b,M)
    return M*(Pn*Pp).sum()
tot_o=tot_e=tot_e2=0
print(" b  f(b-1)^3  f(b+1)^2odd  E_ref  E_ref2  obs")
for b in sorted(obsE):
    m=b-1; T=(b*(b-1)//2)%m
    R=np.array([r for r in range(m) if pow(r,3,m)==T])
    f1=factor(b,m,3 if m**3<60000 else 2,lambda x:np.isin(x%m,R))/m
    qo=b+1
    while qo%2==0: qo//=2
    f2=factor(b,qo,2,lambda x:np.ones_like(x,dtype=bool)) if qo>1 else 1.0
    o,E=obsE[b]; E2=E*f1*f2
    tot_o+=o; tot_e+=E; tot_e2+=E2
    print(f"{b:2d}  {f1:7.3f}  {f2:9.3f}  {E:6.2f} {E2:6.2f} {o:4d}")
print(f"pooled 10-24: obs {tot_o}  E_ref {tot_e:.1f}  E_ref2 {tot_e2:.1f}  ratio {tot_o/tot_e2:.3f}")
