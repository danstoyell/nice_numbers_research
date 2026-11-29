"""Share of cube residues mod b^k whose last k digits are distinct, divided by the
random-string share, for k = 2..5 (the bottom-edge factor of the C1 model).
python3 cube_bottom_digits.py   (several minutes for the larger bases)
"""
import numpy as np
def pdist(b,k):
    p=1.0
    for i in range(k): p*=(1-i/b)
    return p
print(" b  bottom2  bottom3  bottom4  bottom5")
for b in [14,15,16,17,18,19,20,22,23,24]:
    out=[]
    for k in (2,3,4,5):
        M=b**k
        if M>3e7: out.append(float('nan')); continue
        t=np.arange(M,dtype=np.int64)
        c=(t*t%M)*t%M if M<3e9 else None
        # careful with overflow: t*t up to 9e14, times t up to 2.7e22 -> do in object for safety when needed
        c=np.array([pow(int(x),3,M) for x in t]) if M>2e6 else np.array([pow(int(x),3,M) for x in t])
        digs=np.stack([(c//b**i)%b for i in range(k)],axis=1)
        ok=np.ones(M,dtype=bool)
        for i in range(k):
            for j in range(i+1,k):
                ok&=digs[:,i]!=digs[:,j]
        out.append(ok.mean()/pdist(b,k))
    print(f"{b:2d}  "+"  ".join(f"{x:7.3f}" for x in out))
