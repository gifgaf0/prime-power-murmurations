import numpy as np, math
from math import gcd
def Ncount(q):
    # N_q(D) for every D mod 4q, from the definition
    tab=np.zeros(4*q,dtype=np.int64)
    for x in range(2*q): tab[x*x%(4*q)]+=1
    return tab
def rows(l,j):
    q=l**j; ph=q-q//l
    t=np.arange(2*q)[:,None]; b=np.array([x for x in range(q) if x%l])[None,:]
    tabs=[None]+[Ncount(l**i) for i in range(1,j+1)]
    def N(i):
        if i==0: return np.ones((2*q,b.size),dtype=np.int64)
        m=4*l**i; return tabs[i][(t*t-4*pow_arr(b,m))%m]
    def pow_arr(b,m): return (b%m)**3%m
    Nj=N(j); a=sum((-1)**(j-i)*N(i) for i in range(j+1))
    WN=(Nj**2).sum(1); Wa=(a**2).sum(1)
    # proof's bound
    bound = 32*(j+1)*ph if l==2 else 4*(ph+3*j*q)
    # pointwise claim N^2 <= 4 l^m (odd l) or 16*2^m (l=2, t even)
    ok=True
    if l>2:
        D=(t*t-4*b**3)
        for tt in range(2*q):
            for k,bb in enumerate(b[0]):
                d=int(D[tt,k])%q; m=j if d==0 else min(j,(lambda d:next(v for v in range(j+1) if d%(l**(v+1))))(d))
                if Nj[tt,k]**2>4*l**m: ok=False
    return WN.max()/ph, Wa.max()/ph, bool(WN.max()<=bound), ok
for l,jm in [(2,8),(3,6),(5,4),(7,3),(11,3),(13,3),(19,2),(31,2),(37,2)]:
    out=[rows(l,j) for j in range(1,jm+1)]
    print(l," ".join(f"{x:.2f}|{y:.2f}{'' if b else ' BOUND-FAIL'}{'' if o else ' PTWISE-FAIL'}" for x,y,b,o in out),flush=True)
