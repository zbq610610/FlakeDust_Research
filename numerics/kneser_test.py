import numpy as np
from scipy.ndimage import distance_transform_edt
rng=np.random.default_rng(0)
# 随机有限点集 + 一个 n-flake 近似，检验 Kneser 不等式 V(λb)-V(λa) <= λ^2 (V(b)-V(a))
def vol_fn(P, N=1400, pad=0.6):
    lo=P.min(0)-pad; hi=P.max(0)+pad; g=(hi-lo).max()/N
    M=np.ones((N+1,N+1),bool)
    idx=np.round((P-lo)/g).astype(int); M[idx[:,1],idx[:,0]]=False
    D=distance_transform_edt(M)*g
    return lambda e: (D<e).sum()*g*g
exec(open('geom2.py').read().split('if __name__')[0])
sets={'random':rng.random((40,2)),'flake6':None}
V=verts(6); P=V.copy()
for _ in range(4): P=np.concatenate([0.3*P+0.7*v for v in V])
sets['flake6']=P
worst=0
for name,S in sets.items():
    f=vol_fn(S)
    for _ in range(300):
        a=rng.uniform(0.01,0.2); b=a+rng.uniform(0.005,0.1); lam=1+rng.uniform(0,1.5)
        if lam*b>0.55: continue
        lhs=f(lam*b)-f(lam*a); rhs=lam**2*(f(b)-f(a))
        worst=max(worst,(lhs-rhs)/max(rhs,1e-9))
    print(name,"最大相对违反量 (应≤网格误差):",round(worst,4))
# 恒等式 h_n = sin((2⌊n/4⌋+1)π/n)
for n in range(3,17):
    V=verts(n); u=(V[0]-V[1])/np.linalg.norm(V[0]-V[1]); e=np.array([-u[1],u[0]])
    hn=max(V@e)
    print(n, abs(hn-np.sin((2*(n//4)+1)*np.pi/n))<1e-12, end='; ')
