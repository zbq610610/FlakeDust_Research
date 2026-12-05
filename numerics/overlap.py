import numpy as np
from scipy.spatial import cKDTree
exec(open('geom2.py').read().split('if __name__')[0])
def flake_points(n,r,depth):
    V=verts(n); P=V.copy()
    for _ in range(depth): P=np.concatenate([r*P+(1-r)*v for v in V])
    return P
def local_overlap(n,r,h,depth=7,N=1500):
    """λ(X_1∩X_2) for ε=l/2+h, computed on a fine grid in a box around the gap midpoint"""
    V=verts(n); l=check(n,r)[0]
    P=flake_points(n,r,depth-1)
    A=r*P+(1-r)*V[0]; B=r*P+(1-r)*V[1]
    # nearest vertex pair
    CA=r*V+(1-r)*V[0]; CB=r*V+(1-r)*V[1]
    i,j=min(((i,j) for i in range(n) for j in range(n)),key=lambda t:np.linalg.norm(CA[t[0]]-CB[t[1]]))
    m=(CA[i]+CB[j])/2; e=(CB[j]-CA[i])/l; f=np.array([-e[1],e[0]])
    eps=l/2+h; W=1.2*h; H=1.5*np.sqrt(2*l*h)*3
    if n%4==0: H=0.6*r*2*np.sin(np.pi/n)*1.2  # edge–edge: the overlap spreads along the edge
    u=np.linspace(-W,W,N); v=np.linspace(-H,H,N)
    U,Vv=np.meshgrid(u,v); X=m+U[...,None]*e+Vv[...,None]*f
    X=X.reshape(-1,2)
    dA=cKDTree(A).query(X)[0]; dB=cKDTree(B).query(X)[0]
    cell=(2*W/(N-1))*(2*H/(N-1))
    return l, np.sum((dA<eps)&(dB<eps))*cell
for n,r in [(6,0.3),(3,0.45),(4,0.3),(8,0.25)]:
    print(f"n={n} r={r}")
    hs=None; res=[]
    for k in range(6):
        l=check(n,r)[0]; h=l*0.02/2**k
        l,O=local_overlap(n,r,h)
        res.append((h,O)); print(f"   h={h:.3e}  O={O:.3e}  O/h={O/h:.3e}  O/h^1.5={O/h**1.5:.3f}  lens下界2√l h^1.5={2*np.sqrt(l)*h**1.5:.3e}")
