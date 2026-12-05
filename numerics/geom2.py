import numpy as np, itertools
def Rn(n): return 1/(2*(1+sum(np.cos(2*np.pi*k/n) for k in range(1,n//4+1))))
def verts(n): return np.array([[np.cos(2*np.pi*k/n+np.pi/2),np.sin(2*np.pi*k/n+np.pi/2)] for k in range(n)])
def seg_pt(p,a,b):
    ab=b-a; t=np.clip(np.dot(p-a,ab)/np.dot(ab,ab),0,1); return np.linalg.norm(p-(a+t*ab))
def separated(P,Q):
    # SAT: returns max separation gap along edge normals (>0 means disjoint)
    best=-np.inf
    for S in (P,Q):
        m=len(S)
        for i in range(m):
            e=S[(i+1)%m]-S[i]; nrm=np.array([e[1],-e[0]])/np.linalg.norm(e)
            a=P@nrm; b=Q@nrm
            best=max(best, b.min()-a.max(), a.min()-b.max())
    return best
def polydist(P,Q):
    if separated(P,Q)<=1e-13: return 0.0
    m=len(P)
    return min(min(seg_pt(p,Q[j],Q[(j+1)%m]) for p in P for j in range(m)),
               min(seg_pt(q,P[j],P[(j+1)%m]) for q in Q for j in range(m)))
def check(n,r):
    V=verts(n); C=[r*V+(1-r)*v for v in V]
    D={(i,j):polydist(C[i],C[j]) for i,j in itertools.combinations(range(n),2)}
    l=min(D.values())
    vv=min(np.linalg.norm(p-q) for p in C[0] for q in C[1])  # vertex-vertex adjacent
    mins=[k for k,v in D.items() if abs(v-l)<1e-11*max(1,l)]
    adjacent=all((j-i)%n in (1,n-1) for i,j in mins)
    nonadj=[v for (i,j),v in D.items() if (j-i)%n not in (1,n-1)]
    nm=min(nonadj) if nonadj else np.inf
    return l,vv,mins,adjacent,nm
if __name__=="__main__":
    import sys
    tot=0
    for n in range(3,17):
        R=Rn(n); fails=[]
        for r in np.linspace(0,R,201)[1:-1]:
            l,vv,mins,adj,nm=check(n,r)
            ok = l>0 and abs(vv-l)<1e-10 and adj and len(mins)==n if n>3 else (l>0 and abs(vv-l)<1e-10 and len(mins)==3)
            ok = ok and (nm>l*(1+1e-9))
            if not ok: fails.append((round(r,4),l,vv,len(mins),adj,nm))
        print(f"n={n:2d} R_n={R:.5f} 检查 199 个 r: 失败 {len(fails)}", fails[:2]); tot+=len(fails)
    print("total failures",tot)
