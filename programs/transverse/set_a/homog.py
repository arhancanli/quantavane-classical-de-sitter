"""Set A of the programs, common part. Exact calculus of invariant forms on G/K (fractions). Basis 0..n-1 of m orthonormal, n.. of k. Two separate routes for Ricci and for the flux equations."""
from fractions import Fraction as Q
from itertools import combinations
import random
def sgn(idx):
    idx=list(idx); s=1
    if len(set(idx))<len(idx): return 0,None
    for i in range(len(idx)):
        for j in range(len(idx)-1-i):
            if idx[j]>idx[j+1]: idx[j],idx[j+1]=idx[j+1],idx[j]; s=-s
    return s,tuple(idx)
def form(c):
    R={}
    for k,v in c.items():
        s,m=sgn(k)
        if s: R[m]=R.get(m,0)+s*v
    return R
def add(*T):
    R={}
    for c,A in T:
        for k,v in A.items(): R[k]=R.get(k,0)+c*v
    return {k:v for k,v in R.items() if v!=0}
def wedge(A,B):
    R={}
    for k,v in A.items():
        for l,w in B.items():
            s,m=sgn(k+l)
            if s: R[m]=R.get(m,0)+s*v*w
    return {k:v for k,v in R.items() if v!=0}
def ip(A,B): return sum((v*B[k] for k,v in A.items() if k in B),Q(0))
def con(a,A):
    R={}
    for k,v in A.items():
        if a in k: i=k.index(a); R[k[:i]+k[i+1:]]=(-1)**i*v
    return R
class Alg:
    def __init__(S,n,N,br):
        S.n,S.N=n,N; S.c={(a,b):{} for a in range(N) for b in range(N)}
        for (a,b),d in br.items():
            for e,v in d.items(): S.c[a,b][e]=S.c[a,b].get(e,0)+v; S.c[b,a][e]=S.c[b,a].get(e,0)-v
    def b(S,x,y):
        R={}
        for i,u in x.items():
            for j,w in y.items():
                for e,v in S.c[i,j].items(): R[e]=R.get(e,0)+u*w*v
        return {k:v for k,v in R.items() if v!=0}
    def jac(S):
        o={}
        for i,j,k in combinations(range(S.N),3):
            r={}
            for a,b,c in ((i,j,k),(j,k,i),(k,i,j)):
                for e,v in S.b(S.c[a,b],{c:1}).items(): r[e]=r.get(e,0)+v
            for e,v in r.items():
                if v!=0: o[i,j,k,e]=v
        return o
    def unim(S): return all(sum(S.c[a,b].get(b,0) for b in range(S.N))==0 for a in range(S.N))
    def m(S,x): return {k:v for k,v in x.items() if k<S.n}
    # route A
    def ricA(S):
        n=S.n; R={}
        ad=lambda a:[[S.c[a,j].get(i,0) for j in range(S.N)] for i in range(S.N)]
        AD=[ad(a) for a in range(n)]
        for x in range(n):
            for y in range(x,n):
                t=-Q(1,2)*sum(S.c[x,i].get(e,0)*S.c[y,i].get(e,0) for i in range(n) for e in range(n))
                t+=Q(1,4)*sum(S.c[i,j].get(x,0)*S.c[i,j].get(y,0) for i in range(n) for j in range(n))
                t-=Q(1,2)*sum(AD[x][i][j]*AD[y][j][i] for i in range(S.N) for j in range(S.N))
                R[x,y]=t
        return R
    def d(S,A):   # invariant formula on m
        R={}; q=len(next(iter(A))) if A else 0
        if not A: return {}
        get=lambda idx:(lambda s,m: s*A.get(m,0) if s else 0)(*sgn(idx))
        for I in combinations(range(S.n),q+1):
            v=0
            for i in range(q+1):
                for j in range(i+1,q+1):
                    rest=tuple(I[l] for l in range(q+1) if l not in (i,j))
                    for e,w in S.c[I[i],I[j]].items():
                        if e<S.n: v+=(-1)**(i+j)*w*get((e,)+rest)
            if v!=0: R[I]=v
        return R
    # route B
    def ricB(S):
        n=S.n; g=lambda a,b,c:S.c[a,b].get(c,0)
        L=[[[Q(1,2)*(g(x,y,z)+g(z,x,y)+g(z,y,x)) for z in range(n)] for y in range(n)] for x in range(n)]  # Lam(x)y component z
        def lam(x,v): return [sum(v[y]*L[x][y][z] for y in range(n) if v[y]!=0) for z in range(n)]
        R={}
        E=[[Q(int(i==j)) for i in range(n)] for j in range(n)]
        T=[[[Q(0)]*n for _ in range(n)] for _ in range(n)]
        for x in range(n):
            for y in range(x,n):
                t=Q(0)
                for a in range(n):   # Ric(x,y)=sum_a <R(a,x)y,a>
                    u=lam(a,L[x][y]); w=lam(x,L[a][y]); r=u[a]-w[a]
                    for e,v in S.c[a,x].items():
                        if e<n: r-=v*L[e][y][a]
                        else: r-=v*S.c[e,y].get(a,0)
                    t+=r
                R[x,y]=t
        return R
    def star(S,A):
        R={}
        for k,v in A.items():
            c=tuple(i for i in range(S.n) if i not in k); s,_=sgn(k+c); R[c]=s*v
        return R
def einstein(S,Ric,L,H,Fs,par,t):
    s2=sum(ip(F,F) for F in Fs.values()); o={}
    for (x,y),r in Ric.items():
        e=r-Q(1,2)*ip(con(x,H),con(y,H))-Q(1,2)*sum(ip(con(x,F),con(y,F)) for F in Fs.values())
        if x==y: e+=-Q(1,2)*t*(x in par)+Q(1,4)*(t+s2)
        o[x,y]=e
    return o
