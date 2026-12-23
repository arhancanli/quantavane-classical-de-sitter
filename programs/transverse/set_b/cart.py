# Set B of the programs, common part, written separately from set A: polynomials over Q, exterior algebra, Cartan structure equations on G'/K'
from fractions import Fraction as Q
from itertools import combinations
class P:
    __slots__=("d",)
    def __init__(s,d=None): s.d=d or {}
    def __add__(a,b):
        b=cv(b); r=dict(a.d)
        for k,v in b.d.items():
            w=r.get(k,0)+v
            if w: r[k]=w
            else: r.pop(k,None)
        return P(r)
    __radd__=__add__
    def __neg__(a): return P({k:-v for k,v in a.d.items()})
    def __sub__(a,b): return a+(-cv(b))
    def __rsub__(a,b): return cv(b)-a
    def __mul__(a,b):
        b=cv(b); r={}
        for k,v in a.d.items():
            for l,w in b.d.items():
                m=tuple(sorted(k+l)); r[m]=r.get(m,0)+v*w
        return P({k:v for k,v in r.items() if v})
    __rmul__=__mul__
    def __bool__(a): return bool(a.d)
    def __eq__(a,b): return not (a-cv(b)).d
    def __repr__(a):
        return " + ".join("%s*%s"%(v,"*".join(k)) if k else str(v) for k,v in sorted(a.d.items())) or "0"
def cv(x): return x if isinstance(x,P) else P({():Q(x)} if x else {})
def V(n): return [P({(x,):Q(1)}) for x in n.split()]
def srt(I):
    I=list(I); s=1
    for i in range(1,len(I)):
        j=i
        while j and I[j-1]>I[j]: I[j-1],I[j]=I[j],I[j-1]; s=-s; j-=1
        if j and I[j-1]==I[j]: return 0,()
    return s,tuple(I)
def F(*tt):
    r={}
    for c,I in tt:
        s,J=srt(I)
        if s: r[J]=r.get(J,cv(0))+s*cv(c)
    return {k:v for k,v in r.items() if v}
def ad(A,B,c=1):
    r=dict(A)
    for k,v in B.items(): r[k]=r.get(k,cv(0))+c*v
    return {k:v for k,v in r.items() if v}
def w(A,B):
    r={}
    for k,v in A.items():
        for l,u in B.items():
            s,J=srt(k+l)
            if s: r[J]=r.get(J,cv(0))+s*(v*u)
    return {k:v for k,v in r.items() if v}
def ip(A,B):
    r=cv(0)
    for k,v in A.items():
        if k in B: r=r+v*B[k]
    return r
def io(a,A): return {k[:k.index(a)]+k[k.index(a)+1:]:(-1)**k.index(a)*v for k,v in A.items() if a in k}
class G:
    def __init__(s,n,N,br):   # br[(i,j)]={k:coeff}
        s.n,s.N=n,N; s.C={}
        for (i,j),r in br.items():
            for k,c in r.items(): s.C[i,j,k]=cv(c); s.C[j,i,k]=-cv(c)
        s.dc=[F(*[(-s.c(i,j,k),(i,j)) for i in range(N) for j in range(i+1,N)]) for k in range(N)]
    def c(s,i,j,k): return s.C.get((i,j,k),cv(0))
    def d(s,A):
        r={}
        for I,v in A.items():
            for p,i in enumerate(I):
                r=ad(r,w(w({I[:p]:v},s.dc[i]),{I[p+1:]:cv(1)}),(-1)**p)
        return r
    def jac(s): return [ (k,v) for k in range(s.N) for v in s.d(s.dc[k]).values() if v]
    def unim(s): return all(not sum((s.c(i,j,j) for j in range(s.N)),cv(0)) for i in range(s.N))
    def ric(s):
        n,N=s.n,s.N; h=Q(1,2); om={}
        for a in range(n):
            for b in range(n):
                om[a,b]=F(*[(h*(s.c(e,b,a)+s.c(a,b,e)+s.c(a,e,b)),(e,)) for e in range(n)],*[(s.c(k,b,a),(k,)) for k in range(n,N)])
        for a in range(n):   # self checks: metric and torsion free
            t=s.dc[a]
            for b in range(n):
                t=ad(t,w(om[a,b],{(b,):cv(1)})); assert not ad(om[a,b],om[b,a])
            assert not t
        R={}; ver=0
        O={}
        for a in range(n):
            for b in range(a+1,n):
                x=s.d(om[a,b])
                for e in range(n): x=ad(x,w(om[a,e],om[e,b]))
                O[a,b]=x; ver+=sum(1 for k in x if max(k)>=n)
        def g(a,b,c,e):
            if a==b or c==e: return cv(0)
            z=1
            if a>b: a,b=b,a; z=-z
            if c>e: c,e=e,c; z=-z
            return z*O[a,b].get((c,e),cv(0))
        assert ver==0
        return {(b,e):sum((g(a,b,a,e) for a in range(n)),cv(0)) for b in range(n) for e in range(b,n)}
def span(eqs,T):     # is T a rational linear combination of eqs?
    ms=sorted({k for p in eqs+[T] for k in p.d}); rows=[[p.d.get(m,Q(0)) for m in ms] for p in eqs]; t=[T.d.get(m,Q(0)) for m in ms]
    piv=[]
    for r in rows:
        for (j,p) in piv:
            if r[j]: f=r[j]; r=[x-f*y for x,y in zip(r,p)]
        j=next((i for i,x in enumerate(r) if x),None)
        if j is not None: f=r[j]; r=[x/f for x in r]; piv.append((j,r))
    for (j,p) in piv:
        if t[j]: f=t[j]; t=[x-f*y for x,y in zip(t,p)]
    return not any(t)
def eins(g,ric,H,Fs,par,t,L):
    E={}
    for (a,b),r in ric.items():
        x=r-Q(1,2)*ip(io(a,H),io(b,H))
        for f in Fs: x=x-Q(1,2)*ip(io(a,f),io(b,f))
        if a==b: x=x-L+(Q(1,2)*t if a not in par else 0)
        E[a,b]=x
    return E
def same(X,Y):   # two lists of polynomials agree up to order and signs, zeros dropped
    n=lambda Z:sorted(min(repr(p),repr(-p)) for p in map(cv,Z) if p)
    return n(X)==n(Y)
