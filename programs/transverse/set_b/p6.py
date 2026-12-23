# Set B, p = 6, Section 13.6, case d = 2, with moving frames on ds^2+g(s), g(s) an invariant metric on the five-dimensional group;
# functions of s are Taylor polynomials to order 2, exact fractions. (75) the Ricci sum, (76) the Einstein sum, (78) the H equation for beta
import random,sys; from fractions import Fraction as Q; from itertools import combinations
rnd=random.Random(20261224); R=lambda:Q(rnd.randint(-6,6),rnd.choice((1,2,3,5)))
K=3
class S:   # truncated series
    __slots__=("a",)
    def __init__(s,a): s.a=tuple(a)
    def __add__(x,y): y=sv(y); return S(p+q for p,q in zip(x.a,y.a))
    __radd__=__add__
    def __neg__(x): return S(-p for p in x.a)
    def __sub__(x,y): return x+(-sv(y))
    def __rsub__(x,y): return sv(y)-x
    def __mul__(x,y): y=sv(y); return S(sum((x.a[i]*y.a[n-i] for i in range(n+1)),Q(0)) for n in range(K))
    __rmul__=__mul__
    def inv(x):
        b=[1/x.a[0]]
        for n in range(1,K): b.append(-sum(x.a[i]*b[n-i] for i in range(1,n+1))/x.a[0])
        return S(b)
    def D(x): return S([x.a[1],2*x.a[2],Q(0)])      # top order lost: tracked by hand, only order 0 of the end result is used
    def __bool__(x): return any(x.a)
def sv(x): return x if isinstance(x,S) else S([Q(x),Q(0),Q(0)])
def rs(pos=False):
    a=[R(),R(),R()]
    if pos: a[0]=abs(a[0])+1
    return S(a)
def srt(I):
    s=1; I=list(I)
    for i in range(1,len(I)):
        j=i
        while j and I[j-1]>I[j]: I[j-1],I[j]=I[j],I[j-1]; s=-s; j-=1
        if j and I[j-1]==I[j]: return 0,()
    return s,tuple(I)
def ad(A,B,c=1):
    r=dict(A)
    for k,v in B.items(): r[k]=r.get(k,sv(0))+c*v
    return r
def w(A,B):
    r={}
    for k,v in A.items():
        for l,u in B.items():
            s,J=srt(k+l)
            if s: r[J]=r.get(J,sv(0))+s*(v*u)
    return r
def ip(A,B): return sum((v*B[k] for k,v in A.items() if k in B),sv(0))
# frame 0=ds, 1=V, 2=u1, 3=u2 (g_1), 4=E, 5=y (a). algebra basis: 1=V0, 2=e3, 3=V1, 4=E0, 5=E1
def model(bad=0):
    c0,c1=R(),R(); br={(2,1):{4:Q(1)},(2,3):{5:Q(1)},(2,5):{1:c0,3:c1}}
    if bad: br[2,1]={4:Q(1),1:Q(1)}
    # coframe e^i = sum_j M[i][j] sigma^j ; upper triangular in the blocks (1,2,3),(4,5) so that e^i(V0)=0 for i>1, e^5(E0)=0
    M={(1,1):rs(1),(1,2):rs(),(1,3):rs(),(2,2):rs(1),(2,3):rs(),(3,3):rs(1),(4,4):rs(1),(4,5):rs(),(5,5):rs(1)}
    # inverse: sigma^i = sum W[i][j] e^j
    W={}
    for blk in ((1,2,3),(4,5)):
        for i in reversed(blk):
            W[i,i]=M[i,i].inv()
            for j in blk:
                if j>i: W[i,j]=-1*(W[i,i]*sum((M[i,k]*W[k,j] for k in blk if i<k<=j),sv(0)))
    sg={i:{(j,):W[i,j] for j in range(1,6) if (i,j) in W} for i in range(1,6)}
    ds={i:{} for i in range(1,6)}
    for (a,b),r in br.items():
        for k,c in r.items(): ds[k]=ad(ds[k],w(sg[a],sg[b]),-c)
    de={0:{}}
    for i in range(1,6):
        x={}
        for j in range(1,6):
            if (i,j) in M: x=ad(ad(x,w({(0,):M[i,j].D()},sg[j])),ds[j],M[i,j])
        de[i]=x
    return M,de
def d(A,de):
    r={}
    for I,v in A.items():
        r=ad(r,w({(0,):v.D()},{I:sv(1)}))
        for p,i in enumerate(I): r=ad(r,w(w({I[:p]:v},de[i]),{I[p+1:]:sv(1)}),(-1)**p)
    return r
def ricci(de):
    n=6; C=lambda b,c,a: (lambda s,J: -s*de[a].get(J,sv(0)) if s else sv(0))(*srt((b,c)))
    h=Q(1,2); om={(a,b):{(e,):h*(C(e,b,a)+C(a,b,e)+C(a,e,b)) for e in range(n)} for a in range(n) for b in range(n)}
    for a in range(n):
        t=de[a]
        for b in range(n): t=ad(t,w(om[a,b],{(b,):sv(1)}))
        assert not any(v.a[0] or v.a[1] for v in t.values())
    O={}
    for a in range(n):
        for b in range(n):
            x=d(om[a,b],de)
            for e in range(n): x=ad(x,w(om[a,e],om[e,b]))
            O[a,b]=x
    return lambda b,e: sum(((lambda s,J: s*O[a,b].get(J,sv(0)).a[0] if s else Q(0))(*srt((a,e))) for a in range(n)),Q(0))
def one(bad=0):
    M,de=model(bad); rc=ricci(de); lhs=rc(1,1)+rc(4,4)
    lw=M[1,1]*M[4,4]; v=M[1,1]*M[2,2]*M[3,3]*M[4,4]*M[5,5]
    l1=lw.D()*lw.inv(); th=v.D()*v.inv()
    FV=d({(1,):M[1,1].inv()},de); FE=d({(4,):M[4,4].inv()},de)
    n2=lambda F:sum((x.a[0]**2 for k,x in F.items() if not {1,4}&set(k)),Q(0))
    rhs=-(l1.D()+th*l1).a[0]+(M[1,1].a[0]**2*n2(FV)+M[4,4].a[0]**2*n2(FE))/2
    return M,de,FV,FE,lhs,rhs
r=[one() for _ in range(5)]; b=[one(1) for _ in range(2)]
ok=[all(x[4]==x[5] for x in r),all(x[4]!=0 for x in r)]; ct=[x[4]==x[5] for x in b]
print("(75) Ricci sum, 5 metrics, equal and not zero:",ok,"control, another algebra:",ct)
# (iii) H equation. F2: one leg in {1,2,3}, one in {0,4,5}; F4 two+two; F6 one
o1=[];ok2=[];ok3=[]
for x in r[:4]:
    M,de,FV,FE=x[:4]; F0=Q(rnd.randint(1,7)); per,par=(1,2,3),(0,4,5)
    f=lambda I,v:(lambda s,J:{J:s*v})(*srt(I))
    F2={}; 
    for a in per:
        for b_ in par: F2=ad(F2,f((a,b_),rs()))
    F4={}
    for a in combinations(per,2):
        for b_ in combinations(par,2): F4=ad(F4,f(a+b_,rs()))
    F6=f((1,2,3,0,4,5),rs())
    dF=d(F2,de); H={k:v*(1/F0) for k,v in dF.items() if k!=(1,2,3)}; H[1,2,3]=rs()
    B={(1,4):F2[1,4]}; BI=lambda A:w(B,A)
    X=(ip(d(B,de),H)+F0*ip(B,F2)+ip(BI(F2),F4)+ip(BI(F4),F6)).a[0]
    J={1,4}; none=lambda A:{k:v for k,v in A.items() if not J&set(k)}
    rho=F2[1,4].a[0]; eta2=sum((v.a[0]**2 for k,v in H.items() if J<=set(k)),Q(0))
    ok2.append(all(v.a[0]==0 for k,v in H.items() if J<=set(k) and 0 not in k))
    UW=ip(ad(w({k:M[1,1]*v for k,v in none(FV).items()},{(4,):sv(1)}),w({(1,):sv(1)},{k:M[4,4]*v for k,v in none(FE).items()}),-1),H)+ip(w({(1,4):sv(1)},none(F2)),F4)+ip(w({(1,4):sv(1)},none(F4)),F6)
    o1.append(X==F0*(rho**2+eta2)+rho*UW.a[0])
    # parity: dF2 has only the allowed H components
    ok3.append(all(v.a[0]==0 for k,v in dF.items() if len(set(k)&{1,2,3})==2))
ok+=[all(o1),all(ok2),all(ok3)]; print("(78) H equation, 4 metrics:",all(o1),"eta only along c:",all(ok2),"parity:",all(ok3))
# (ii) Einstein sum, random components, all legs allowed by parity, and the trace relation
def E2():
    per,par=(1,2,3),(0,4,5); mk=lambda sp:{tuple(sorted(a+b)):R() for (i,j) in sp for a in combinations(per,i) for b in combinations(par,j)}
    H,F2,F4,F6=mk([(1,2),(3,0)]),mk([(1,1)]),mk([(2,2)]),mk([(3,3)]); n=lambda A,c=lambda k:1:sum((v*v for k,v in A.items() if c(k)),Q(0)); L=R()
    t=10*L+n(H)+n(F2)+2*n(F4)+3*n(F6); leg=lambda m:(lambda k:len({1,4}&set(k))==m)
    l=2*L-t/2+sum((n(A,lambda k:1 in k)+n(A,lambda k:4 in k) for A in (H,F2,F4,F6)),Q(0))/2
    return l==-3*L+(n(F2,leg(2))+n(H,leg(2)))/2-(n(H,leg(0))+n(F2,leg(0))+n(F4,leg(1))+n(F6))/2-n(F4,leg(0))
ok.append(all(E2() for _ in range(20))); print("(76) Einstein sum, 20 random points:",ok[-1]); good=all(ok) and not any(ct)
print("RESULT ALL CHECKS PASSED" if good else "RESULT CHECKS FAILED")
sys.exit(0 if good else 1)
