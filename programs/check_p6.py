"""Exact checks for d=4, one set of O6/D6, on random rational data (all arithmetic over Q).
usage: python3 check_p6.py A   or   B  (which program supplies the equations: equations_a.py or equations_b.py; no shared code)"""
import sys,os,random; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from itertools import combinations, permutations
import importlib; W=sys.argv[1]; prov=importlib.import_module('equations_'+W.lower()); half=F(1,2); random.seed(7)
R3=range(3); rr=lambda n=6,d=3: F(random.randint(-n,n),random.randint(1,d))
eps=lambda i,j,k:(i-j)*(j-k)*(k-i)//2
mat=lambda f:[[f(i,j) for j in R3] for i in R3]
mm=lambda A,B:mat(lambda i,j:sum(A[i][k]*B[k][j] for k in R3)); T=lambda A:mat(lambda i,j:A[j][i]); tr=lambda A:sum(A[i][i] for i in R3)
ad=lambda A,B,c=1:mat(lambda i,j:A[i][j]+c*B[i][j]); sc=lambda s,A:mat(lambda i,j:s*A[i][j]); I=mat(lambda i,j:F(int(i==j)))
def det(A): return sum(eps(i,j,k)*A[0][i]*A[1][j]*A[2][k] for i in R3 for j in R3 for k in R3)
def cof(A): return mat(lambda i,j:sum(eps(i,a,b)*eps(j,c,d)*A[a][c]*A[b][d] for a in R3 for b in R3 for c in R3 for d in R3)*half)
inv=lambda A:sc(1/det(A),T(cof(A)))
sym=lambda: (lambda Z:ad(Z,T(Z)))(mat(lambda i,j:rr()))
def srt(k):
    s=1;k=list(k)
    if len(set(k))<len(k): return 0,None
    for i in range(len(k)):
        for j in range(len(k)-1-i):
            if k[j]>k[j+1]: k[j],k[j+1]=k[j+1],k[j];s=-s
    return s,tuple(k)
def wed(A,B):
    o={}
    for k,v in A.items():
        for l,w in B.items():
            s,m=srt(k+l)
            if s: o[m]=o.get(m,0)+s*v*w
    return o
def lin(*L):
    o={}
    for c,A in L:
        for k,v in A.items(): o[k]=o.get(k,0)+c*v
    return o
n2=lambda A:sum(v*v for v in A.values())
class Geo:
    def __init__(g,Q,M):
        g.Q,g.M=Q,M; Mi=g.Mi=inv(M)          # E^k=sum_a M[a][k] E_a ; E_a = sum_k Mi[k][a] E^k
        f={}
        def put(a,b,c,v):
            if v: f[(a,b,c)]=v
        for a in R3:
            for i,j in ((0,1),(0,2),(1,2)): put(a+4,i+1,j+1,sum(eps(i,j,k)*M[a][k] for k in R3))
            for l in R3:
                for m in R3: put(m+1,a+4,l+1,sum(Mi[k][a]*eps(k,m,p)*Q[p][l] for k in R3 for p in R3))
        for a,b in ((0,1),(0,2),(1,2)):
            for c in R3: put(c+4,a+4,b+4,-sum(Mi[k][a]*Mi[l][b]*eps(k,l,p)*Q[p][n]*M[c][n] for k in R3 for l in R3 for p in R3 for n in R3))
        g.f=f; g.th=[{(a+4,):Mi[k][a] for a in R3} for k in R3]
        g.sth=[lin(*[(F(eps(r,a,b))*half,wed(g.th[a],g.th[b])) for a in R3 for b in R3 if eps(r,a,b)]) for r in R3]
        g.e=[{(i+1,):F(1)} for i in R3]; g.se=[lin(*[(F(eps(r,a,b))*half,wed(g.e[a],g.e[b])) for a in R3 for b in R3 if eps(r,a,b)]) for r in R3]
        g.v0=wed(g.th[0],g.sth[0])
    two=lambda g,b:lin(*[(b[i][k],wed(g.e[i],g.th[k])) for i in R3 for k in R3])
    three=lambda g,c:lin(*[(c[i][k],wed(g.se[i],g.th[k])) for i in R3 for k in R3])
def setup(Q,chi0=None,M=None):
    g=Geo(Q,M or mat(lambda i,j:rr()+5*(i==j))); ph=mat(lambda i,j:rr()); F0=rr()+7; h=rr(); f6=rr()+9
    chi=ad(sc(-1/F0,cof(ph)),chi0 if chi0 else mat(lambda i,j:rr()))
    K=ad(ad(sc(tr(ph),Q),mm(ph,Q),-1),mm(Q,T(ph)),-1); HH=sc(1/F0,K)
    HF=lin((h,{(1,2,3):F(1)}),*[(HH[j][n],wed(g.e[j],g.sth[n])) for j in R3 for n in R3])
    F2=g.two(ph); F4=lin(*[(chi[n][r],wed(g.se[n],g.sth[r])) for n in R3 for r in R3]); F6=wed({(1,2,3):f6},g.v0)
    L=(F0**2-n2(HF)-n2(F4)-2*n2(F6))/6; t=10*L+n2(HF)+n2(F2)+2*n2(F4)+3*n2(F6)
    o=prov.residuals(6,4,g.f,L,HF,{0:{():F0},2:F2,4:F4,6:F6},[(6,{(4,4):1,(5,5):1,(6,6):1},'',t)],half)
    E=lambda a,b:o[('E',min(a,b),max(a,b))]
    return dict(g=g,ph=ph,F0=F0,h=h,f6=f6,chi=chi,HF=HF,F2=F2,F4=F4,F6=F6,L=L,t=t,o=o,E=E,tB=tr(ph)-F0*h)
con=lambda o,ty,form:sum(v*o.get((ty,)+k,0) for k,v in form.items())
cnt={}
def ok(name,x):
    c=cnt.setdefault(name,[0,0]); c[0 if x==0 else 1]+=1
sg=None
for trial in range(4 if W=='A' else 2):
    for rk in (0,1,2,3):
        v=[rr()+7,rr(),rr()]; nn=sum(x*x for x in v); uu=mat(lambda i,j:v[i]*v[j]/nn)
        if rk==0: Pi=I; Q=sc(0,I)
        elif rk==1: Pi=ad(I,uu,-1); Q=sc(rr()+7,uu)
        elif rk==2: Pi=uu; A=ad(I,uu,-1); Q=mm(mm(A,sym()),A)
        else: Pi=sc(0,I); Q=sym()
        Qp=ad(inv(ad(Q,Pi)),Pi,-1)
        chi0=ad(mm(Qp,mm(mm(ad(I,Pi,-1),sym()),ad(I,Pi,-1))),mm(Pi,mat(lambda i,j:rr())))
        D=setup(Q,chi0); g=D['g'];o=D['o'];E=D['E']; L=D['L']
        for k,x in o.items():
            if k[0] in ('J','tr','dH'): ok('Jacobi, unimodular, dH=0',x)
            elif k in ('L1','L2'): ok('trace equations (L1),(L2)',x)
            elif k[0]=='BI' : ok('Bianchi F2: only vol_perp, coefficient tr(phi)-F0 h; F4: zero', x-(D['tB'] if k[1:]==(1,2,3) else 0))
        # (A) trace over g_1
        trP=sum(x*x for r in g.M for x in r); lhs=trP+2*tr(Q)-(12*L+n2(D['HF'])-D['h']**2+n2(D['F2'])+2*n2(D['F4'])+3*n2(D['F6']))
        S=sum(E(i,i) for i in (1,2,3)); s=1 if lhs==-S else -1; sg=sg or s; ok('sum over g_1: trP+2trQ-(12L+...) = -(+-)sum E_ii',lhs+sg*S)
        t_=D['tB']; om=mm(T(g.M),g.M); h=D['h'];F0=D['F0']   # with t replaced by its Bianchi value the identity holds up to the residual t-tB
        ok('identity for -2 tr Q (trace identity)', -2*tr(Q)-(2*L+n2(lin((1,D['F2']),(-1,g.two(om))))+(F0+h)**2+n2(D['F4'])+n2(D['F6']))-sg*S-2*(t_-D['t']))
        if rk<3:
            Lm=sc(1/tr(Pi),Pi); de=ad(I,Lm,-1)
            d0=mat(lambda b,a:sum(g.Mi[k][a]*de[k][l]*g.M[b][l] for k in R3 for l in R3))
            TE=sum(Lm[i][j]*E(i+1,j+1)+d0[i][j]*E(i+4,j+4) for i in R3 for j in R3)*sg
            beta=sc(1/D['F0'],ad(mm(Lm,D['ph']),mm(D['ph'],Lm),-1)); Z=mm(mm(Lm,chi0),Qp); c=sc(-half,ad(Z,T(Z)))
            ok('derivation identity, rank Q=%d: tr(delta E)=2L-(eH(beta)+eC(c))/2'%rk, TE-2*L+half*(con(o,'eH',g.two(beta))+con(o,'eC',g.three(c))))
        else:
            c=inv(Q); ok('rank 3: eC(vol0)-eC(c=1/Q) = F6*t/F0', con(o,'eC',g.v0)-con(o,'eC',g.three(c))-n2(g.v0)*D['f6']*D['tB']/D['F0'])
print('checks (ok, bad):'); [print('  ',k,v) for k,v in cnt.items()]
print('RESULT program',W,'ok',sum(v[0] for v in cnt.values()),'bad',sum(v[1] for v in cnt.values()))
