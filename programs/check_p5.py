"""Exact checks for d=4, one set of O5/D5.  e1..e4 transverse (e1 = x along F1), e5,e6 parallel.
usage: python3 check_p5.py A   or   B  (which program supplies the equations)"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import flint
from itertools import combinations, product
which=sys.argv[1]; prov=__import__('equations_'+which.lower()).residuals
fq=flint.fmpq; h_=fq(1,2); q_=fq(1,4); ok=bad=0
def ring(s): s=tuple(s.split()); c=flint.fmpq_mpoly_ctx.get(s,'lex'); return dict(zip(s,c.gens()))
def chk(n,l,r=0):
    global ok,bad
    if l-r==0: ok+=1
    else: bad+=1; print('FAIL',n)
class Span:                                  # rational linear span of polynomials
    def __init__(S,ps):
        S.piv=[]
        for p in ps: S.add(p)
    def red(S,p):
        for m,q in S.piv:
            c=p.to_dict().get(m,0)
            if c!=0: p=p-c*q
        return p
    def add(S,p):
        r=S.red(p)
        if r!=0:
            m,c=next(iter(r.to_dict().items())); r=r*(1/c); S.piv=[(a,q-q.to_dict().get(m,0)*r) for a,q in S.piv]; S.piv.append((m,r))
    def __contains__(S,p): return isinstance(p,int) and p==0 or S.red(p)==0
g1=range(1,5); vol={1:(2,3,4),2:(1,3,4),3:(1,2,4),4:(1,2,3)}; sg={1:1,2:-1,3:1,4:-1}
FN='L t '+' '.join('eta%d kap%d phi%d psi%d'%(i,i,i,i) for i in g1)+' '+' '.join('w%d_%d%d'%(a,i,j) for a in (5,6) for i,j in combinations(g1,2))
def flux(g,zero=()):
    z=g['L']*0; G=lambda n: z if n in zero else g[n]
    H={vol[i]:sg[i]*G('eta%d'%i) for i in g1}; H.update({(i,5,6):G('kap%d'%i) for i in g1})
    F={1:{(i,):G('phi%d'%i) for i in g1},3:{(i,j,a):G('w%d_%d%d'%(a,i,j)) for a in (5,6) for i,j in combinations(g1,2)},5:{vol[i]+(5,6):sg[i]*G('psi%d'%i) for i in g1}}
    return H,F
def src(g): return [(5,{(5,5):1,(6,6):1},'O5',g['t'])]
sq=lambda g,ns,zero=(): sum(g[n]**2 for n in ns if n not in zero)
names=lambda pre: [n for n in FN.split() if n.startswith(pre)]
nz=lambda o,*t: [v for k,v in o.items() if k[0] in t and not isinstance(v,int) and v!=0]
# ---- general algebra with F1 along e1: N_a = [c_a | n_a] (no e1 output), A^a = x^b^a + eps a^a
AN=' '.join('n%d_%d%d c%d_%d'%(a,i,j,a,i) for a in (5,6) for i in (2,3,4) for j in (2,3,4)); 
AN=' '.join(dict.fromkeys(AN.split())); AB=' '.join('a%d_%d b%d_%d'%(a,i,a,i) for a in (5,6) for i in (2,3,4))
g=ring(FN+' '+AN+' '+AB); z=g['L']*0; P=(2,3,4); cyc=((2,3,4),(3,4,2),(4,2,3))
n={(a,i,j):g['n%d_%d%d'%(a,i,j)] for a in (5,6) for i in P for j in P}
for a in (5,6): n[a,4,4]=-n[a,2,2]-n[a,3,3]
c={(a,i):g['c%d_%d'%(a,i)] for a in (5,6) for i in P}; av={(a,i):g['a%d_%d'%(a,i)] for a in (5,6) for i in P}; b={(a,i):g['b%d_%d'%(a,i)] for a in (5,6) for i in P}
def alg(n,c,av,b):
    f={}
    for a in (5,6):
        for i in P:
            f[(i,a,1)]=c[a,i]; f[(a,1,i)]=b[a,i]
            for j in P: f[(i,a,j)]=n[a,i,j]
        for i,j,k in cyc: f[(a,i,j)]=av[a,k]
    return f
zx=tuple('phi%d'%i for i in P); H,F=flux(g,zx); o=prov(6,4,alg(n,c,av,b),g['L'],H,F,src(g),h_)
cr=lambda u,v:{i:u[j]*v[k]-u[k]*v[j] for i,j,k in cyc}
V=lambda T,a:{i:T[a,i] for i in P}
E3={(i,j):(1 if i==j else 0) for i in P for j in P}
J=[]
for a in (5,6):
    for e in (5,6):
        J+=[sum(n[a,i,j]*av[e,j] for j in P) for i in P]                                  # n_a a^e = 0
        x1=cr(V(c,a),V(av,e)); J+=[sum(n[a,j,i]*b[e,j] for j in P)-x1[i] for i in P]       # n_a^T b^e = c_a x a^e
J+=[sum(n[5,i,j]*c[6,j]-n[6,i,j]*c[5,j] for j in P) for i in P]
J+=[sum(n[5,i,k]*n[6,k,j]-n[6,i,k]*n[5,k,j] for k in P) for i in P for j in P]
for k in P:                                                                              # sum_a c_a (a^a.Z) + n_a (Z x b^a) = 0
    Zv={i:E3[i,k] for i in P}
    w={a:cr(Zv,V(b,a)) for a in (5,6)}; J+=[sum(c[a,i]*av[a,k]+sum(n[a,i,j]*w[a][j] for j in P) for a in (5,6)) for i in P]
jac=nz(o,'J'); SJ=Span(jac); SM=Span([p for p in J if p!=0])
chk('Jacobi system: stated => program',0 if all(p in SM for p in jac) else 1); chk('Jacobi system: program => stated',0 if all(p in SJ for p in J if p!=0) else 1)
eta,kap,psi,w3=[sq(g,names(x)) for x in ('eta','kap','psi','w')]
chk('t',2*o['L1']+h_*o['L2'],8*g['L']+eta+kap+w3+2*psi-g['t']); chk('phi^2',o['L1']+h_*o['L2'],4*g['L']+eta+kap+psi-g['phi1']**2)
# Einstein, transverse unit vector e2 (orthogonal to F1) and parallel e5: right hand sides
RHS2=-(3*g['L']+h_*g['eta2']**2+h_*(kap-g['kap2']**2)+h_*(w3-sum(g[x]**2 for x in names('w') if '2' in x[3:]))+h_*(psi+g['psi2']**2))
from equations_a import Alg
Ric=Alg(6,alg(n,c,av,b)).ricci(h_)
chk('Einstein e2',o[('E',2,2)]+3*q_*o['L1']+q_*o['L2'],Ric[(2,2)]-RHS2)
chk('Einstein e5',o[('E',5,5)]-q_*o['L1'],Ric[(5,5)]-(g['L']+h_*kap+h_*psi+h_*sq(g,names('w5'))))
S=lambda a:sum(((n[a,i,j]+n[a,j,i])*h_)**2 for i in P for j in P)+h_*sum(c[a,i]**2 for i in P)
chk('Ric(e5)',Ric[(5,5)],h_*sum(av[5,i]**2+b[5,i]**2 for i in P)-S(5))
# Bianchi identity of F3 on P x P x e5 e6, and dH=0, for the general algebra
sig={(a,k):g['w%d_%d%d'%(a,min(i,j),max(i,j))]*(1 if i<j else -1) for a in (5,6) for i,j,k in cyc}
for i,j,k in cyc:
    v=o[('BI',)+tuple(sorted((i,j)))+(5,6)]*(1 if i<j else -1); w=sum(n[6,k,l]*sig[5,l]-n[5,k,l]*sig[6,l] for l in P)
    chk('F3 Bianchi on P: n_6 sigma^5 = n_5 sigma^6',0 if v==w or v==-w else 1)
et={i:g['eta%d'%i] for i in g1}; kp={i:g['kap%d'%i] for i in g1}
Afull=lambda a:{**{(1,i):b[a,i] for i in P},**{tuple(sorted((i,j))):av[a,k]*(1 if i<j else -1) for i,j,k in cyc}}
from equations_a import wedge, form
for a,e in ((5,6),(6,5)):
    Ne={i:c[a,i]*et[1]+sum(n[a,i,j]*et[j] for j in P) for i in P}
    kA=wedge({(i,):kp[i] for i in g1},Afull(e)); sN={vol[i]:sg[i]*Ne[i] for i in P}
    res=[all((o[('dH',)+m+(a,)]-s1*sN.get(m,0)-s2*kA.get(m,0))==0 for m in combinations(g1,3)) for s1 in (1,-1) for s2 in (1,-1)]
    chk('dH=0: *(N_a eta) +- kappa^A^e = 0',0 if any(res) else 1)
# ---- pair lemma: I=<e2,e5> abelian ideal; kap2=0 and w5_23=w5_24=0
n2=dict(n); c2=dict(c); a2=dict(av); b2=dict(b)
for i in P:
    for j in P:
        n2[5,i,j]=z                                    # [e5,P]=0
    n2[6,i,2]=z
n2[6,4,4]=-n2[6,3,3]
c2[5,3]=c2[5,4]=z; b2[6,2]=z
for a in (5,6): a2[a,3]=a2[a,4]=z                      # [P,e2]=0
zp=zx+('kap2','w5_23','w5_24'); H,F=flux(g,zp); A2=alg(n2,c2,a2,b2); o=prov(6,4,A2,g['L'],H,F,src(g),h_)
rho=g['w5_12']; U2=a2[5,2]**2+b2[5,3]**2+b2[5,4]**2+n2[6,2,3]**2+n2[6,2,4]**2+c2[6,2]**2+g['w6_13']**2+g['w6_14']**2+g['w6_34']**2
rest=g['eta2']**2+g['psi2']**2
lhs=2*(o[('E',2,2)]+3*q_*o['L1']+q_*o['L2']+o[('E',5,5)]-q_*o['L1'])
chk('pair lemma, Einstein e2+e5',lhs,4*g['L']+U2+rest-rho**2)
hB=o[('eH',2,5)]; phi=g['phi1']; 
W=('eta1','eta3','eta4','kap1','kap3','kap4','psi1','psi3','psi4')
R=None                                                 # H equation for B=e25: +-phi rho = sum of products U_i W_i
for s in (1,-1):
    r_=hB-s*phi*rho
    if all(any(int(e[list(g).index(w)])>0 for w in W) for e in r_.to_dict()): R=r_
chk('pair lemma, H equation has the form phi rho = U.W',0 if R is not None else 1)
U=[R.derivative(w) for w in W] if R is not None else []
# U.U written with the nine coefficients must equal U2 (Gram matrix of the coefficients is diagonal with the right entries)
chk('pair lemma, |U|^2',sum(u*u for u in U),U2)
# ---- two-dimensional base: e1,e2 base, W'=<e3,e4>, R^4=<e3,e4,e5,e6> abelian ideal
n3={k:z for k in n}; c3=dict(c); a3=dict(av)
for a in (5,6):
    n3[a,3,2]=n[a,3,2]; n3[a,4,2]=n[a,4,2]; c3[a,2]=z; a3[a,2]=z
H,F=flux(g,zx); o=prov(6,4,alg(n3,c3,a3,b),g['L'],H,F,src(g),h_)
tr=sum(o[('E',i,i)] for i in (3,4,5,6))
ex=g['kap3']**2+g['kap4']**2+g['w5_34']**2+g['w6_34']**2-8*g['L']-b[5,2]**2-b[6,2]**2-g['w5_12']**2-g['w6_12']**2-g['eta3']**2-g['eta4']**2-g['psi3']**2-g['psi4']**2
sol=[(p,q) for p in range(-12,13) for q in range(-12,13) if -2*tr+fq(p,2)*o['L1']+fq(q,2)*o['L2']-ex==0]
chk('trace over R^4',0 if sol else 1)
dH=nz(o,'dH'); SH=Span(dH); X=lambda u3,u4:g['kap3']*u4-g['kap4']*u3
for a in (5,6): chk('kappa_W x A^a(x,.)=0',0 if X(b[a,3],b[a,4]) in SH else 1); chk('kappa_W x A^a(e2,.)=0',0 if X(a3[a,4],-a3[a,3]) in SH else 1)
H,F=flux(g,zx+('kap3','kap4')); o=prov(6,4,alg(n3,c3,a3,b),g['L'],H,F,src(g),h_); SB=Span([v for k,v in o.items() if k[0]=='BI' and not isinstance(v,int) and v!=0 and k[1:]!=(1,2,3,4)])
s5,s6=g['w5_34'],g['w6_34']
for i in (3,4): chk('sigma^5 c_6 - sigma^6 c_5 = 0',0 if s5*c3[6,i]-s6*c3[5,i] in SB else 1); chk('same for n_a e2',0 if s5*n3[6,i,2]-s6*n3[5,i,2] in SB else 1)
# ---- central direction in g0: T-duality to one O4 set
g=ring(FN+' '+' '.join('N%d%d'%(i,j) for i in g1 for j in g1)+' '+' '.join('A%d_%d%d'%(a,i,j) for a in (5,6) for i,j in combinations(g1,2))); z=g['L']*0
Nm={(i,j):g['N%d%d'%(i,j)] for i in g1 for j in g1}; Nm[4,4]=-Nm[1,1]-Nm[2,2]-Nm[3,3]
f={(i,5,j):Nm[i,j] for i in g1 for j in g1}; f.update({(a,i,j):g['A%d_%d%d'%(a,i,j)] for a in (5,6) for i,j in combinations(g1,2)})
H,F=flux(g); o5=prov(6,4,f,g['L'],H,F,src(g),h_)
def resid(o,key):
    R=[]
    for k,v in o.items():
        if k==key: continue
        if isinstance(v,int) or v==0: continue
        R.append(v)
    return R
R5=resid(o5,('BI',1,2,3,4)); b5=o5[('BI',1,2,3,4)]; S5=Span(R5); good=[]
for s in product((1,-1),repeat=5):
    f4={(i,5,j):Nm[i,j] for i in g1 for j in g1}; f4.update({(5,i,j):g['A5_%d%d'%(i,j)] for i,j in combinations(g1,2)}); f4.update({(6,i,5):s[0]*g['kap%d'%i] for i in g1})
    H4={vol[i]:sg[i]*g['eta%d'%i] for i in g1}; H4.update({(i,j,6):s[1]*g['A6_%d%d'%(i,j)] for i,j in combinations(g1,2)})
    F2={(i,j):s[2]*g['w6_%d%d'%(i,j)] for i,j in combinations(g1,2)}; F2.update({(i,6):s[3]*g['phi%d'%i] for i in g1})
    F4={(i,j,5,6):s[4]*g['w5_%d%d'%(i,j)] for i,j in combinations(g1,2)}
    for s5_ in (1,-1):
        F4b=dict(F4); F4b.update({vol[i]+(5,):s5_*sg[i]*g['psi%d'%i] for i in g1})
        if any(True for _ in good): break
        # quick filter on the flux equations first
        o4=prov(6,4,f4,g['L'],H4,{0:{():z},2:F2,4:F4b,6:{}},[(4,{(5,5):1},'O4',g['t'])],h_)
        b4=o4[('BI',1,2,3,4,6)]
        if not (b4-b5==0 or b4+b5==0): continue
        if all(v in S5 for v in resid(o4,('BI',1,2,3,4,6))): good.append((s,s5_))
chk('T-duality: every O4 equation is a rational combination of the O5 equations',0 if good else 1); print('T-duality signs',good)
print('RESULT program',which,'ok',ok,'bad',bad)
