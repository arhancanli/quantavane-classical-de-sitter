"""Exact polynomial identities over Q used in the theorem for d = 4 with one set of O4/D4.
e1..e5 transverse, e6 parallel; [e_i,e_j]=A_ij e6, [e6,e_j]=N_ij e_i.  usage: python3 identities_d4.py A   or   B"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import flint
from itertools import combinations
which=sys.argv[1]; prov=__import__('equations_'+which.lower()).residuals
h_=flint.fmpq(1,2); q_=flint.fmpq(1,4); r=range(1,6); ok=bad=0
def ring(s): c=flint.fmpq_mpoly_ctx.get(tuple(s),'lex'); return dict(zip(s,c.gens()))
def chk(n,l,r=0):
    global ok,bad
    if l-r==0: ok+=1
    else: bad+=1; print('FAIL',n)
isin=lambda x,S:any(x==s or x==-s for s in S)
nz=lambda o,t:[v for k,v in o.items() if k[0]==t and not isinstance(v,int) and v!=0]
Hn=['H%d%d%d'%k for k in combinations(r,3)]; On=['O%d%d%d'%k for k in combinations(r,3)]; wn=['w%d%d'%k for k in combinations(r,2)]
def flux(g,zero=()):
    G=lambda n: g['L']*0 if n in zero else g[n]
    return ({k:G('H%d%d%d'%k) for k in combinations(r,3)},{0:{():g['L']*0},2:{k:G('w%d%d'%k) for k in combinations(r,2)},4:{k+(6,):G('O%d%d%d'%k) for k in combinations(r,3)},6:{}})
src=lambda g:[(4,{(6,6):1},'O4',g['t'])]
S=lambda g,ns,zero=(): sum(g[n]**2 for n in ns if n not in zero)
# general algebra
An=['A%d%d'%k for k in combinations(r,2)]; Nn=['n%d%d'%(i,j) for i in r for j in r]
g=ring(['L','t']+Hn+On+wn+An+Nn); z=g['L']*0
N={(i,j):g['n%d%d'%(i,j)] for i in r for j in r}; N[5,5]=-sum(N[i,i] for i in range(1,5)); A={k:g['A%d%d'%k] for k in combinations(r,2)}
def st(A,N): f={(6,)+k:v for k,v in A.items()}; f.update({(i,6,j):N[i,j] for i in r for j in r}); return f
H,F=flux(g); o=prov(6,4,st(A,N),g['L'],H,F,src(g),h_)
chk('F2^2=2L+H^2',o['L1']+o['L2'],2*(2*g['L']+S(g,Hn)-S(g,wn)))
chk('t=6L+H^2+F4^2',3*o['L1']+o['L2'],2*(6*g['L']+S(g,Hn)+S(g,On)-g['t']))
s2=sum(((N[i,j]+N[j,i])*h_)**2 for i in r for j in r)
chk('E66',o[('E',6,6)]-q_*o['L1'],h_*sum(v**2 for v in A.values())-s2-g['L']-h_*S(g,On))
As=lambda i,j:A[i,j] if i<j else (-A[j,i] if j<i else z)
jac=nz(o,'J')
chk('Jacobi A^N',0 if all(isin(As(i,j)*N[m,k]+As(j,k)*N[m,i]+As(k,i)*N[m,j],jac) for m in r for i,j,k in combinations(r,3)) else 1)
# rank 2: A=a e1e2, N kills K=span(e3,e4,e5)
A2={k:(g['A12'] if k==(1,2) else z) for k in A}; N2={k:(v if k[1]<3 else z) for k,v in N.items()}; N2[2,2]=-N2[1,1]
o=prov(6,4,st(A2,N2),g['L'],H,F,src(g),h_); chk('rk2 Jacobi',len(nz(o,'J')))
no5=lambda ns:[n for n in ns if '5' not in n]; w5=[n for n in wn if '5' in n]
for al in (0,):
    # E_ZZ + c1 L1 + c2 L2 with t -> 6L+H^2+F4^2 and F2^2 -> 2L+H^2 : c1=1/2, c2=1/4 determined below
    ex=N2[5,1]**2+N2[5,2]**2+4*g['L']+S(g,no5(Hn))+S(g,no5(On))-S(g,w5)
    sol=[(c1,c2) for c1 in range(-8,9) for c2 in range(-8,9) if 2*o[('E',5,5)]+flint.fmpq(c1,4)*o['L1']+flint.fmpq(c2,4)*o['L2']-ex==0]
    chk('rk2 E_ZZ combination exists',0 if sol else 1); print('E_ZZ multipliers (quarters)',sol)
dw=[o.get(k,z) for k in o if k[0]=='BI' and len(k)==4 and 6 in k[1:]]   # dF2 components e^{ij6}: rho(omega)
W=lambda i,j:g['w%d%d'%(i,j)] if i<j else (-g['w%d%d'%(j,i)] if j<i else z)
ex=[sum(N2[k,i]*W(k,j)+N2[k,j]*W(i,k) for k in r) for i,j in combinations(r,2)]
chk('dF2=N.omega',0 if all(x==0 or isin(x,dw) for x in ex) else 1)
# reduced algebra: x=e1, m=mu e2, ideal h=span(e2..e6): [e1,e_j]=a_j e6 (j=2..5), [e6,e1]=mu e2
g=ring(['L','t','mu','a2','a3','a4','a5']+Hn+On+wn); z=g['L']*0
def red(zero): H,F=flux(g,zero); f={(6,1,j):g['a%d'%j] for j in range(2,6)}; f[(2,6,1)]=g['mu']; return prov(6,4,f,g['L'],H,F,src(g),h_)
o=red(()); chk('red Jacobi',len(nz(o,'J'))); chk('red trace',len(nz(o,'tr')))
dH=nz(o,'dH'); mu=g['mu']
has=lambda n,S_: isin(mu*g[n],S_)
chk('dH=0 => H_2jk=0, j,k in Q',0 if all(has(n,dH) for n in ('H234','H235','H245')) else 1)
bi=[v for k,v in o.items() if k[0]=='BI' and len(k)==4 and not isinstance(v,int)]
chk('dF2=0 => w_2j=0',0 if all(has(n,bi) for n in ('w23','w24','w25')) else 1)
eC=nz(o,'eC')
chk('F4 eq => O_1jk=0',0 if all(has(n,eC) for n in ('O134','O135','O145')) else 1)
Z=['H234','H235','H245','w23','w24','w25','O134','O135','O145']
o=red(Z+['w34','O234'])                      # V=e5 orthogonal to u and to Omega_m
Q=('3','4','5')
tr=sum(o[('E',i,i)] for i in range(2,7))
ex=g['a5']**2+8*g['L']+S(g,['H134','H135','H145'])-g['H134']**2*1+g['H125']**2+g['w15']**2+g['O125']**2
# H-vector component along V=e5 is H134
sol=None
for c0 in range(-8,9):
    l=-2*o[("E",5,5)]+flint.fmpq(c0,2)*tr
    for c1 in range(-16,17):
        x=l+flint.fmpq(c1,4)*o['L1']-ex
        for c2 in range(-16,17):
            if x+flint.fmpq(c2,4)*o['L2']==0: sol=(c0,c1,c2)
chk('FINAL certificate d=4 p=4 rank 2',0 if sol else 1); print('-2E55+c0/2 tr_h(E)+c1/4 L1+c2/4 L2 = SOS + 8 Lam, (c0,c1,c2)=',sol)
# the matrix equation on Q=span(e3,e4,e5), all components, with the vectors named as in the paper
g=ring(['L','t','mu','a2','a3','a4','a5','h','wm','O0']+[v+k for v in ('et','xi','u','rh','ze','si') for k in '345']); z=g['L']*0
vec=lambda v:{k:g[v+str(k)] for k in (3,4,5)}; et,xi,u,rh,ze,si=map(vec,('et','xi','u','rh','ze','si')); cyc=((3,4,5),(4,5,3),(5,3,4))
Hq={(3,4,5):g['h']}; Hq.update({(1,2,k):et[k] for k in et}); Hq.update({(1,j,k):xi[i] for i,j,k in cyc})
wq={(j,k):u[i] for i,j,k in cyc}; wq[1,2]=g['wm']; wq.update({(1,k):rh[k] for k in rh})
Oq={(3,4,5,6):g['O0']}; Oq.update({(2,j,k,6):ze[i] for i,j,k in cyc}); Oq.update({(1,2,k,6):si[k] for k in si})
f={(6,1,j):g['a%d'%j] for j in range(2,6)}; f[(2,6,1)]=g['mu']
o=prov(6,4,f,g['L'],Hq,{0:{():z},2:wq,4:Oq,6:{}},src(g),h_); tr=sum(o[('E',i,i)] for i in range(2,7)); n2=lambda v:sum(x**2 for x in v.values())
chk('Bianchi, H and F4 constraints solved',sum(1 for k,v in o.items() if k[0] in('dH','J','tr') and not isinstance(v,int) and v!=0))
eqh=g['h']**2-10*g['L']-n2(si)-g['wm']**2-n2(rh); equ=n2(u)-12*g['L']-n2(si)-n2(et)-n2(xi)
comb=lambda target:any(target-flint.fmpq(a,2)*tr-flint.fmpq(b,2)*o['L1']-flint.fmpq(c,2)*o['L2']==0 for a in range(-8,9) for b in range(-8,9) for c in range(-8,9))
chk('h^2 formula',0 if comb(eqh) else 1); chk('|u|^2 formula',0 if comb(equ) else 1)
for i in (3,4,5):
    for j in range(i,6):
        l=-2*o[('E',i,j)]+((2*tr+2*o['L1']+o['L2']) if i==j else 0)
        rhs=g['a%d'%i]*g['a%d'%j]+et[i]*et[j]+rh[i]*rh[j]+si[i]*si[j]-xi[i]*xi[j]-ze[i]*ze[j]-u[i]*u[j]
        if i==j: rhs=rhs+8*g['L']+n2(xi)
        chk('matrix equation on Q',l,rhs)
# N=0: BI
g=ring(['L','t']+Hn+On+wn+An); A={k:g['A%d%d'%k] for k in combinations(r,2)}; H,F=flux(g)
o=prov(6,4,{(6,)+k:v for k,v in A.items()},g['L'],H,F,src(g),h_)
b=o[('BI',1,2,3,4,5)]
from equations_a import wedge
top=lambda a,b_: wedge(a,b_).get((1,2,3,4,5),0)
Om={k:g['O%d%d%d'%k] for k in combinations(r,3)}; om={k:g['w%d%d'%k] for k in combinations(r,2)}
chk('N=0 BI: +-t = Omega^A +- H^omega',0 if isin(b,[top(Om,A)+top(H,om),top(Om,A)-top(H,om)]) else 1)
print('RESULT program',which,'ok',ok,'bad',bad)
