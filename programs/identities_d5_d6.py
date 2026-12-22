"""Exact polynomial identities over Q used in the theorems for d = 6 and d = 5.
usage: python3 identities_d5_d6.py A   or   B  (which program supplies the equations)"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import flint
which=sys.argv[1]; prov=__import__('equations_'+which.lower()).residuals
h_=flint.fmpq(1,2); q_=flint.fmpq(1,4)
nok=0; nbad=0
def ring(s):
    c=flint.fmpq_mpoly_ctx.get(tuple(s.split()),'lex'); return dict(zip(s.split(),c.gens()))
MOD=[None]   # the relation |d|^2-1 for the unit vector d, when a 7-brane or a second D6 set is present
def chk(name,l,r=0):
    global nok,nbad
    x=l-r; ok=(x==0)
    if not ok and MOD[0] is not None and not isinstance(x,int): ok=divmod(x,MOD[0])[1]==0
    nok+=ok; nbad+=(not ok)
    if not ok: print('FAIL',name)
def zero(name,o,keys):
    for k in keys: chk(name+str(k),o.get(k,0))
def J(o,t='J'): return [k for k in o if k[0]==t]
def P(*idx): return {(i,i):1 for i in idx}
eps={(1,2,3):1,(2,3,1):1,(3,1,2):1}
def dot(a,b): return sum((x*y for x,y in zip(a,b)),0)
R3=range(1,4)
def isin(x,S): return any(x==s or x==-s for s in S)
# ---------- d=6, one set of O6/D6 along e4 (p=6), transverse e1,e2,e3
def d6():
    V=ring('L t F0 h f1 f2 f3 a1 a2 a3 m11 m12 m13 m21 m22 m23 m31 m32'); g=V.__getitem__
    def res(a,M):
        f={(4,i,j):a[k-1] for (i,j,k) in eps}
        for i in R3:
            for j in R3: f[(i,j,4)]=M[i-1][j-1]
        return prov(4,6,f,g('L'),{(1,2,3):g('h')},{0:{():g('F0')},2:{(i,4):g('f%d'%i) for i in R3},4:{}},[(6,P(4),'O6',g('t'))],h_)
    a=[g('a1'),g('a2'),g('a3')]; M=[[g('m11'),g('m12'),g('m13')],[g('m21'),g('m22'),g('m23')],[g('m31'),g('m32'),-g('m11')-g('m22')]]
    o=res(a,M); Ma=[dot(M[i],a) for i in range(3)]
    for k in J(o): chk('d6 Jacobi in {0,(Ma)_i}',0 if (isinstance(o[k],int) or o[k]==0 or isin(o[k],Ma)) else 1)
    chk('d6 Jacobi gives Ma=0',0 if all(any(isin(o[k],[m]) for k in J(o)) for m in Ma) else 1)
    z=0*g('L')
    # branch a!=0: rotate a=(a1,0,0) => first column of M vanishes
    M1=[[z,g('m12'),g('m13')],[z,g('m22'),g('m23')],[z,g('m32'),-g('m22')]]
    o=res([g('a1'),z,z],M1); zero('d6 J',o,J(o)); zero('d6 tr',o,J(o,'tr'))
    chk('d6 a!=0: E11',o[('E',1,1)]+o['L1']+q_*o['L2'], h_*(g('m12')**2+g('m13')**2)+4*g('L')+h_*(g('f2')**2+g('f3')**2))
    # branch a=0: trace
    o=res([z,z,z],M)
    chk('d6 a=0: trace',sum(o[('E',i,i)] for i in R3)+3*(o['L1']+q_*o['L2']), 12*g('L')+dot([g('f1'),g('f2'),g('f3')],[g('f1'),g('f2'),g('f3')]))
# ---------- d=5, O6/D6 along e4 e5, optional D6 along two directions of span(e1,e2,e3) orthogonal to unit vector (d1,d2,d3)
FL='L t1 t2 d1 d2 d3 F0 h k1 k2 k3 f14 f24 f34 f15 f25 f35 g1 g2 g3 '
def flux5(g):
    H={(1,2,3):g('h')}; H.update({(i,4,5):g('k%d'%i) for i in R3})
    F2={(i,a):g('f%d%d'%(i,a)) for i in R3 for a in (4,5)}
    F4={(j,k,4,5):g('g%d'%i) for (j,k,i) in eps}
    return H,{0:{():g('F0')},2:F2,4:F4}
def srcC(g): 
    d=[g('d1'),g('d2'),g('d3')]
    Pi={(i,j):((1 if i==j else 0)-d[i-1]*d[j-1]) for i in R3 for j in range(i,4)}
    return [(6,P(4,5),'1',g('t1')),(6,Pi,'2',g('t2'))]
def struct5(N4,N5,a4,a5,q4,q5):   # [e4,e5]=q4 e4+q5 e5, [e_a,e_j]=(N_a)_ij e_i, [e_i,e_j]=eps_ijk a^a_k e_a ; N as list of rows
    f={(4,4,5):q4,(5,4,5):q5}
    for i in R3:
        for j in R3: f[(i,4,j)]=N4[i-1][j-1]; f[(i,5,j)]=N5[i-1][j-1]
    for (i,j,k) in eps: f[(4,i,j)]=a4[k-1]; f[(5,i,j)]=a5[k-1]
    return f
def d5C():
    V=ring(FL+' '.join('%s%d%d'%(n,i,j) for n in 'mn' for i in R3 for j in R3)+' a1 a2 a3 b1 b2 b3 q4 q5'); g=V.__getitem__
    N4=[[g('m%d%d'%(i,j)) for j in R3] for i in R3]; N5=[[g('n%d%d'%(i,j)) for j in R3] for i in R3]
    a4=[g('a%d'%i) for i in R3]; a5=[g('b%d'%i) for i in R3]; H,F=flux5(g); L=g('L')
    f=struct5(N4,N5,a4,a5,g('q4'),g('q5')); o=prov(5,5,f,L,H,F,srcC(g),h_)
    # positivity of parallel Ricci: E44
    S=sum(((N4[i][j]+N4[j][i])*h_)**2 for i in range(3) for j in range(3))
    k2=sum(g('k%d'%i)**2 for i in R3); g2=sum(g('g%d'%i)**2 for i in R3)
    chk('C E44',o[('E',4,4)]-q_*o['L1'], h_*dot(a4,a4)-S-g('q5')**2-(L-h_*g('t2')+h_*k2+h_*sum(g('f%d4'%i)**2 for i in R3)+h_*g2))
    # Jacobi, frame with q5=0 (e4 along [g0,g0]), traces tr N4=0, tr N5=q:
    q=g('q4'); z=0*L; N4=[r[:] for r in N4]; N5=[r[:] for r in N5]; N4[2][2]=-N4[0][0]-N4[1][1]; N5[2][2]=q-N5[0][0]-N5[1][1]
    o=prov(5,5,struct5(N4,N5,a4,a5,q,z),L,H,F,srcC(g),h_); zero('C tr',o,J(o,'tr'))
    mv=lambda M,v:[dot(M[i],v) for i in range(3)]
    T=[[x+q*y for x,y in zip(mv(N4,a4),a5)], mv(N4,a5), [x-2*q*y for x,y in zip(mv(N5,a4),a4)], [x-q*y for x,y in zip(mv(N5,a5),a5)]]
    lin=[x for v in T for x in v]; jac=[o[k] for k in J(o) if not isinstance(o[k],int) and o[k]!=0]
    chk('C Jacobi contains N4a4=-q a5,N4a5=0,N5a4=2q a4,N5a5=q a5',0 if all(isin(x,jac) for x in lin) else 1)
    com=[sum(N4[i][k]*N5[k][j]-N5[i][k]*N4[k][j] for k in range(3))-q*N4[i][j] for i in range(3) for j in range(3)]
    chk('C Jacobi contains [N4,N5]=q N4',0 if all(isin(x,jac) for x in com) else 1)
    rest=[x for x in jac if not isin(x,lin) and not isin(x,com)]
    s=[x+y for x,y in zip(mv(N4,a4),mv(N5,a5))]
    chk('C Jacobi: nothing else than N4a4+N5a5=0',0 if all(isin(x,s) for x in rest) else 1)
def d5Cq():   # branch q!=0: a4=al e2+ga e3, a5=be e3, q=al s
    V=ring(FL+'al be ga s w v3 u2 u3 v2'); g=V.__getitem__; H,F=flux5(g); L=g('L'); z=0*L
    al,be,ga,s,w,v3=[g(x) for x in 'al be ga s w v3'.split()]; q=al*s
    def st(u2,u3,v2): return struct5([[z,z,z],[u2,z,z],[u3,-s*be,z]],[[-2*q,z,z],[v2,2*q,z],[v3,s*ga,q]],[z,al,ga],[z,z,be],q,z)
    o=prov(5,5,st(g('u2'),g('u3'),g('v2')),L,H,F,srcC(g),h_)
    jac=[o[k] for k in J(o) if not isinstance(o[k],int) and o[k]!=0]
    chk('Cq Jacobi 5q u2',0 if isin(5*q*g('u2'),jac) else 1)
    o=prov(5,5,st(z,g('u3'),g('v2')),L,H,F,srcC(g),h_); jac=[o[k] for k in J(o) if not isinstance(o[k],int) and o[k]!=0]
    chk('Cq Jacobi 4q u3+s be v2 only',0 if jac and all(isin(x,[4*q*g('u3')+s*be*g('v2')]) for x in jac) else 1)
    MOD[0]=g('d1')**2+g('d2')**2-1; H.pop((3,4,5)); u3=-q_*be*w                                   # k3=0, forced by dH=0:
    o=prov(5,5,st(z,u3,al*w),L,{**H,(3,4,5):g('k3')},F,srcC(g),h_)
    chk('Cq dH: be k3=0',0 if any(isin(o[k],[be*g('k3')]) for k in J(o,'dH')) else 1)
    H[(3,4,5)]=z
    s2=srcC(g); s2[1]=(6,{(1,1):1-g('d1')**2,(1,2):-g('d1')*g('d2'),(2,2):1-g('d2')**2,(3,3):1},'2',g('t2'))   # d3=0
    o=prov(5,5,st(z,u3,al*w),L,H,F,s2,h_); zero('Cq J',o,J(o)); zero('Cq tr',o,J(o,'tr'))
    f34=g('f34')
    chk('Cq (1) E33+E44',2*(o[('E',3,3)]+o['L1']+q_*o['L2']+o[('E',4,4)]-q_*o['L1']),
        6*L+ga**2+v3**2+(s*ga)**2+g('g3')**2+g('f15')**2+g('f25')**2-f34**2)
    W=[-g('h'),g('k1'),g('k2'),g('g2'),-g('g1')]; U=[ga,v3,s*ga,g('f15'),g('f25')]
    chk('Cq (2) H eq along e34',o[('eH',3,4)],g('F0')*f34-dot(U,W))
    chk('Cq (3) L2',o['L2']+3*o['L1'],2*(6*L+g('h')**2+g('k1')**2+g('k2')**2+sum(g('g%d'%i)**2 for i in R3)-g('F0')**2))
def d5C0():   # branch q=0: a4,a5 in P=span(e2,e3), N_a=u_a e1^T
    V=ring(FL+'a2 a3 b2 b3 u2 u3 v2 v3'); g=V.__getitem__; H,F=flux5(g); L=g('L'); z=0*L
    N4=[[z,z,z],[g('u2'),z,z],[g('u3'),z,z]]; N5=[[z,z,z],[g('v2'),z,z],[g('v3'),z,z]]
    o=prov(5,5,struct5(N4,N5,[z,g('a2'),g('a3')],[z,g('b2'),g('b3')],z,z),L,H,F,srcC(g),h_); zero('C0 J',o,J(o)); zero('C0 tr',o,J(o,'tr'))
    k2,k3=g('k2'),g('k3'); MOD[0]=g('d1')**2+g('d2')**2+g('d3')**2-1
    dH=[o[k] for k in J(o,'dH')]
    chk('C0 dH: a4.k_P=a5.k_P=0',0 if isin(g('a2')*k2+g('a3')*k3,dH) and isin(g('b2')*k2+g('b3')*k3,dH) else 1)
    chk('C0 BI 245',o[('BI',2,4,5)],-g('F0')*k2); chk('C0 BI 345',o[('BI',3,4,5)],-g('F0')*k3)
    tot=sum(o[('E',i,i)] for i in (2,3))+2*(o['L1']+q_*o['L2'])+sum(o[('E',i,i)] for i in (4,5))-h_*o['L1']
    chk('C0 trace over e2..e5',tot, 6*L-h_*(k2**2+k3**2)+h_*(g('f14')**2+g('f15')**2)+h_*(g('g2')**2+g('g3')**2)+h_*g('t2')*(g('d2')**2+g('d3')**2))
# ---------- d=5, two sets of O6: along e1e2 and e3e4
def d5D():
    V=ring('L t1 t2 F0 h1 h2 p q r s g c13 c14 c23 c24 C31 C32 C41 C42 B13 B14 B23 B24 ka w1 w2 z1 z2'); g=V.__getitem__; L=g('L')
    H={(3,4,5):g('h1'),(1,2,5):g('h2')}; F={0:{():g('F0')},2:{(1,3):g('p'),(1,4):g('q'),(2,3):g('r'),(2,4):g('s')},4:{(1,2,3,4):g('g')}}
    src=[(6,P(1,2),'1',g('t1')),(6,P(3,4),'2',g('t2'))]
    def st(c,C,B):
        f={}
        for a in (1,2):
            for i in (3,4): f[(5,a,i)]=c[a,i]; f[(i,5,a)]=C[i,a]; f[(a,5,i)]=B[a,i]
        return f
    c={(a,i):g('c%d%d'%(a,i)) for a in (1,2) for i in (3,4)}; C={(i,a):g('C%d%d'%(i,a)) for a in (1,2) for i in (3,4)}; B={(a,i):g('B%d%d'%(a,i)) for a in (1,2) for i in (3,4)}
    o=prov(5,5,st(c,C,B),L,H,F,src,h_); zero('D tr',o,J(o,'tr'))
    jac=[o[k] for k in J(o) if not isinstance(o[k],int) and o[k]!=0]
    for j in (3,4):
        for i in (3,4): chk('D J1',0 if isin(c[1,i]*C[j,2]-c[2,i]*C[j,1],jac) else 1)
    for a in (1,2):
        for b in (1,2): chk('D J2',0 if isin(c[a,3]*B[b,4]-c[a,4]*B[b,3],jac) else 1)
    cc=sum(x**2 for x in c.values()); cC=sum(c[a,i]*C[i,a] for a in (1,2) for i in (3,4)); cB=sum(c[a,i]*B[a,i] for a in (1,2) for i in (3,4))
    chk('D trace',sum(o[('E',i,i)] for i in range(1,5))+h_*(o['L2']+3*o['L1']),-cc+cC-cB+6*L)
    z=0*L; Z={k:z for k in C}; ZB={k:z for k in B}
    o=prov(5,5,st(c,Z,ZB),L,H,F,src,h_)
    F2=sum(g(x)**2 for x in 'pqrs')
    chk('D rank2 E55',o[('E',5,5)]+o['L1']+q_*o['L2'],h_*cc+4*L+h_*F2+g('g')**2)
    ka,w1,w2,z1,z2=[g(x) for x in 'ka w1 w2 z1 z2'.split()]
    o=prov(5,5,st({(1,3):ka,(1,4):z,(2,3):z,(2,4):z},{(3,1):w1,(4,1):w2,(3,2):z,(4,2):z},{(1,3):z1,(2,3):z2,(1,4):z,(2,4):z}),L,H,F,src,h_)
    zero('D rank1 J',o,J(o)); zero('D rank1 dH',o,J(o,'dH'))
    chk('D F2 eq',0 if isin(o[('eC',5)],[ka*g('p')]) else 1); chk('D F4 eq',0 if isin(o[('eC',2,4,5)],[ka*g('g')]) else 1)
    chk('D E22+E44',2*(o[('E',2,2)]+o[('E',4,4)])+h_*(o['L2']+3*o['L1']),z2**2+w2**2+6*L-g('s')**2+g('p')**2)
    chk('D H eq 24',o[('eH',2,4)],g('F0')*g('s')-z2*g('h1')+w2*g('h2')-g('g')*g('p'))
    chk('D L2',o['L2']+3*o['L1'],2*(6*L+g('h1')**2+g('h2')**2+g('g')**2-g('F0')**2))
# ---------- d=5 IIB, O5/D5 along e5, optional 7-branes transverse to e5 and to the unit vector d in span(e1..e4)
def d5G():
    r=range(1,5); names='L t5 t7 h1 h2 h3 h4 p1 p2 p3 p4 w12 w13 w14 w23 w24 w34 A12 A13 A14 A23 A24 A34 d1 d2 d3 d4 '+' '.join('n%d%d'%(i,j) for i in r for j in r)
    V=ring(names); g=V.__getitem__; L=g('L'); z=0*L
    H={(2,3,4):g('h1'),(1,3,4):-g('h2'),(1,2,4):g('h3'),(1,2,3):-g('h4')}
    F={1:{(i,):g('p%d'%i) for i in r},3:{(i,j,5):g('w%d%d'%(i,j)) for i in r for j in range(i+1,5)}}
    d=[g('d%d'%i) for i in r]
    def src(d): return [(5,P(5),'5',g('t5')),(7,{(i,j):(1 if i==j else 0)-d[i-1]*d[j-1] for i in r for j in range(i,5)},'7',g('t7'))]
    def st(A,N):
        f={(5,i,j):A[i,j] for (i,j) in A}
        for i in r:
            for j in r: f[(i,5,j)]=N[i-1][j-1]
        return f
    A={(i,j):g('A%d%d'%(i,j)) for i in r for j in range(i+1,5)}; N=[[g('n%d%d'%(i,j)) for j in r] for i in r]
    N[3][3]=-N[0][0]-N[1][1]-N[2][2]
    As=lambda i,j: A[i,j] if i<j else (-A[j,i] if j<i else z)
    o=prov(5,5,st(A,N),L,H,F,src(d),h_); jac=[o[k] for k in J(o) if not isinstance(o[k],int) and o[k]!=0]
    exp1=[sum(As(x,y)*N[m-1][w-1] for (x,y,w) in ((i,j,k),(j,k,i),(k,i,j))) for m in r for i in r for j in range(i+1,5) for k in range(j+1,5)]
    chk('G Jacobi contains A(X,Y)NZ+cyc=0',0 if all(isin(x,jac) for x in exp1) else 1)
    dd=dot(d,d); MOD[0]=dd-1
    ph2=sum(g('p%d'%i)**2 for i in r); H2=sum(g('h%d'%i)**2 for i in r); om2=sum(g('w%d%d'%(i,j))**2 for i in r for j in range(i+1,5))
    chk('G t5',o['L1']*2+h_*o['L2'],8*L+H2+om2-g('t5')); chk('G t7',o['L1']+h_*o['L2'],4*L+H2-ph2+g('t7'))
    # A=0: trace over e1..e4 (|d|^2=1 used: subtract the term prop. to |d|^2-1)
    o=prov(5,5,st({k:z for k in A},N),L,H,F,src(d),h_)
    chk('G A=0 trace',sum(o[('E',i,i)] for i in r)+4*(3*q_*o['L1']+q_*o['L2'])-h_*(o['L1']+h_*o['L2'])-h_*g('t7')*(dd-1),10*L+om2)
    # rank A=2: A=A12 e12, N kills e3,e4; frame with p3=0, d3=0
    N2=[[g('n11'),g('n12'),z,z],[g('n21'),-g('n11'),z,z],[g('n31'),g('n32'),z,z],[g('n41'),g('n42'),z,z]]
    A2={k:z for k in A}; A2[1,2]=g('A12')
    o=prov(5,5,st(A2,N2),L,H,F,src(d),h_); zero('G rk2 J',o,J(o))
    dF1=[o.get(('BI',j,5),0) for j in r]
    NTp=[sum(N2[i][j]*g('p%d'%(i+1)) for i in range(4)) for j in range(4)]
    for j in range(4): chk('G dF1=N^T F1',0 if (dF1[j]==0 and NTp[j]==0) or isin(dF1[j],[NTp[j]]) else 1)
    F2_=dict(F); F2_[1]={(1,):g('p1'),(2,):g('p2'),(4,):g('p4')}
    o=prov(5,5,st(A2,N2),L,H,F2_,src([g('d1'),g('d2'),z,z]),h_)
    MOD[0]=g('d1')**2+g('d2')**2-1; w3=g('w13')**2+g('w23')**2+g('w34')**2
    chk('G rk2 E33',o[('E',3,3)]+3*q_*o['L1']+q_*o['L2'],h_*(g('n31')**2+g('n32')**2)+3*L+h_*(om2-w3)+h_*g('h3')**2)
    MOD[0]=None   # rank A=4: N=0, then dF1=0 and t7=0
    o=prov(5,5,st(A,[[z]*4 for _ in r]),L,H,F,src(d),h_); zero('G rk4 dF1',o,[k for k in o if k[0]=='BI' and len(k)==3])
    chk('G rk4 E55',o[('E',5,5)]-q_*o['L1'],h_*sum(x**2 for x in A.values())-L-h_*om2+h_*g('t7'))
    w=lambda i,j: g('w%d%d'%(i,j))
    pf=w(1,2)*A[3,4]-w(1,3)*A[2,4]+w(1,4)*A[2,3]+w(2,3)*A[1,4]-w(2,4)*A[1,3]+w(3,4)*A[1,2]
    b=o[('BI',1,2,3,4)]; hp=sum(g('h%d'%i)*g('p%d'%i) for i in r)
    chk('G rk4 dF3-HF1',0 if isin(b,[pf+hp,pf-hp]) else 1)
fns=dict(d6=d6,d5C=d5C,d5Cq=d5Cq,d5C0=d5C0,d5D=d5D,d5G=d5G)
for k in (sys.argv[2:] or fns): 
    b0=nbad; n0=nok; MOD[0]=None; fns[k](); print(k,'identities ok',nok-n0,'bad',nbad-b0)
print('RESULT program',which,'ok',nok,'bad',nbad)
