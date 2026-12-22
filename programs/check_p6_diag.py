"""Exact checks for d=4, one set of O6/D6, with Z2 x Z2 symmetry (all arithmetic over Q).
usage: python3 check_p6_diag.py A   or   B  (which program supplies the equations: equations_a.py or equations_b.py; no shared code)
Part 1, symbolic: for diagonal Q, P, F2, H and F4=F6=0 all equations (Einstein, trace, H, F2, F4, Bianchi, Jacobi) are computed as polynomials in
the 16 variables of verify_p6_diag_1.py, with t eliminated by the first trace equation. The space spanned by them is compared with the span of the 14
equations in verify_p6_diag_1.py and with the span of the 14 equations in p6_diag_equations.txt, which verify_p6_diag_2.py reads.
Part 2, random rational data: P, F2, H, F4 diagonal but Q an arbitrary symmetric matrix. The components of the Bianchi, H and F4 equations used in the
lemma that Q is then diagonal are compared with the formulas of the paper."""
import sys,os,random,importlib; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
from fractions import Fraction as F
import verify_p6_diag_1 as V
W=sys.argv[1]; prov=importlib.import_module('equations_'+W.lower()); half=F(1,2); random.seed(17); R3=range(3); cnt=[0,0]
eps=lambda i,j,k:(i-j)*(j-k)*(k-i)//2
def ok(b,name):
    cnt[0 if b else 1]+=1
    if not b: print('BAD',name)
class Pol:                                                             # polynomials with rational coefficients: exponent tuple -> coefficient
    __slots__=('d',)
    def __init__(s,d): s.d={k:v for k,v in d.items() if v}
    @staticmethod
    def c(x): return x if isinstance(x,Pol) else Pol({(0,)*16:F(x)})
    def __add__(s,o):
        r=dict(s.d)
        for k,v in Pol.c(o).d.items(): r[k]=r.get(k,0)+v
        return Pol(r)
    __radd__=__add__
    def __neg__(s): return Pol({k:-v for k,v in s.d.items()})
    def __sub__(s,o): return s+(-Pol.c(o))
    def __rsub__(s,o): return Pol.c(o)+(-s)
    def __mul__(s,o): return Pol(V.mul(s.d,Pol.c(o).d))
    __rmul__=__mul__
def rref(L):                                                           # reduced echelon form: a canonical basis of the span
    piv={}
    for d in L:
        d=dict(d)
        for k in sorted(set(d)&set(piv),reverse=True):
            c=d.get(k,0)
            for j,x in piv[k].items(): d[j]=d.get(j,0)-c*x
        d={k:x for k,x in d.items() if x}
        if not d: continue
        k=max(d); c=F(d[k]); d={j:x/c for j,x in d.items()}
        for q in piv:
            z=piv[q].get(k,0)
            if z:
                for j,x in d.items(): piv[q][j]=piv[q].get(j,0)-z*x
                piv[q]={j:x for j,x in piv[q].items() if x}
        piv[k]=d
    return piv
def algebra(w0,Q,m):                                                   # e_1..e_3 transverse, e_{k+3} = E^k/m_k ; Q[k][l] = entry of Q ; returns f^a_{bc}
    g={}
    def put(a,b,c,x):
        if b>c: b,c,x=c,b,-x
        g[(a,b,c)]=g.get((a,b,c),0)+x
    for i in R3:
        for j in R3:
            for k in R3:
                e=eps(i,j,k)
                if not e: continue
                if i<j:
                    put(k+4,i+1,j+1,e*w0*m[k])
                    for n in R3: put(n+4,i+4,j+4,-e*Q(k,n,(n,),(i,j)))
                for l in R3: put(j+1,i+4,l+1,e*Q(k,l,(),(i,)))
    return g
# ---- part 1
v={n:Pol({k:F(c) for k,c in V.V[n].items()}) for n in V.X}; F0,h,L=v['F0'],v['h'],v['L']; f,a,w,m=[[v[s+i] for i in '123'] for s in 'fawm']
def Qdiag(k,l,up,down):                                                # Q_kk m_up/m_down with Q_kk = w_k m_i m_j
    if k!=l: return 0
    r=[i for i in R3 if i!=k]+list(up)
    for i in down: r.remove(i)
    x=w[k]
    for i in r: x=x*m[i]
    return x
t=4*L+F0*F0+sum((x*x for x in f),0)
H={(1,2,3):-h}; F2={}
for i in R3: j,k=(i+1)%3,(i+2)%3; H[(i+1,j+4,k+4)]=a[i]; F2[(i+1,i+4)]=f[i]
par={(4,4):1,(5,5):1,(6,6):1}
out=prov.residuals(6,4,algebra(v['w0'],Qdiag,m),L,H,{0:{():F0},2:F2,4:{},6:{}},[(6,par,'',t)],half)
out[('BI',1,2,3)]=out[('BI',1,2,3)]-t                                  # the source: dF2 - F0 H = t vol
phys={k:Pol.c(p).d for k,p in out.items()}
ok(not phys['L1'],'t eliminated'); ok(all(not p for k,p in phys.items() if k[0] in ('J','tr','dH','eC')),'Jacobi, unimodularity, dH, F2 and F4 equations hold identically')
S=rref(phys.values()); S1=rref(V.equations())
S2=rref([{tuple(map(int,x.split(':')[0].split(','))):F(x.split(':')[1]) for x in ln.split()} for ln in open(os.path.join(HERE,'p6_diag_equations.txt'))])
ok(len(S)==14,'rank'); ok(S==S1,'span of all equations = span of the 14 equations of the first verifier'); ok(S==S2,'the same for the file read by the second verifier')
print('part 1:',len(phys),'components,',sum(bool(p) for p in phys.values()),'not identically zero, rank',len(S),'; spans equal:',S==S1,S==S2,flush=True)
# ---- part 2
rr=lambda:F(random.choice([-1,1])*random.randint(1,9),random.randint(1,4))
for _ in range(5):
    m=[abs(rr()) for _ in R3]; q=[[0]*3 for _ in R3]
    for i in R3:
        for j in range(i+1): q[i][j]=q[j][i]=rr()
    def Qgen(k,l,up,down):
        x=q[k][l]
        for i in up: x=x*m[i]
        for i in down: x=x/m[i]
        return x
    p=[x*x for x in m]; det=p[0]*p[1]*p[2]; ph=[rr() for _ in R3]; hh=[rr() for _ in R3]; h=rr(); F0=rr(); tr=sum(ph)
    H={(1,2,3):h}; F2={}; cyc=[(i,(i+1)%3,(i+2)%3) for i in R3]
    for i,j,k in cyc: H[(i+1,j+4,k+4)]=hh[i]/(m[j]*m[k]); F2[(i+1,i+4)]=ph[i]/m[i]
    for ch in ([F(0)]*3,[rr() for _ in R3]):
        F4={(j+1,k+1,j+4,k+4):ch[i]/(m[j]*m[k]) for i,j,k in cyc if ch[i]}
        F4={(min(A,B),max(A,B),min(C,D),max(C,D)):x for (A,B,C,D),x in F4.items()}                      # both pairs are swapped together: no sign
        o=prov.residuals(6,4,algebra(1,Qgen,m),F(1),H,{0:{():F0},2:F2,4:F4,6:{}},[(6,par,'',F(1))],half)
        ok(all(x==0 for k,x in o.items() if k[0] in ('J','tr')),'Jacobi and unimodularity')
        ok(o.get(('BI',1,2,3),0)==tr-F0*h,'t = tr phi - F0 h')
        y=[ch[i]*p[i]/det for i in R3]
        for i in R3:
            for n,b,c in cyc:
                s=1 if b<c else -1; x=s*o.get(('BI',i+1,min(b,c)+4,max(b,c)+4),0)*m[b]*m[c]                 # coefficient of e^i *eps^n in dF2 - F0 H
                ok(x==((tr-2*ph[i])*q[i][i]-F0*hh[i] if i==n else ph[3-i-n]*q[i][n]),'Bianchi identity of F2')
                x=s*o.get(('eC',min(b,c)+1,max(b,c)+1,i+4),0)/m[i]                                          # F4 equation for C = *e_n eps_i
                ok(x==(y[i]+y[n])*q[i][n]-sum(y)*q[i][n],'F4 equation')
            for k in R3:
                if k>i: ok(abs(o.get(('BI',i+1,k+1,4,5,6),0))*m[0]*m[1]*m[2]==abs(q[i][k]*(ch[k]-ch[i])),'Bianchi identity of F4')
                if not any(ch):                                                                            # H equation for beta = e^i eps_k, F4 = 0
                    x=o.get(('eH',i+1,k+4),0)/m[k]
                    ok(x==(F0*ph[i]/p[i]+h+sum((1-2*(n==i))*q[n][n]*hh[n]*p[n]/det for n in R3) if i==k else -2*q[i][k]*hh[i]*p[i]/det),'H equation')
print('part 2: formulas of the lemma compared at random data')
print('RESULT program',W,'ok',cnt[0],'bad',cnt[1]); sys.exit(1 if cnt[1] else 0)
