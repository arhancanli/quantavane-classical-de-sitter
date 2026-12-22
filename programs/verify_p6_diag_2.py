"""Second verifier of the certificate for one set of O6/D6 in d=4 with Z2 x Z2 symmetry (python-flint; no code shared with the first one).
usage: python3 verify_p6_diag_2.py [basis file] [certificate file]        exit code 0 = valid, 1 = rejected
The 14 equations are read from p6_diag_equations.txt; check_p6_diag.py compares that file with the full equations of programs A and B.
(1) strict parsing; (2) positive definiteness by an LDL^T factorisation in rigorous ball arithmetic (arb, 600 bits);
(3) full polynomial P, averaged by really applying the 6 permutations of the axes (no orbit representatives); (4) explicit rational multipliers c with
P = sum c_{e,x} x*e are computed, and then the identity is re-expanded term by term from the equations and compared with P (this last step does not
trust the elimination); (5) evaluation of the unexpanded certificate and of sum c x e at random points modulo 2^61-1; (6) negative controls.
Every test is an explicit comparison (no assert statement), so the program works the same way under python3 -O."""
import sys,os,re,time,random,resource
from itertools import permutations,combinations_with_replacement as cwr
from flint import fmpq,fmpz,arb,ctx
T0=time.time(); NV=16; tick=lambda s:print('%5.1fs %3dMB '%(time.time()-T0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20)+s,flush=True)
S3=list(permutations(range(3)))
HERE=os.path.dirname(os.path.abspath(__file__)); AR=sys.argv[1:]
BASIS=AR[0] if AR else os.path.join(HERE,'p6_diag_basis.txt'); CERT=AR[1] if len(AR)>1 else os.path.join(HERE,'p6_diag_certificate.txt')
def need(ok,msg):
    if not ok: print('RESULT certificate REJECTED:',msg,flush=True); sys.exit(1)
def act(p,k):       # monomial image: index i -> p[i] on f,a,w,m ; F0,h,w0,L fixed
    r=list(k)
    for base in (1,5,9,12):
        for i in range(3): r[base+p[i]]=k[base+i]
    return tuple(r)
mono=re.compile(r'^(\d+(?:,\d+){15}):(-?\d+)$'); num=re.compile(r'^-?\d+(/[1-9]\d*)?$')
def parse():
    B=[]
    for ln in open(BASIS):
        t=ln.split()
        if t[0]=='BLOCK': need(t[1] in ('0','L'),'unknown block label'); B.append((t[1],int(t[-1]),[]))
        else:
            d={}
            for x in t:
                g=mono.match(x); need(g,'bad monomial'); k=tuple(map(int,g.group(1).split(','))); need(k not in d,'repeated monomial'); d[k]=int(g.group(2))
            B[-1][2].append(d)
    G=[]
    for ln in open(CERT):
        if ln[0]=='#': continue
        t=ln.split()
        if t[0]=='G': need(len(t)==3,'bad matrix header'); G.append((int(t[2]),[])); continue
        r=[]
        for x in t: need(num.match(x),'bad number'); q=x.split('/'); r.append(fmpq(int(q[0]),int(q[1]) if len(q)>1 else 1))
        G[-1][1].append(r)
    need(len(B)==len(G)==20,'number of blocks')
    for (t,n,b),(n2,g) in zip(B,G): need(n==n2==len(b)==len(g) and all(len(r)==i+1 for i,r in enumerate(g)),'sizes of the two files do not fit')
    return B,G
def posdef(g):      # LDL^T with balls; returns smallest pivot lower bound relative to the largest diagonal entry, or None
    n=len(g); A=[[arb(x) for x in r] for r in g]; lo=None
    for k in range(n):
        d=A[k][k]
        if not d>0: return None
        lo=d.lower() if lo is None else min(lo,d.lower())
        for i in range(k+1,n):
            c=A[i][k]/d
            for j in range(k+1,i+1): A[i][j]-=c*A[j][k]
    return float(lo)
ctx.prec=600
eqs=[{tuple(map(int,x.split(':')[0].split(','))):fmpq(*[int(y) for y in (x.split(':')[1].split('/')+['1'])[:2]]) for x in ln.split()} for ln in open(os.path.join(HERE,'p6_diag_equations.txt'))]
B,G=parse(); tick('parsed; blocks '+' '.join('%s%d'%(b[0]+':',b[1]) for b in B)); need(len(eqs)==14,'number of equations')
if __name__=='__main__':
    piv=[posdef(g) for _,g in G]; need(all(x is not None and x>0 for x in piv),'a matrix is not positive definite'); tick('all 20 matrices positive definite; smallest LDL pivot %.2e'%min(piv))
    # degrees of the basis polynomials: bidegree (w,m) must be (3,3) or (2,2)
    bd=lambda k:(sum(k[:8])+sum(k[8:12])+2*k[15],sum(k[:8])+sum(k[12:15])+2*k[15])
    print('       bidegrees of basis polynomials',{(t,bd(k)) for t,_,b in B for d in b for k in d})
    def square_part(G):
        R={}
        for (t,_,b),(_,g) in zip(B,G):
            sh=1 if t=='L' else 0
            for i in range(len(b)):
                for j in range(i+1):
                    c=g[i][j]*(1 if i==j else 2)
                    if c:
                        for k1,x in b[i].items():
                            for k2,y in b[j].items():
                                k=tuple(p+q for p,q in zip(k1,k2)); k=k[:15]+(k[15]+sh,); R[k]=R.get(k,0)+c*(x*y)
        return R
    zz={}                                                          # |z|^2, with z = F0,f,h,a,w_alpha m_i
    for i in range(8): k=[0]*16; k[i]=2; zz[tuple(k)]=1
    for a in range(8,12):
        for i in range(12,15): k=[0]*16; k[a]=2; k[i]=2; zz[tuple(k)]=1
    need(len(zz)==20,'length of z'); z4={}
    for x in zz:
        for y in zz: k=tuple(p+q for p,q in zip(x,y)); k=k[:15]+(k[15]+1,); z4[k]=z4.get(k,0)+1
    def average(R):
        A={}
        for k,v in R.items():
            for p in S3: q=act(p,k); A[q]=A.get(q,0)+v/6
        return {k:v for k,v in A.items() if v!=0}
    R=square_part(G); tick('squares expanded, %d monomials'%len(R))
    for k,v in z4.items(): R[k]=R.get(k,0)+fmpq(v)
    Pp=average(R); tick('averaged polynomial: %d monomials, bidegrees %s'%(len(Pp),{bd(k) for k in Pp}))
    # sign lattice: exponent differences inside every equation, mod 2
    basis={}
    def cl(v):
        v=list(v)
        for p,b in basis.items():
            if v[p]: v=[x^y for x,y in zip(v,b)]
        return tuple(v)
    for e in eqs:
        k0=next(iter(e))
        for k in e:
            d=cl([(x+y)&1 for x,y in zip(k,k0)])
            if any(d):
                p=d.index(1)
                for q in basis:
                    if basis[q][p]: basis[q]=[x^y for x,y in zip(basis[q],d)]
                basis[p]=list(d)
    cp={cl([x&1 for x in k]) for k in Pp}; print('       sign lattice rank',len(basis),'; classes met by P:',len(cp))
    # all monomials of bidegree (4,4)
    M4=[]
    for l in range(3):
        for n in range(5-2*l):
            r=4-2*l-n
            for A in cwr(range(8),n):
                for W in cwr(range(8,12),r):
                    for M in cwr(range(12,15),r):
                        k=[0]*16; k[15]=l
                        for i in A+W+M: k[i]+=1
                        M4.append(tuple(k))
    print('       monomials of bidegree (4,4):',len(M4)); gens=[]
    for ie,e in enumerate(eqs):
        k0=next(iter(e))
        for x in M4:
            if cl([(a+b)&1 for a,b in zip(k0,x)]) in cp: gens.append((ie,x))
    def row(g): ie,x=g; return {tuple(a+b for a,b in zip(k,x)):c for k,c in eqs[ie].items()}
    # monomial order for the elimination (mine): F0 last, then f, a, h
    key=lambda k:(k[0],k[1]+k[2]+k[3],k[5]+k[6]+k[7],k[4],k)
    allm=set(Pp); rows=[]
    for g in gens: r=row(g); rows.append(r); allm|=set(r)
    order={k:i for i,k in enumerate(sorted(allm,key=key))}
    rows=[{order[k]:c for k,c in r.items()} for r in rows]; idx=sorted(range(len(rows)),key=lambda i:(max(rows[i]),len(rows[i])))
    pr={}; hist=[]                                                  # pivot column -> number ; hist[n]=(generator, scale, [(pivot number, coefficient)], reduced row)
    def reduce(r,log):
        while r:
            k=max(r); n=pr.get(k)
            if n is None: return r
            c=r[k]; log.append((n,c))
            for j,x in hist[n][3].items():
                y=r.get(j,0)-c*x
                if y!=0: r[j]=y
                else: r.pop(j,None)
        return r
    for i in idx:
        log=[]; r=reduce(dict(rows[i]),log)
        if r: k=max(r); s=r[k]; pr[k]=len(hist); hist.append((i,s,log,{j:x/s for j,x in r.items()}))
    tick('ideal part: %d generators, %d monomials, rank %d'%(len(gens),len(order),len(hist)))
    log=[]; rest=reduce({order[k]:c for k,c in Pp.items()},log); tick('remainder of P: %d terms'%len(rest)); need(not rest,'the polynomial is not in the ideal')
    al=[fmpq(0)]*len(hist)
    for n,c in log: al[n]+=c
    mult={}
    for n in range(len(hist)-1,-1,-1):
        if al[n]==0: continue
        i,s,lg,_=hist[n]; c=al[n]/s; mult[gens[i]]=c
        for q,x in lg: al[q]-=c*x
    tick('explicit multipliers: %d non-zero, longest %d digits'%(len(mult),max(len(str(c)) for c in mult.values())))
    D=dict(Pp)
    for g,c in mult.items():
        for k,x in row(g).items(): D[k]=D.get(k,0)-c*x
    need(all(v==0 for v in D.values()),'the re-expanded identity fails'); tick('IDENTITY P = sum c*x*e re-expanded from the equations: exact, 0 terms left')
    # evaluation modulo a prime, without any expansion of the squares
    p=(1<<61)-1; rnd=random.Random(20261223); md=lambda q:int(q.p)%p*pow(int(q.q),-1,p)%p; Gm=[[[md(x) for x in r] for r in g] for _,g in G]; em=[{k:md(c) for k,c in e.items()} for e in eqs]; mm={g:md(c) for g,c in mult.items()}
    def ev(k,z):
        r=1
        for i,e in enumerate(k):
            if e: r=r*pow(z[i],e,p)%p
        return r
    def lhs(z,Gm):
        q=sum(z[i]**2 for i in range(8))+sum(z[a]**2 for a in range(8,12))*sum(z[i]**2 for i in range(12,15)); tot=z[15]*q*q%p
        for (t,_,b),g in zip(B,Gm):
            v=[sum(c*ev(k,z) for k,c in d.items())%p for d in b]
            tot+=(z[15] if t=='L' else 1)*(sum(g[i][j]*v[i]*v[j]*(1 if i==j else 2) for i in range(len(b)) for j in range(i+1))%p)
        return tot%p
    for _ in range(2):
        z=[rnd.randrange(p) for _ in range(16)]; l=sum(lhs(act(s,z),Gm) for s in S3)*pow(6,-1,p)%p; ee=[sum(c*ev(k,z) for k,c in e.items())%p for e in em]; r=sum(c*ev(x,z)*ee[ie] for (ie,x),c in mm.items())%p
        need(l==r,'the test at a random point fails')
    tick('random-point test modulo 2^61-1: equal at 2 points')
    # negative controls
    n=0; tests=[(0,0,0),(8,53,20),(13,16,3),(19,5,5),(18,0,0)]
    for b,i,j in tests:
        t,_,bb=B[b]; dl=fmpq(1,10**60)*(1 if i==j else 2); E={}
        for k1,x in bb[i].items():
            for k2,y in bb[j].items(): k=tuple(u+v for u,v in zip(k1,k2)); k=k[:15]+(k[15]+(t=='L'),); E[k]=E.get(k,0)+dl*(x*y)
        rr=reduce({order[k]:c for k,c in average(E).items()},[]); n+=bool(rr); print('       control: entry (%d;%d,%d) changed by 1e-60 ->'%(b+1,i+1,j+1),'REJECTED, %d terms left'%len(rr) if rr else 'accepted')
    g=[list(r) for r in G[13][1]]; g[2][2]=-g[2][2]; print('       control: sign of one diagonal entry -> positive definite:',posdef(g)); need(n==len(tests) and posdef(g) is None,'a negative control was accepted')
    rr=reduce({order[k]:c for k,c in average({k:fmpq(v) for k,v in z4.items()}).items() if k in order},[]); print('       control: L|z|^4 alone in the ideal?',not rr); need(rr,'the last negative control was accepted')
    tick('done'); print('RESULT certificate confirmed: every real zero with L >= 0 has L = 0')
