"""A formal zero of the smeared equations in d = 5 with Lam = 1: one O6 set and two D6 sets whose currents are closed
only in sum.  e1=n, e2,e3=X_i, e4,e5=Y_a; [n,X_i]=B_ai Y_a, [n,Y_a]=C_ia X_i.
usage: python3 example_d5.py 18   (18 = ratio of the two frequencies of ad_n, which closes the lattice)"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import flint, numpy as np
import equations_a as provA, equations_b as provB
fq=flint.fmpq; h_=fq(1,2)
names='B11 B12 B21 B22 C11 C12 C21 C22 f11 f12 f21 f22 k h g F0 t j'.split()
ctx=flint.fmpq_mpoly_ctx.get(tuple(names),'lex'); G=dict(zip(names,ctx.gens())); one=G['k']*0+1; z=one*0
def inputs(v,one,half,tD):
    f={}; F2={}
    for a in (1,2):
        for i in (1,2):
            f[(3+a,1,1+i)]=v['B%d%d'%(a,i)]; f[(1+i,1,3+a)]=v['C%d%d'%(i,a)]; F2[(1+i,3+a)]=v['f%d%d'%(i,a)]
    H={(1,2,3):v['h'],(1,4,5):v['k']}; Fs={0:{():v['F0']},2:F2,4:{(2,3,4,5):v['g']}}
    P1={(4,4):1,(5,5):1}; Pa=lambda s:{(1,1):half,(2,2):1,(3,3):half,(1,3):-s*half}
    src=[(6,P1,'O6',v['t']),(6,Pa(1),'D6a',tD),(6,Pa(-1),'D6b',tD)]
    return (5,5,f,one,H,Fs,src,half)
def eqs_of(prov):
    o=prov.residuals(*inputs(G,one,h_,-12*one)); E=[]
    for k,v in o.items():
        if isinstance(v,int): assert v==0; continue
        if k[0]=='BI' and k[1:]==(1,2,3): v=v-G['t']      # sign choice of the O6 charge
        if k[0]=='BI' and k[1:]==(1,4,5): v=v-G['j']      # j=12 sqrt2: (d_a+-d_b)/... , t_a=t_b
        if v!=0: E.append(v)
    return E+[G['j']**2-288*one]
def span(E,Es=None):
    """row-reduce polynomials over Q; returns independent subset and test function"""
    piv=[]
    def red(p):
        for m,q in piv:
            c=p.to_dict().get(m,0)
            if c!=0: p=p-c*q
        return p
    ind=[]
    for p in E:
        r=red(p)
        if r!=0:
            m,c=next(iter(r.to_dict().items())); r=r*(1/c); piv[:]=[(a,q-q.to_dict().get(m,0)*r) for a,q in piv]; piv.append((m,r)); ind.append(p)
    return ind,lambda p: red(p)==0
EA=eqs_of(provA); EB=eqs_of(provB); ind,inA=span(EA); indB,inB=span(EB)
print('equations A',len(EA),'independent',len(ind),'| B',len(EB),'independent',len(indB),'| spans equal',all(map(inA,EB)) and all(map(inB,EA)))
CB=lambda v:[[sum(v['C%d%d'%(i,a)]*v['B%d%d'%(a,j)] for a in (1,2)) for j in (1,2)] for i in (1,2)]
def ratio(v,r): M=CB(v); return (M[0][0]+M[1][1])*(M[0][0]+M[1][1])*r*r-(r*r+1)**2*(M[0][0]*M[1][1]-M[0][1]*M[1][0])
def system(r): return ind+([ratio(G,fq(r))*fq(1,10**9)] if r else [])
def compile_(E):
    T=[[(tuple(int(x) for x in e),c) for e,c in p.to_dict().items()] for p in E]
    D=[[[(tuple(int(x) for x in e),c) for e,c in p.derivative(n).to_dict().items()] for n in range(len(names))] for p in E]
    return T,D
def ev(t,x,conv):
    s=conv(0)
    for e,c in t:
        m=conv(c)
        for i,k in enumerate(e):
            for _ in range(k): m=m*x[i]
        s=s+m
    return s
if __name__=='__main__':
    fl=lambda c: float(c) if isinstance(c,(int,float)) else float(int(c.p))/float(int(c.q))
    s2=2**.5
    x0=dict(B11=16.32,B12=-11.7965,B21=-7.6906,B22=13.428,C11=-13.838,C12=10.020,C21=13.6435,C22=-10.571,f11=-1.21654,f12=.28668,f21=-.43853*s2,f22=.77955*s2,k=.07556*s2,h=-.1626,g=.0,F0=2.45721,t=37.2,j=12*s2)
    r=int(sys.argv[1]) if len(sys.argv)>1 else 0
    T,D=compile_(system(r))
    def solve(x,T,D,it=400):
        F=lambda x:np.array([ev(t,x,fl) for t in T]); J=lambda x:np.array([[ev(t,x,fl) for t in row] for row in D])
        mu=1e-2;f=F(x)
        for _ in range(it):
            Jm=J(x); w=1/np.maximum(np.abs(Jm).max(1),1); A=Jm*w[:,None]
            s=np.linalg.solve(A.T@A+mu*np.eye(len(x)),-A.T@(w*f)); f2=F(x+s)
            if ((w*f2)**2).sum()<((w*f)**2).sum(): x=x+s;f=f2;mu*=.2
            else: mu*=4
            if np.abs(w*f).max()<1e-13 or mu>1e15: break
        return x,np.abs(w*f).max(),J(x)
    best=None; T0,D0=compile_(system(0))
    for sg in range(16):
        x=np.array([x0[n] for n in names]); 
        for b,ns in enumerate((('f11','f12','f21','f22'),('h','k'),('j',),('F0',))):
            if sg>>b&1:
                for n in ns: x[names.index(n)]*=-1
        y,e,_=solve(x,T0,D0)
        if e<1e-10: best=y;print('sign pattern',sg,'res %.1e'%e,'moved %.2f'%np.abs(y-x).max()); break
    if best is None: print('no float solution'); sys.exit()
    if r:                                    # continuation in the ratio
        w=np.sqrt(-np.linalg.eigvals(np.array(CB(dict(zip(names,best))))).astype(complex)).real; r1=float(w.max()/w.min())
        y=best
        for q in np.linspace(r1,r,9)[1:]:
            c=fq(int(round(q*2**20)),2**20) if q!=r else fq(r); T,D=compile_(ind+[ratio(G,c)*fq(1,10**9)])
            for _ in range(12):
                f=np.array([ev(t,y,fl) for t in T]); J=np.array([[ev(t,y,fl) for t in row] for row in D]); w=1/np.maximum(np.abs(J).max(1),1e-3)
                y=y+np.linalg.lstsq(J*w[:,None],-w*f,rcond=None)[0]
        best=y
    y=best                                   # Gauss-Newton with minimum-norm steps (underdetermined system)
    for _ in range(60):
        f=np.array([ev(t,y,fl) for t in T]); J=np.array([[ev(t,y,fl) for t in row] for row in D]); w=1/np.maximum(np.abs(J).max(1),1e-3); e=np.abs(w*f).max()
        if e<1e-13: break
        s=np.linalg.lstsq(J*w[:,None],-w*f,rcond=None)[0]; a=1.
        while a>1e-6:                        # damped: accept the step only if the scaled residual falls
            f2=np.array([ev(t,y+a*s,fl) for t in T])
            if np.linalg.norm(w*f2)<np.linalg.norm(w*f)*(1-a/4): break
            a/=2
        y=y+a*s
    v=dict(zip(names,y)); M=np.array(CB(v)); w=np.sqrt(-np.linalg.eigvals(M).astype(complex)); print('res %.1e'%e,'omega',np.round(w,6),'ratio',w.max()/w.min() if abs(w).min()>0 else 0)
    print({n:round(float(a),6) for n,a in v.items()})
    sv=np.linalg.svd(J/np.maximum(np.abs(J).max(1),1)[:,None],compute_uv=False); print('eqs',J.shape[0],'unknowns',J.shape[1],'smallest singular value %.2e'%sv[-1])
    # Krawczyk: freeze the unknowns that keep the square Jacobian best conditioned, exact dyadic centre, 200-bit balls
    flint.ctx.prec=200; m=J.shape[0]; free=list(range(len(names))); W=J/np.maximum(np.abs(J).max(1),1)[:,None]; keep=[]
    Q=W.copy()
    for _ in range(m):
        i=max((i for i in free if i not in keep),key=lambda i:np.linalg.norm(Q[:,i])); keep.append(i); q=Q[:,i]/np.linalg.norm(Q[:,i]); Q=Q-np.outer(q,q@Q)
    fro=[i for i in range(len(names)) if i not in keep]; arb=flint.arb; conv=lambda c: arb(c) if not isinstance(c,float) else arb(c)
    xc=[arb(float(a)) for a in y]; 
    for _ in range(6):   # polish in high precision
        Fm=flint.arb_mat(m,1,[ev(t,xc,conv) for t in T]); Jm=flint.arb_mat(m,m,[ev(D[a][i],xc,conv) for a in range(m) for i in keep]); d=Jm.solve(Fm)
        for q,i in enumerate(keep): xc[i]=(xc[i]-d[q,0]).mid()
    Y=flint.arb_mat(m,m,[Jm[a,b].mid() for a in range(m) for b in range(m)]).inv(); Y=flint.arb_mat(m,m,[Y[a,b].mid() for a in range(m) for b in range(m)])
    rad=arb(2)**(-40); X=list(xc)
    for i in keep: X[i]=xc[i]+arb(0,rad)
    Fm=flint.arb_mat(m,1,[ev(t,xc,conv) for t in T]); JX=flint.arb_mat(m,m,[ev(D[a][i],X,conv) for a in range(m) for i in keep])
    I=flint.arb_mat(m,m,[int(a==b) for a in range(m) for b in range(m)]); K=(I-Y*JX)*flint.arb_mat(m,1,[arb(0,rad)]*m)-Y*Fm
    ok=all(bool(abs(K[a,0])<rad) for a in range(m)); print('frozen unknowns',[(names[i],float(y[i])) for i in fro],'KRAWCZYK inside box of radius 2^-40:',ok)
    # signs in the box
    print('F0>0,t>0,det CB>0,tr CB<0:',bool(X[names.index('F0')]>0),bool(X[names.index('t')]>0),*[bool(q>0) for q in (lambda M:(M[0][0]*M[1][1]-M[0][1]*M[1][0],-(M[0][0]+M[1][1])))(CB(dict(zip(names,X))))])
    print('RESULT formal zero, frequency ratio %d, interval test passed:'%r,ok)
    if not ok: sys.exit('RESULT interval test FAILED')
    import example_properties; example_properties.report(v)
