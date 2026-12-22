#!/usr/bin/env python3
"""First verifier of the certificate for one set of O6/D6 in d=4 with Z2 x Z2 symmetry (standard library only).
usage: python3 verify_p6_diag_1.py [basis file] [certificate file]        exit code 0 = valid, 1 = rejected
Claim: every real point of the 14 equations below with L >= 0 has L = 0.
Variables: F0; f_i (F2 = sum f_i e^i E^i, orthonormal frame); h, the a_0 of the paper (minus the component of H on e^1 e^2 e^3); a_i (the components of
H with two legs along the O6); w_i = Q_ii/(m_j m_k); w0 (= 1 in the paper); m_i^2 = |E^i|^2; L.
The certificate: L*(sum z^2)^2 + sum_b s_b <G_b, p_b p_b^T>, averaged over the permutations of the three axes, lies in the ideal of the equations;
z runs over F0,f_i,h,a_i,w_a m_i; s_b = 1 or L; all G_b are positive definite. At a real zero with L >= 0 every term is >= 0 and the sum is 0, so
L*(sum z^2)^2 = 0. Every test is an explicit comparison (no assert statement), so the program works the same way under python3 -O."""
import sys,os,time
from fractions import Fraction as Q
from itertools import permutations
T0=time.time(); X='F0 f1 f2 f3 h a1 a2 a3 w0 w1 w2 w3 m1 m2 m3 L'.split(); P=list(permutations(range(3)))
def need(ok,msg):
    if not ok: print('RESULT certificate REJECTED:',msg,flush=True); sys.exit(1)
def mul(A,B):
    R={}
    for a,x in A.items():
        for b,y in B.items(): k=tuple(i+j for i,j in zip(a,b)); R[k]=R.get(k,0)+x*y
    return {k:v for k,v in R.items() if v}
def add(*T):
    R={}
    for c,A in T:
        for k,v in A.items(): R[k]=R.get(k,0)+c*v
    return {k:v for k,v in R.items() if v}
V={n:{tuple(int(i==j) for j in range(16)):1} for i,n in enumerate(X)}
def m(*n):
    R={tuple([0]*16):1}
    for s in n: R=mul(R,V[s])
    return R
sq=lambda s:m(s,s)
def equations():
    E=[]; S=lambda f:add(*[(1,f(i)) for i in '123'])
    E.append(add((1,sq('F0')),(-6,V['L']),(-1,sq('h')),(-1,S(lambda i:sq('a'+i)))))                                                   # F0^2 = 6L+|H|^2
    E.append(add((1,m('F0','h')),(1,S(lambda i:m('w0','f'+i,'m'+i))),(-10,V['L']),(-1,sq('h')),(-1,S(lambda i:sq('a'+i))),(-1,S(lambda i:sq('f'+i)))))   # source = 10L+|H|^2+|F2|^2
    for i,j,k in ('123','231','312'):
        d=lambda p,q:m('m'+p,'m'+q)
        E.append(add((1,m('F0','a'+i)),(-1,mul(V['w'+i],add((1,m('f'+j,'m'+j)),(1,m('f'+k,'m'+k)),(-1,m('f'+i,'m'+i)))))))            # Bianchi identity of F2
        E.append(add((1,m('F0','f'+i)),(-1,mul(V['m'+i],add((1,m('w0','h')),(1,m('w'+i,'a'+i)),(-1,m('w'+j,'a'+j)),(-1,m('w'+k,'a'+k)))))))   # H equation
        ww=add(*[(1,sq('w'+x)) for x in '0123'])
        E.append(add((1,mul(ww,sq('m'+i))),(2,mul(d(i,j),add((1,m('w0','w'+k)),(-1,m('w'+i,'w'+j))))),(2,mul(d(i,k),add((1,m('w0','w'+j)),(-1,m('w'+i,'w'+k))))),(-1,sq('f'+i)),(-6,V['L'])))   # Einstein
        E.append(add((1,mul(sq('w'+i),S(lambda x:sq('m'+x)))),(2,mul(V['w'+i],add((1,m('w0','m'+j,'m'+k)),(-1,m('w'+j,'m'+i,'m'+j)),(-1,m('w'+k,'m'+i,'m'+k))))),(1,sq('a'+i)),(-2,V['L'])))   # Einstein
    return E
memo={}
def orb(v):                                        # orbit representative under permutations of the axes
    r=memo.get(v)
    if r is None:
        c=[v]
        for p in P[1:]: c.append(tuple([v[0]]+[v[1+p[i]] for i in range(3)]+[v[4]]+[v[5+p[i]] for i in range(3)]+[v[8]]+[v[9+p[i]] for i in range(3)]+[v[12+p[i]] for i in range(3)]+[v[15]]))
        r=memo[v]=max(c)
    return r
Z=[V[n] for n in X[:8]]+[m('w%d'%a,'m%d'%i) for a in range(4) for i in (1,2,3)]
def main(fb,fc):
    B=[]
    for ln in open(fb):
        t=ln.split()
        if t[0]=='BLOCK': need(t[1] in ('0','L'),'unknown block label'); B.append((t[1],[])); continue
        d={}
        for x in t:
            k,c=x.split(':'); k=tuple(map(int,k.split(','))); need(len(k)==16 and min(k)>=0 and k not in d,'bad monomial in the basis file'); d[k]=int(c)
        B[-1][1].append(d)
    G=[]
    for ln in open(fc):
        if ln[0]=='#': continue
        if ln[0]=='G': G.append([])
        else: G[-1].append([Q(x) for x in ln.split()])
    need(len(G)==len(B)==20 and all(len(g)==len(b[1]) and all(len(r)==i+1 for i,r in enumerate(g)) for g,b in zip(G,B)),'sizes of the two files do not fit')
    # 1. positive definiteness: G >= R - n*2^-80 with R = G rounded to 2^-80; Bareiss elimination on integers
    for g in G:
        n=len(g); s=1<<80; M=[[0]*n for _ in range(n)]
        for i in range(n):
            for j in range(i+1): M[i][j]=M[j][i]=round(g[i][j]*s)
            M[i][i]-=n
        prev=1
        for k in range(n):
            need(M[k][k]>0,'a matrix is not positive definite')
            for i in range(k+1,n):
                for j in range(k+1,n): M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
            prev=M[k][k]
    print('1. all',len(G),'Gram matrices positive definite, sizes',[len(g) for g in G],'%.0fs'%(time.time()-T0),flush=True)
    # 2. the certificate polynomial, averaged over the permutations
    R={}; q=add(*[(1,mul(z,z)) for z in Z])
    for k,v in mul(mul(q,q),V['L']).items(): k=orb(k); R[k]=R.get(k,0)+Q(v)
    for (t,b),g in zip(B,G):
        for i in range(len(b)):
            for j in range(i+1):
                c=g[i][j]*(1 if i==j else 2)
                if c:
                    for k,v in mul(b[i],b[j]).items():
                        if t=='L': k=k[:15]+(k[15]+1,)
                        k=orb(k); R[k]=R.get(k,0)+c*v
    print('2. certificate polynomial has',len(R),'orbit monomials %.0fs'%(time.time()-T0),flush=True)
    # 3. it reduces to 0 modulo (equation)*(monomial of degree 4)
    E=equations(); need(len(E)==14,'number of equations')
    M2=set()
    for x in Z:
        for y in Z: M2|=set(mul(x,y))
    M2|=set(V['L']); M4={tuple(i+j for i,j in zip(x,y)) for x in M2 for y in M2}
    def tp(v): return (sum(v[1:4])+sum(v[5:8])+3*v[0],sum(v[1:4]),v[0],v[4],v)
    rows=set(); memo.clear(); allowed=set(R)
    def sig(v):                                    # sign characters preserved by every equation
        s=[0]*6
        for i in range(3):
            j,k=[x for x in range(3) if x!=i]
            for n,t in ((v[1+i],(j,k,3+i)),(v[5+i],(i,3+j,3+k)),(v[12+i],(j,k,3+i)),(v[9+i],(j,k,3+j,3+k))):
                if n%2:
                    for x in t: s[x]^=1
        if (v[0]+v[4])%2:
            for x in (0,1,2): s[x]^=1
        return tuple(s)
    by={}
    for x in M4: by.setdefault(sig(x),[]).append(x)
    for e in E:
        s={sig(k) for k in e}; need(len(s)==1,'sign characters')
        for x in by.get(s.pop(),[]):
            r={}
            for k,v in e.items(): k=orb(tuple(i+j for i,j in zip(k,x))); r[k]=r.get(k,0)+v
            r={k:v for k,v in r.items() if v}
            if r: rows.add(tuple(sorted(r.items())))
    order={k:i for i,k in enumerate(sorted({k for r in rows for k,_ in r}|set(R),key=tp))}
    rows=sorted(({order[k]:v for k,v in r} for r in rows),key=lambda r:(max(r),len(r))); piv={}
    def red(r):
        while r:
            k=max(r)
            if k not in piv: return r
            c=r[k]
            for j,v in piv[k].items():
                y=r.get(j,0)-c*v
                if y: r[j]=y
                else: r.pop(j,None)
        return r
    for r in rows:
        r=red(dict(r))
        if r: k=max(r); c=Q(r[k]); piv[k]={j:v/c for j,v in r.items()}
    print('3. ideal in degree 6: rank',len(piv),'of',len(order),'%.0fs'%(time.time()-T0),flush=True)
    rest=red({order[k]:v for k,v in R.items() if v}); print('   remainder of the certificate polynomial:',len(rest),'terms %.0fs'%(time.time()-T0)); need(not rest,'the polynomial is not in the ideal')
    print('RESULT certificate valid: every real zero with L >= 0 has L = 0')
if __name__=='__main__':
    D=os.path.dirname(os.path.abspath(__file__)); a=sys.argv[1:]
    main(a[0] if a else os.path.join(D,'p6_diag_basis.txt'),a[1] if len(a)>1 else os.path.join(D,'p6_diag_certificate.txt'))
