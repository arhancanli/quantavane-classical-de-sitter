"""(1) Four published points of arXiv:2201.04152 (App. C, five digits; three with Lam>0, one with Lam<0 and F5 not zero) satisfy the
equations of both programs, and so does the nearly Kaehler AdS4 solution of massive IIA on SU(2)xSU(2) (hep-th/0403049, hep-th/0412250),
which has H, F0, F2, F4, F6 all non-zero and no sources.  (2) Programs A and B agree entry by entry on random rational data that do not solve the equations.  (3) Source currents of the published points."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import equations_a as A, equations_b as B, random
from fractions import Fraction as Q
from itertools import combinations
P6=[(1,2,3),(1,4,5),(2,5,6),(3,4,6)]
pts={'s6666+1':(0.0019,{(1,2,5):.24103,(1,3,4):.098649,(2,3,6):-.25101,(4,5,6):.45935},{0:{():-.5871},2:{(1,6):.56149,(2,4):.49009,(3,5):-.551},4:{},6:{}},
 {(1,2,3):.11063,(1,4,5):-.71643,(2,1,3):-.028654,(2,5,6):-.73726,(3,1,2):.10166,(3,4,6):-.71741,(4,1,5):.10447,(4,3,6):.11384,(5,1,4):-.027882,(5,2,6):.11078,(6,2,5):-.10152,(6,3,4):-.027844},6,P6,[10,-.64856,-.28674,-.62522]),
 's66+1':(0.25915,{(1,2,5):-.095031,(1,3,4):-.095031,(2,3,6):-.69318,(4,5,6):-.79175},{0:{():1.2685},2:{(1,6):-.053287,(2,4):.18526,(2,5):-.44051,(3,4):.44051,(3,5):.18526},4:{(1,2,4,6):.20229,(1,2,5,6):.080552,(1,3,4,6):-.080552,(1,3,5,6):.20229},6:{}},
 {(1,2,3):-.48293,(1,4,5):.50315,(2,4,6):-.38643,(2,5,6):-.15388,(3,4,6):.15388,(3,5,6):-.38643,(4,2,6):-.37091,(4,3,6):.14769,(5,2,6):-.14769,(5,3,6):-.37091},6,P6,[10,8.6452,-.8438,-.8438]),
 's55+28':(0.070923,{(1,2,5):.057659,(1,2,6):.84321,(3,4,5):-.38,(3,4,6):.26525},{1:{(5,):1.},3:{(1,3,5):-.16181,(1,3,6):-.0038892,(1,4,6):.16022,(2,3,5):-.0001645,(2,3,6):-.1408,(2,4,5):-.13582,(2,4,6):-.0045142},5:{}},
 {(1,4,5):-.052068,(1,4,6):-.68811,(2,3,5):-.062695,(2,4,5):.00011416,(2,4,6):.00020752,(3,1,5):-.00002051,(3,2,5):-.015941,(4,1,5):-.0099985,(4,1,6):-.13214,(6,1,4):-.54525,(3,1,6):-.00020752},5,[(1,2),(3,4),(5,6)],[2.2601,5.167,-.46062]),
 's55-1':(-0.033561,{(1,2,5):.064459,(1,2,6):.0056405,(3,4,5):.069322,(3,4,6):-.17184},{1:{(5,):.011227,(6,):-.070069},3:{(1,3,5):.16616,(1,3,6):.17837,(1,4,5):.11969,(1,4,6):-.2383,(2,3,5):-.075801,(2,3,6):-.077512,(2,4,5):-.0060063,(2,4,6):-.079968},5:{(1,2,3,4,5):-.008645,(1,2,3,4,6):-.0013851}},
 {(1,3,5):-.27755,(1,3,6):-.0073778,(1,4,5):-.25336,(1,4,6):-.039444,(2,3,5):.054799,(2,3,6):.057591,(2,4,5):.059283,(2,4,6):.0022988,(3,1,5):.0028896,(3,1,6):-.0044766,(3,2,5):.0019835,(3,2,6):-.020978,(4,1,5):.016741,(4,1,6):.0075944,(4,2,5):-.014713,(4,2,6):.020748,(5,1,3):-.14682,(5,1,4):-.13679,(5,2,3):.093115,(5,2,4):.086751,(6,1,3):-.023524,(6,1,4):-.021917,(6,2,3):.014919,(6,2,4):.0139},5,[(1,2),(3,4)],[.65385,.067793])}
def worst(m,f,L,H,F,src=(),pv={}):
    o=m.residuals(6,4,f,L,H,F,list(src),.5); return max(abs(abs(v)-abs(pv[k[1:]])) if k[0]=='BI' and k[1:] in pv else abs(v) for k,v in o.items())
for nm,(R4,H,F,f,p,pl,T) in pts.items():
    src=[(p,{(i,i):1 for i in P},'',t/(p+1)) for P,t in zip(pl,T)]; w=[]
    for m in (A,B):
        o=m.residuals(6,4,f,R4/4,H,F,src,.5); pv={tuple(i for i in range(1,7) if i not in P):t/(p+1) for P,t in zip(pl,T)}
        w.append(max(abs(abs(v)-abs(pv[k[1:]])) if k[0]=='BI' and k[1:] in pv else abs(v) for k,v in o.items()))
    g=A.Alg(6,f); cl=[max(abs(x) for x in list(g.d({k:1.}).values())+[0.]) for k in pv]
    print(nm,'largest residual A %.1e B %.1e'%tuple(w),' |d vol_perp| of the source sets',['%.3f'%x for x in cl])
def flip(F,q): return {k:({i:-x for i,x in v.items()} if k==q else v) for k,v in F.items()}
R4,H,F,f,p,pl,T=pts['s55-1']; src=[(p,{(i,i):1 for i in P},'',t/(p+1)) for P,t in zip(pl,T)]; pv={tuple(i for i in range(1,7) if i not in P):t/(p+1) for P,t in zip(pl,T)}
print('s55-1 with the sign of F5 reversed: largest residual A %.1e B %.1e'%tuple(worst(m,f,R4/4,H,flip(F,5),src,pv) for m in (A,B)))
# nearly Kaehler: s_i, S_i left-invariant on the two SU(2) factors, d s_1 = -s_2 s_3; e^i = sqrt3 b (s_i-S_i), e^{i+3} = b (s_i+S_i), J = sum e^i e^{i+3}
from itertools import product
b=1.; r3=3**.5; M=[[0.]*6 for _ in range(6)]
for i in range(3): M[i][i]=r3*b; M[i][i+3]=-r3*b; M[i+3][i]=b; M[i+3][i+3]=b
def inv6(M):
    m=[r[:]+[float(i==j) for j in range(6)] for i,r in enumerate(M)]
    for c in range(6):
        p=max(range(c,6),key=lambda i:abs(m[i][c])); m[c],m[p]=m[p],m[c]; q=m[c][c]; m[c]=[x/q for x in m[c]]
        for i in range(6):
            if i!=c: q=m[i][c]; m[i]=[x-q*y for x,y in zip(m[i],m[c])]
    return [r[6:] for r in m]
I=inv6(M); base={}
for o_ in (0,3):
    for x,y,w_ in ((0,1,2),(1,2,0),(2,0,1)): base[(w_+o_,x+o_,y+o_)]=1.; base[(w_+o_,y+o_,x+o_)]=-1.
f={(a+1,x+1,y+1):sum(M[a][u]*v*I[p_][x]*I[q_][y] for (u,p_,q_),v in base.items()) for a in range(6) for x,y in combinations(range(6),2)}
al=A.Alg(6,f); J={(i,i+3):1. for i in (1,2,3)}; dJ=al.d(J); ff=(A.ip(dJ,dJ)*9/16)**.5; Re={k:v*1.5/ff for k,v in dJ.items() if abs(v)>1e-14}   # dJ = (2/3) f Re Omega, |Re Omega|^2 = 4
m0=(5/27.)**.5*ff; JJ=A.wedge(J,J); res=[]
for sH,s4,s6 in product((1,-1),repeat=3):
    H={k:sH*.4*m0*v for k,v in Re.items()}; F={0:{():m0},2:{k:ff/9*v for k,v in J.items()},4:{k:s4*.3*m0*v for k,v in JJ.items()},6:{(1,2,3,4,5,6):s6*ff}}
    res.append((max(worst(m,f,-48/25.*m0*m0,H,F) for m in (A,B)),sH,s4,s6))
res.sort(); print('nearly Kaehler AdS4, signs of H,F4,F6',res[0][1:],'largest residual, A and B: %.1e;'%res[0][0],'next best sign choice %.1e'%res[1][0])
random.seed(5); h=Q(1,2); rr=lambda: Q(random.randint(-9,9),random.randint(1,5)); bad=cnt=0
def inv(M):
    n=len(M); m=[r[:]+[Q(int(i==j)) for j in range(n)] for i,r in enumerate(M)]
    for c in range(n):
        p=next(i for i in range(c,n) if m[i][c]!=0); m[c],m[p]=m[p],m[c]; q=m[c][c]; m[c]=[x/q for x in m[c]]
        for i in range(n):
            if i!=c: q=m[i][c]; m[i]=[x-q*y for x,y in zip(m[i],m[c])]
    return [r[n:] for r in m]
for tr in range(16):
    n=random.choice([4,5]) if tr<12 else 6; d=10-n; f={}
    if tr%4<2:                                  # semidirect product of a line and an abelian ideal
        D=[[rr() for _ in range(n-1)] for _ in range(n-1)]; D[0][0]-=sum(D[i][i] for i in range(n-1))
        for i in range(n-1):
            for j in range(n-1): f[(i+1,n,j+1)]=D[i][j]
    else:                                       # su(2) or sl(2) plus abelian, in a random basis
        s=random.choice([1,-1]); base={(1,2,3):Q(1),(2,3,1):Q(1),(3,1,2):Q(s)}; P=[[rr()+(7 if i==j else 0) for j in range(n)] for i in range(n)]; I=inv(P); g={}
        for (a,b,c),v in base.items(): g[(a,b,c)]=v; g[(a,c,b)]=-v
        for a in range(1,n+1):
            for b,c in combinations(range(1,n+1),2): f[(a,b,c)]=sum(I[a-1][x-1]*v*P[y-1][b-1]*P[z-1][c-1] for (x,y,z),v in g.items())
    F=lambda q:{k:rr() for k in combinations(range(1,n+1),q)}; IIA=tr%2
    Fs={q:F(q) for q in ((0,2,4,6) if IIA else (1,3,5)) if q<=n}
    src=[(p,{(x,y):int(x==y) for x in range(1,p+2-d) for y in range(x,p+2-d)},'',rr()) for p in ([6] if IIA else [5,7])]
    a=(n,d,f,rr(),F(3),Fs,src,h); X=A.residuals(*a); Y=B.residuals(*a)
    for k in set(X)|set(Y): cnt+=1; x,y=X.get(k,0),Y.get(k,0); bad+=(x!=y and not(k[0]=='J' and x==-y))
print('RESULT entries compared',cnt,'different',bad)
