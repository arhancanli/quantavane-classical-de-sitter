"""Set A, p = 4, last case of Section 13.4 (V' of dimension two): a four-dimensional group times a surface of constant curvature k0.
Brackets, Ricci tensor, Bianchi identities, flux equations and Einstein equations of the paper, at random rational points.
The Ricci tensor and the flux equations are computed in two ways. Exact fractions."""
import random,sys
from homog import *
rnd=random.Random(4); r=lambda:Q(rnd.randint(-9,9),rnd.choice([1,2,3])); h=Q(1,2)
E0,X,M,P,Z1,Z2,J=range(7); ok=True; cnt=0
def chk(name,a,b):
    global ok,cnt; cnt+=1
    if a!=b: ok=False; print("DIFF",name,a,b)
for trial in range(15):
    mu,a2,a3,k0,h1,h3,h0,f,x,y,O2,O3,O0,t,La,hm,z,O1=[r() for _ in range(18)]
    G=Alg(6,7,{(E0,X):{M:mu},(X,M):{E0:a2},(X,P):{E0:a3},(Z1,Z2):{J:k0},(J,Z1):{Z2:1},(J,Z2):{Z1:-1}})
    chk("jac",G.jac(),{}); chk("unim",G.unim(),True)
    A,B=G.ricA(),G.ricB(); chk("Ric A=B",A,B)
    hand={(E0,E0):h*(a2**2+a3**2-mu**2),(X,X):mu*a2-h*(mu**2+a2**2+a3**2),(M,M):h*(mu**2-a2**2),(P,P):-h*a3**2,(M,P):-h*a2*a3,(Z1,Z1):k0,(Z2,Z2):k0}
    for k in A: chk(("Ric",)+k,A[k],hand.get(k,0))
    vS={(Z1,Z2):1}
    H=form({(X,Z1,Z2):h1,(M,Z1,Z2):hm,(P,Z1,Z2):h3,(X,M,P):h0}); F2=form({(Z1,Z2):f,(X,M):x,(X,P):y,(M,P):z}); Om=form({(X,Z1,Z2):O1,(M,Z1,Z2):O2,(P,Z1,Z2):O3,(X,M,P):O0})
    F4=wedge(Om,{(E0,):Q(1)})
    chk("dH",G.d(H).get((E0,X,Z1,Z2),0),-mu*hm); chk("dF2",G.d(F2).get((E0,X,P),0),-mu*z)
    chk("dH n",len(G.d(H)),int(mu*hm!=0)); chk("dF2 n",len(G.d(F2)),int(mu*z!=0))
    s4=G.d(G.star(F4)); chk("d*F4",(len(s4),abs(sum(s4.values()))),(int(mu*O1!=0),abs(mu*O1)))
    H=form({(X,Z1,Z2):h1,(P,Z1,Z2):h3,(X,M,P):h0}); F2=form({(Z1,Z2):f,(X,M):x,(X,P):y}); Om=form({(M,Z1,Z2):O2,(P,Z1,Z2):O3,(X,M,P):O0}); F4=wedge(Om,{(E0,):Q(1)})
    BI=add((1,G.d(F4)),(-1,wedge(H,F2))); chk("BI",(BI.get((X,M,P,Z1,Z2),0),len(BI)),(a2*O3-a3*O2-h3*x-h0*f,int(a2*O3-a3*O2-h3*x-h0*f!=0)))
    st=G.star; vol=tuple(range(6)); RB=add((-1,G.d(st(H))),(1,wedge(F2,st(F4))))
    # B with one leg along E0 (odd): e^E^e^i invariant, i = X,M,P
    for i,hh in ((M,a3*h0-f*O2+y*O0),(P,-(a2*h0+f*O3+x*O0)),(X,None)):
        Bf=form({(E0,i):Q(1)}); v=ip(G.d(Bf),H)+ip(wedge(Bf,F2),F4); chk("B route",v,wedge(Bf,RB).get(vol,0))
        if hh is not None: chk("H eq %d"%i,abs(v),abs(hh))
    C1={(E0,):Q(1)}; v=ip(G.d(C1),F2)-ip(wedge(H,C1),F4); w=wedge(C1,add((1,G.d(st(F2))),(1,wedge(H,st(F4))))).get(vol,0); chk("F2 eq",abs(v),abs(a2*x+a3*y+h3*O3+h0*O0)); chk("F2 route",v,w)
    E=einstein(G,A,La,H,{2:F2,4:F4},(E0,),t)
    H2,w2,O_=h1**2+h3**2+h0**2,f*f+x*x+y*y,O2**2+O3**2+O0**2; cm=-Q(1,4)*(t+w2+O_)
    he={(E0,E0):h*(O_+t)+cm,(X,X):h*(h1**2+h0**2+x*x+y*y+O0**2)+cm,(M,M):h*(h0**2+x*x+O2**2+O0**2)+cm,(P,P):h*(h3**2+h0**2+y*y+O3**2+O0**2)+cm,(M,P):h*(x*y+O2*O3),(X,P):h*h1*h3,
        (Z1,Z1):h*(h1**2+h3**2+f*f+O2**2+O3**2)+cm,(Z2,Z2):h*(h1**2+h3**2+f*f+O2**2+O3**2)+cm}
    for k in A: chk(("Ein",)+k,E[k],hand.get(k,0)-he.get(k,0))
print("p = 4: %d comparisons with the formulas of the paper, all equal: %s"%(cnt,ok))
control=A[(E0,E0)]==h*(a2**2+a3**2+mu**2)   # wrong sign of mu^2
print("control, a wrong Ricci tensor is accepted:",control)
good=ok and not control
print("RESULT ALL CHECKS PASSED" if good else "RESULT CHECKS FAILED")
sys.exit(0 if good else 1)

