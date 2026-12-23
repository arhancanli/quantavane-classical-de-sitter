"""Set A, p = 5, Section 13.5: brackets, Ricci tensor, Bianchi identities, flux equations and Einstein equations of the paper
at random rational points. The Ricci tensor and the flux equations are computed in two ways. Exact fractions.
Names: M,Lc = e_1,e_2 of the paper; pm,pl = h_1,h_2; km,kl = k_1,k_2; a1,b1 = the part of F_3 that the equations remove."""
import random,sys
from homog import *
rnd=random.Random(5); r=lambda:Q(rnd.randint(-9,9),rnd.choice([1,2,3]))
M,Lc,Z1,Z2,Y1,Y2,J=range(7)
ok=True; cnt=0
def chk(name,a,b):
    global ok,cnt; cnt+=1
    if a!=b: ok=False; print("DIFF",name,a,b)
for trial in range(12):
    lam,gam,q=r(),r(),r(); m0=rnd.choice([(3,4,5),(5,12,13),(8,15,17),(-3,4,5),(20,-21,29)]); s,c=Q(m0[0],m0[2]),Q(m0[1],m0[2])
    pm,pl,km,kl,a,b,a1,b1,fm,fl,ph,t,La=[r() for _ in range(13)]
    br={(M,Z1):{Y1:lam},(M,Z2):{Y2:lam},(Y1,M):{Z1:gam},(Y2,M):{Z2:gam},(Y1,Z1):{M:q*s,Lc:q*c},(Y2,Z2):{M:q*s,Lc:q*c},
        (Z1,Z2):{J:-lam*q*s},(Y1,Y2):{J:-gam*q*s},(J,Z1):{Z2:1},(J,Z2):{Z1:-1},(J,Y1):{Y2:1},(J,Y2):{Y1:-1}}
    G=Alg(6,7,br); chk("jac",G.jac(),{}); chk("unim",G.unim(),True)
    wR={(Z1,Y1):1,(Z2,Y2):1}; wI={(Z1,Y2):1,(Z2,Y1):-1}; vS={(Z1,Z2):1}; vI={(Y1,Y2):1}
    e=lambda u,w:form({(M,):u,(Lc,):w})
    H=add((1,wedge(e(pm,pl),vS)),(1,wedge(e(km,kl),vI))); F1=e(ph*c,-ph*s)
    F3=add((1,wedge(e(a1,b1),wR)),(1,wedge(e(a,b),wI))); F5=wedge(e(fm,fl),wedge(vS,vI))
    A,B=G.ricA(),G.ricB(); chk("Ric A=B",A,B)
    D=lam-gam; hand={(M,M):q*q*s*s-D*D,(Lc,Lc):q*q*c*c,(M,Lc):q*q*s*c}
    for i in (Z1,Z2): hand[i,i]=Q(1,2)*(gam**2-lam**2-q*q)-2*lam*q*s
    for i in (Y1,Y2): hand[i,i]=Q(1,2)*(lam**2-gam**2-q*q)-2*gam*q*s
    for k,v in A.items(): chk(("Ric",)+k,v,hand.get(k,0))
    # Bianchi
    chk("dF1",G.d(F1),{}); dH=G.d(H); chk("dH",dH,wedge(form({(M,Lc):1}),{k:(pl*gam-kl*lam)*v for k,v in wI.items()}) if pl*gam!=kl*lam else {})
    BI=add((1,G.d(F3)),(-1,wedge(H,F1)))
    pv,kv=s*pm+c*pl,s*km+c*kl
    chk("BI1",BI.get((M,Lc,Z1,Z2),0),-2*lam*b+ph*pv); chk("BI2",BI.get((M,Lc,Y1,Y2),0),2*gam*b+ph*kv); chk("BI3",BI.get((Z1,Z2,Y1,Y2),0),-2*q*(a1*s+b1*c)); chk("BI rest",len([k for k in BI if k not in ((M,Lc,Z1,Z2),(M,Lc,Y1,Y2),(Z1,Z2,Y1,Y2))]),0)
    # flux equations, two routes: variation, and Hodge star
    st=G.star; vol=tuple(range(6))
    RB=add((-1,G.d(st(H))),(1,wedge(F1,st(F3))),(1,wedge(F3,st(F5)))); RC=add((-1,G.d(st(F3))),(-1,wedge(H,st(F5)))); R4=G.d(st(F5))
    def vB(X): return ip(G.d(X),H)+ip(wedge(X,F1),F3)+ip(wedge(X,F3),F5)
    def vC(X): return ip(G.d(X),F3)-ip(wedge(H,X),F5)
    hB={'R':2*ph*(c*a1-s*b1)-2*(a1*fm+b1*fl),'I':2*(gam*km-lam*pm)+2*ph*(c*a-s*b)-2*(a*fm+b*fl)}
    for nm,X in (('R',wR),('I',wI)): chk("H"+nm,vB(X),hB[nm]); chk("H* "+nm,wedge(X,RB).get(vol,0),hB[nm])
    pf,kf=pm*fm+pl*fl,km*fm+kl*fl
    for nm,X,h in (('Yvol',vI,-2*lam*a-pf),('Zvol',vS,2*gam*a-kf),('ml',{(M,Lc):1},2*q*(s*b1-c*a1))): chk("C2"+nm,vC(X),h); chk("C2* "+nm,wedge(X,RC).get(vol,0),h)
    X=wedge({(M,Lc):1},wR); chk("C4",ip(G.d(X),F5),-2*q*(s*fl-c*fm)); chk("C4b",ip(G.d(wedge({(M,Lc):1},wI)),F5),0)
    chk("C4*",abs(wedge(X,R4).get(vol,0)),abs(2*q*(s*fl-c*fm)))
    # Einstein with a1=b1=0
    F3=wedge(e(a,b),wI); E=einstein(G,A,La,H,{1:F1,3:F3,5:F5},(Y1,Y2),t)
    p2,k2,A2,f2=pm*pm+pl*pl,km*km+kl*kl,a*a+b*b,fm*fm+fl*fl; h=Q(1,2)
    s2=ph*ph+2*A2+f2; cm=-Q(1,4)*(t+s2)
    he={(M,M):h*(pm**2+km**2)+a*a+h*fm*fm+h*c*c*ph*ph+cm,(Lc,Lc):h*(pl**2+kl**2)+b*b+h*fl*fl+h*s*s*ph*ph+cm,(M,Lc):h*(pm*pl+km*kl)+a*b+h*fm*fl-h*s*c*ph*ph,
        (Z1,Z1):h*(p2+A2+f2)+cm,(Z2,Z2):h*(p2+A2+f2)+cm,(Y1,Y1):h*(k2+A2+f2+t)+cm,(Y2,Y2):h*(k2+A2+f2+t)+cm}
    for k in A: chk(("Ein",)+k,E[k],hand.get(k,0)-he.get(k,0))
print("p = 5: %d comparisons with the formulas of the paper, all equal: %s"%(cnt,ok))
control=A[(M,M)]==q*q*s*s-(lam+gam)**2   # wrong sign of gamma
print("control, a wrong Ricci tensor is accepted:",control)
good=ok and not control
print("RESULT ALL CHECKS PASSED" if good else "RESULT CHECKS FAILED")
sys.exit(0 if good else 1)

