# Set B, p = 4, last case of Section 13.4, with letters: Jacobi identities, the most general invariant fluxes, all flux equations, and the relations (67), (68)
import sys
from cart import *
# test: round S^3 as SU(2) with [ei,ej]=eps ek has Ric=1/2; S^2=SU(2)/U(1) with same brackets has Ric=1
g=G(3,3,{(0,1):{2:1},(1,2):{0:1},(2,0):{1:1}}); ok=[g.ric()[0,0]==Q(1,2),G(2,3,{(0,1):{2:1},(1,2):{0:1},(2,0):{1:1}}).ric()[0,0]==1]; print("known Ricci tensors of S^3 and S^2:",ok)
mu,a2,a3,ka,h0,h1,h2,h3,f,b2,b3,z1,O0,O1,O2,O3,t,L=V("mu a2 a3 ka h0 h1 h2 h3 f b2 b3 z1 O0 O1 O2 O3 t L")
# 0=E 1=x 2=m 3=m' 4,5=S 6=J ; general K'-invariant fluxes of the right parity
g=G(6,7,{(0,1):{2:mu},(1,2):{0:a2},(1,3):{0:a3},(4,5):{6:ka},(6,4):{5:1},(6,5):{4:-1}})
ok+=[g.jac()==[],g.unim()]; print("Jacobi and unimodular:",ok[-2:])
H=F((h0,(1,2,3)),(h1,(1,4,5)),(h2,(2,4,5)),(h3,(3,4,5)))
F2=F((f,(4,5)),(b2,(1,2)),(b3,(1,3)),(z1,(2,3)))
F4=F((O0,(1,2,3,0)),(O1,(1,4,5,0)),(O2,(2,4,5,0)),(O3,(3,4,5,0)))
bi=[v for X in (g.d(H),g.d(F2)) for v in X.values()]; ok.append(same(bi,[mu*h2,mu*z1])); print("dH, dF_2:",bi)
c3=[g.d({k:cv(1)}) for k in ((1,2,3),(1,4,5),(2,4,5),(3,4,5))]; f4=[ip(x,F4) for x in c3]; ok.append(same(f4,[mu*O1])); print("F_4 equation:",f4)
c1=g.d({(0,):cv(1)}); print("F2 eq:",ip(c1,F2)-ip(w(H,{(0,):cv(1)}),F4))
z={"h2","z1","O1"}; cut=lambda A:{k:v for k,v in ((k,P({m:c for m,c in v.d.items() if not z&set(m)})) for k,v in A.items()) if v}
H,F2,F4=cut(H),cut(F2),cut(F4)
he=[]
for i in (1,2,3):
    be=F((1,(i,0))); he.append(ip(g.d(be),H)+ip(w(be,F2),F4))
ok.append(same(he,[a3*h0-f*O2+b3*O0,a2*h0+f*O3+b2*O0])); print("H equation:",he)
bt=ad(g.d(F4),w(H,F2),-1); print("BI source comps:",bt)
E=eins(g,g.ric(),H,[F2,F4],(0,),t,L); q2=lambda A:ip(A,A)
eq=[v for v in E.values() if v]+[4*L-t+q2(F2)+q2(F4),t+2*q2(H)-3*q2(F2)-q2(F4)]
tg=[a2*a2+b2*b2-O3*O3-mu*mu-h3*h3-4*L-h1*h1,a3*a3+b3*b3-O2*O2-4*L-h1*h1,a2*a3+b2*b3+O2*O3,h0*h0+O0*O0-f*f-4*L-h1*h1]
sp=[span(eq,x) for x in tg]; ct=span(eq,tg[3]-L); ok+=sp
print("the relations (67), (68) follow:",sp,"control, a wrong one:",ct); good=all(ok) and not ct
print("RESULT ALL CHECKS PASSED" if good else "RESULT CHECKS FAILED")
sys.exit(0 if good else 1)
