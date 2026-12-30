"""Jet signs for inflections passing through the admissibility boundary."""
from jets import A,B,x,y,t
import sympy as s
p=s.symbols("p")
def ck(q):
    assert s.factor(s.cancel(q))==0
ak=[A[i]/(1+x*x)**i for i in range(5)]
bk=[B[i]/(1+y*y)**i for i in range(5)]
ar=[-(2+i)*ak[i]-x*(ak[i].diff(x)-3*x*ak[i]/(1+x*x)) for i in range(3)]
br=[-(2+i)*bk[i]-y*(bk[i].diff(y)-3*y*bk[i]/(1+y*y)) for i in range(3)]
ev={y:3/(2*x),t:(3/x-2*x)/5}
u,v,w=[s.factor((ar[i]+br[i]).subs(ev)) for i in range(3)]
ck(w-2*v**2/u+6*(2*x*x+3)*(4*x**4+18*x*x+9)/(5*x*(1+x*x)*(4*x*x+9)))
ck((ak[1]+s.Rational(4,5)).subs(ev))
print("Interior crossing signs checked.")
b=2*p*p*(p-2)/(3*p-1)
Y=s.sqrt(b);X=p/Y
h=10*p/(4*p-3)
ep={x:X,y:Y,t:-1/Y}
def at(g):return s.factor(s.cancel(g.subs(ep)))
def edge(i):return at(h*ak[i]+bk[i])
j=ak[1]*bk[2]-ak[2]*bk[1]
print("Boundary minor",s.factor(s.cancel(j.subs(t,-1/y))))
ck(edge(1));ck(edge(2))
ck(edge(3)-6*(2*p+1)**2*(6*p**2-9*p+4)/(5*p**2*(p-2)*(4*p-3)))
ck(at(y*(h*ar[0]+br[0]-y*(h*ar[1]+br[1])))+
    12*p**2*(p-2)*(2*p+1)*(4*p**2-6*p+1)/((3*p-1)*(4*p-3)*(2*p**2-2*p+1)))
W=s.factor(s.cancel(h**2*(1+X*X)**3/(1+Y*Y)**3))
ck(W-3125*p**2*(3*p-1)**3/(2*(p-2)**3*(4*p-3)**2*(2*p**2-2*p+1)**3))
ck(W.diff(p)+9375*p*(2*p+1)*(3*p-1)**2*(4*p**2-6*p+1)*(6*p**2-9*p+4)/(2*(p-2)**4*(4*p-3)**3*(2*p**2-2*p+1)**4))
print("Boundary crossing signs and unique weight parametrization checked.")
