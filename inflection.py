"""Exact elimination for cap inflections of order >= 2 on an admissible tangent."""
import sympy as s
from jets import jets,minor,x,y,t
d,p,z,h,b,k,q=s.symbols("d p z h b k q")
def red(g):
    out=0
    for (i,j,l),c in s.Poly(g,x,y,t).terms():
        out+=c*(x**(i-j) if i>=j else y**(j-i))*p**min(i,j)*t**l
    u=s.rem(s.expand(out.subs(x,d+y)),y*y+d*y-p,y)
    assert s.expand(g-u.subs({p:x*y,d:x-y}))==0
    return u
m,n=[red(s.cancel(minor(1,i)/(3*(x+y)))) for i in (2,3)]
r=s.subresultants(m,n,t)
H=s.cancel(r[-1]/(-60*d*p*(2*p-3)*(2*p-1)*(d**2+(p+1)**2)**7))
assert H.is_polynomial(d,p)
assert s.factor(r[-2].subs(p,s.Rational(3,2)))==5625*d*(2*d+5*t)*(4*d**2+25)**3*(192*d**6+3601*d**4+22770*d**2+48600)/512
assert s.factor(s.resultant(m.subs(d,0),n.subs(d,0),t))==-16*(p+1)**11*(2*p-3)*(2*p-1)*(54*p**2+13*p-6)**2
assert s.factor(m.subs({d:0,p:s.Rational(3,2)}))==s.Rational(125,2)*t**2
f=s.cancel(m.subs({d:(p-b)/y,t:k/y})*y**4).expand().subs(y**2,b)
g=s.cancel(n.subs({d:(p-b)/y,t:k/y})*y**7).expand().subs(y**2,b)
hh=s.cancel(H.subs({d:(p-b)/y})*y**8).expand().subs(y**2,b)
def test(name,e):
    num,den=s.cancel(e).as_numer_denom()
    L=s.Poly(num,z,h,q)
    assert L.domain==s.ZZ and min(L.coeffs())>0 and L.TC()>0
    assert min(s.Poly(den,z,h,q).coeffs())>0 and den.subs({z:0,h:0,q:0})>0
    print(name,L.degree_list(),len(L.terms()),min(L.coeffs()),flush=True)
def run():
    print("SymPy",s.__version__)
    test('H-small',-H.subs({d:z,p:(1+13*h)/(1+h)}))
    test('H-tall',-hh.subs({p:13+h,b:4*z/(3*(1+z))}))
    test('M-wide',-f.subs(k,(b*q/p-1)/(1+q)).subs({b:2+z,p:(15+z)/2+h}))
    box={b:(s.Rational(4,3)+2*z)/(1+z),p:13+h}
    test('M-middle',-f.subs(k,(-1-q/8)/(1+q)).subs(box))
    G=s.Poly(s.cancel(g.subs(k,(b*q/p-s.Rational(1,8))/(1+q))*p**4*(1+q)**4),q)
    for i in range(5):test('N-middle-'+str(i),G.nth(i).subs(box))
    from jets import A,B
    for i in range(1,5):
        f4=s.factor((A[i]/(1+x*x)**i+B[i]/(1+y*y)**i).subs(t,2*(y-x)/5).subs(y,3/(2*x)))
        if i<4: assert f4==0
        else: assert s.cancel(f4+24*(x**2+3)*(2*x**2+3)*(4*x**2+3)/(125*x**3))==0
    print("All checks passed.")
if __name__=="__main__":run()

