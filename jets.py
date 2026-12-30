import sympy as s
x,y,t=s.symbols('x y t')
def D(k):
    a=[k]
    for i in range(5):
        a.append(s.expand((a[i].diff(k)*(1-t*k))*(1+k*k)-(3+2*i)*a[i]*(k+t)))
    return a
# Instead use z expansion at radius 1. Compute nth derivative times (1+k^2)^(3/2+n)
def jets(k):
    z,w=s.symbols('z w')
    a=[z]
    for i in range(5):
        p=a[-1]
        a.append(s.expand((z*z+w*w)*(p.diff(z)+t*p.diff(w))-(3+2*i)*p*(z+w*t)))
    return [p.subs({z:k,w:1}) for p in a]
A=jets(x);B=[p.subs(t,-t)*(-1)**i for i,p in enumerate(jets(y))]
def minor(i,j):return s.factor(A[i]*B[j]*(1+x*x)**(j-i)-A[j]*B[i]*(1+y*y)**(j-i))
if __name__=='__main__':
 m=minor(1,2);n=minor(1,3)
 print(m)
 print('degrees',s.degree(m,t),s.degree(n,t))
 e=s.resultant(m,n,t)
 print([(s.degree(h,x),s.degree(h,y),k,len(str(h))) for h,k in s.factor_list(e)[1]])
 for h,k in s.factor_list(e)[1]:
    if len(str(h))<1300:print(h)

