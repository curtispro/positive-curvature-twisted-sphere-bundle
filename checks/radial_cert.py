"""Exact lower and upper integral for the radial n=1 test. Python 3 standard library."""
from fractions import Fraction
from math import comb
class Poly(tuple):
    def __new__(cls, data):
        return tuple.__new__(cls, (data,) if isinstance(data,int) else data)
    def __add__(self, other):
        a,b=self,Poly(other)
        return Poly((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b))))
    __radd__=__add__
    def __neg__(self):
        return Poly(-a for a in self)
    def __sub__(self,other):
        return self + (-other)
    def __rsub__(self,other):
        return (-self) + other
    def __mul__(self,other):
        b=Poly(other)
        c=[0]*(len(self)+len(b)-1)
        for i,a in enumerate(self):
            for j,d in enumerate(b):
                c[i+j]+=a*d
        return Poly(c)
    __rmul__=__mul__
    def __pow__(self,k):
        b=Poly(1)
        for _ in range(k):
            b=b*self
        return b
    def D(self):
        return Poly((i+1)*u for i,u in enumerate(self[1:]))
    def at(self,z):
        p=0
        for u in reversed(self):
            p=p*z+u
        return p
    def cancel(self):
        assert self[:4]==(0,)*4
        p=self[4:]
        for _ in range(8):
            q=[p[0]]
            for u in p[1:]:
                q.append(q[-1]+u)
            assert q[-1]==0
            p=q[:-1]
        return Poly(p)
x=Poly([0,1])
y=1-x
s=x**2+y**2
P=s**2+2*x**2*y**2
F=4*y**2+x**2
G=4*x**2+y**2
U=x**2*F
V=y**2*G
def even(a):
    return sum(v*x**(2*j)*y**(2*(len(a)-1-j)) for j,v in enumerate(a))
H=even([4,146,958,2258,2266,1232,336])
R=even([148,366,352,180,52,6])
# The polynomial W below denotes five times the metric profile.
W=-36*x**2*y**3-10*y*x**3*(1+4*y)-5*x**3*y**3*(23*y**3+150*x*y**2+30*x**2*y+13*x**3)
p=y**3*s*(x**2+2*y**2)
q=-x**3*s*(2*x**2+y**2)
r=s*W.D()
u=s*r.D()
e=u*x*F*P-2*p*r
l=-r.at(y)*y*G*F*P+4*(F-y**2)*r*y*G*P-4*q*F*(W.at(y)+2*W)
c=-p*(3*U+P-V)*y*G+2*q*(U-P)*x*F
A=(4*r**2*P**2*x**2*y**8*F*s*H -4*e**2*(4*y**2+5*x**2)*y**6*G**2*P**2 - R*l**2*x**4*y**2 +4*c*e*l*P).cancel()
B=200*F**2*P*s**2*H

# Independent cross-check from the differentiated orbit metric.
# No hard-coded R, determinant or p_i polynomials enter this evaluation.
# A dot is derivative in t, with x = sin(t/2)/(sin(t/2)+cos(t/2)).
def check(x0):
    rate=Fraction(s.at(x0),2)
    def dots(poly):
        d=s*poly.D()
        return (Fraction(poly.at(x0)),Fraction(d.at(x0),2),Fraction((s*d.D()).at(x0),4))
    def profile(poly):
        a,b,c=dots(poly)
        e,f,g=dots(P)
        p1=(b/a-f/e)/2
        r1=-p1*p1-(c/a-(b/a)**2-g/e+(f/e)**2)/2
        return a/e,p1,r1
    u0,p1,R1=profile(U)
    v0,p2,R2=profile(V)
    w,dw,ddw=[a/5 for a in dots(W)]
    ws,dws,_=[a/5 for a in dots(W.at(y))]
    # lambda_i times f1*f2 in index order.
    h1,h2,h3=v0+1-u0,u0+1-v0,u0+v0-1
    A1=(2*u0*h1-h2*h3)/(u0*v0)
    C3m1= -h2*p1-h1*p2-2*u0*p1+h3*p2
    det=R1*A1-C3m1*C3m1/(u0*v0)
    E1=ddw-p1*dw
    G2=dws+(4-h3/u0)*dw-2*p2*(ws+2*w)
    cost=(A1*E1**2/u0 + R1*G2**2/v0 - 2*C3m1*E1*G2/(u0*v0))/det
    assert (dw*dw/u0-cost)/rate==A.at(x0)/B.at(x0)
for i in range(1,81):
    check(Fraction(i,81))

n=max(len(A),len(B))-1
def bern(a):
    return [sum(a[j]*comb(i,j)/Fraction(comb(n,j)) for j in range(min(i+1,len(a)))) for i in range(n+1)]
def bisect(a):
    left=[a[0]];right=[a[-1]]
    while len(a)>1:
        a=[(p+q)/2 for p,q in zip(a[1:],a)]
        left.append(a[0])
        right.append(a[-1])
    return left,right[::-1]
def integral(a,b,depth):
    if depth==0:
        assert min(b)>0
        r=[p/q for p,q in zip(a,b)]
        return min(r),max(r)
    v,w=[integral(p,q,depth-1) for p,q in zip(bisect(a),bisect(b))]
    return tuple((i+j)/2 for i,j in zip(v,w))
print('degree',n)
for depth in [7]:
    bounds=integral(bern(A),bern(B),depth)
    assert bounds[0]+Fraction(72,5)>Fraction(111,100) and bounds[1]+Fraction(72,5)<Fraction(185,100)
    print(depth,[float(v+Fraction(72,5)) for v in bounds])
