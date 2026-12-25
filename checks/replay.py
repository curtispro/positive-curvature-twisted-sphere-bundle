"""Recompute the two tables from the draft and compare them with the Lean literals."""
from fractions import Fraction as F
from math import floor
from pathlib import Path
import re
import sys

if not __debug__:
    sys.exit("Assertions must be enabled. Run python3 without -O.")

import sixnewcheck as jets
import radial_cert as rad
import coordinate_check  # runs the independent coordinate computation

source = Path(__file__).resolve().parents[1] / "Twisted"
interp = (source / "Interpolation.lean").read_text(encoding="utf-8")
table = interp.split("def terms : List Term := [", 1)[1].split("]", 1)[0]
entries = [tuple(map(int, x.split(","))) for x in re.findall(r"⟨([^⟩]+)⟩", table)]
assert len(entries) == 10
assert [(n, r) for n,r,*_ in entries] == jets.indices
assert [F(a,d) for _,_,a,d,_,_ in entries] == jets.c3
assert [F(a,d) for _,_,_,_,a,d in entries] == jets.c1
for n,r,_,d3,_,d1 in entries:
    assert (n+r) % 2 == 0 and 0 <= n+r <= 2*n
    assert 1180480 % d3 == 1180480 % d1 == 0
    assert 8 % 2**((n-1)//2) == 0
    assert all(11025 % (n-2*j)**2 == 0 for j in range(n+1))
assert 11025 * 8 * 1180480 == 104118336000
print("Both Lean coefficient vectors and all denominator scales agree.")

import short_six
short_six.check()
fixed = (source / "FixedReference.lean").read_text(encoding="utf-8")
def get_literals(name):
    rows = fixed.split("def " + name + " : List ℤ := [", 1)[1].split("]", 1)[0]
    return [int(x) for x in rows.split(",") if x.strip()]
n, b = short_six.data()
assert get_literals("numCoeffs") == n == short_six.trim(rad.A)
assert get_literals("denCoeffs") == b == short_six.trim(rad.B)
assert len(n) == 45 and len(b) == 25
print("The two fixed polynomials agree with both derivations (45 and 25 coefficients).")

def leaves(a, b, depth):
    if depth == 0:
        assert min(b) > 0
        yield floor(10000 * min(x/y for x, y in zip(a,b)))
    else:
        for u,v in zip(rad.bisect(a), rad.bisect(b)):
            yield from leaves(u, v, depth-1)

radial = (source / "Radial.lean").read_text(encoding="utf-8")
table = radial.split("def roundedBounds : List ℤ := [", 1)[1].split("]", 1)[0]
literal = [int(a) for a in table.split(",") if a.strip()]
computed = list(leaves(rad.bern(rad.A), rad.bern(rad.B), 7))
assert literal == computed
assert len(literal) == 128 and sum(literal) == -17010226
bound = F(72,5) + F(sum(literal),1280000)
assert bound > F(111,100)
print(f"128 cell bounds agree. Rounded lower bound for J is {bound} > 111/100.")

# Independent homogeneous Horner expansion of the sign tests in IntegralProof.
def step(a,b,p):
    return [a*u + b*v for u,v in zip(p+[0], [0]+p)]
def trans(d,j,p):
    w,v = [1],[0]
    for k in reversed(p):
        w = step(d,d,w)
        v = [k*s + t for s,t in zip(w, step(j,j+1,v))]
    return v
assert min(trans(1,0,[12799]+b[1:])) == 12775
for j,k in enumerate(literal):
    test = trans(128,j,[10000*x-k*y for x,y in zip(n,b+[0]*20)])
    assert len(test) == 46 and min(test) >= 0
print('All 5,888 homogeneous coefficient signs and the denominator test pass.')

count = 0
for u in (F(1,10), F(1,40), F(-1,10), F(-1,40)):
    c,s = (1-u*u)/(1+u*u), 2*u/(1+u*u)
    k = 4*c*s
    assert 0 < k*k < 1
    a,b = c-k*s,s-k*c
    assert a*a+b*b == 1
    for i in range(-5,6):
        for j in range(-5,6):
            x,y = F(i,5), F(j,5)
            if x*x+y*y > 1:
                continue
            total = F(0)
            for _ in range(4):
                p = a*x+b*y
                q = (-x+k*y)*c+(-y+k*x)*s
                assert p+q == 0
                dp,dq = -b*x+a*y,(s+k*c)*x+(-c-k*s)*y
                assert dp**2+dq**2 >= (k*(c**2-s**2))**2*(x*x+y*y)
                total += p + F(1,32)*((1+2*k*k)*dp**2-dq**2)
                x,y = y,-x
            assert total == 0
            count += 1
print(f"Polynomial transfer passes {count} rational four-turn checks at epsilon = 1/2.")
print("Arithmetic checks complete. Lean type checking is a separate step.")
