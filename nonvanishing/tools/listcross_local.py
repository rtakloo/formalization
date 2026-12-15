"""Symbolic check of the local Euler factors of §20.3 (TeX 3769–3800).

Run with: python3 -I tools/listcross_local.py   (needs sympy)

1. The matrix before inversion, [[1,(1+b)/p],[(1+b)/p,(pb+2b+1)/p^2]], transformed by
   A = [[1,-2/p],[0,1]] on both indices, with each exponent-one entry multiplied by
   -p/(p-1), gives F(p,1) = (1-b)/(p-1) and F(p,p) = ((p-2)b+1)/(p-1)^2.
2. With x = p^{-s}, y = p^{-v} and E = 1 + F(p,1)(x+y) + F(p,p)xy, the local factor
   G_p = E(1-x/p)(1-y/p)(1-bxy/p)/((1-bx/p)(1-by/p)) satisfies
   G_p - 1 = num/(p^3 (p-1)^2 (1-bx/p)(1-by/p)), where num has degree 3 in p.
   Hence |G_p - 1| <= 4 S/(p-1)^2 for |x|,|y|,|b| <= 1, with S printed below.
   This is the "cancellation of terms of order 1/p" claimed in the manuscript.
"""
import sympy as sp

p, b, x, y = sp.symbols('p b x y')
N = sp.Matrix([[1, (1 + b) / p], [(1 + b) / p, (p * b + 2 * b + 1) / p**2]])
A = sp.Matrix([[1, -2 / p], [0, 1]])
M = A.T * N * A
F1 = sp.simplify(M[0, 1] * (-p / (p - 1)))
F2 = sp.simplify(M[1, 1] * (p / (p - 1))**2)
assert sp.simplify(F1 - (1 - b) / (p - 1)) == 0
assert sp.simplify(F2 - ((p - 2) * b + 1) / (p - 1)**2) == 0
E = 1 + F1 * (x + y) + F2 * x * y
lhs = E * (1 - x / p) * (1 - y / p) * (1 - b * x * y / p) - (1 - b * x / p) * (1 - b * y / p)
num, den = sp.fraction(sp.factor(sp.together(lhs)))
assert sp.simplify(den / (p**3 * (p - 1)**2)) in (1, -1)
P = sp.Poly(sp.expand(num), p, b, x, y)
assert P.degree(p) == 3
S = sum(abs(c) for c in P.coeffs())
print("F(p,1) =", F1, " F(p,p) =", F2)
print("numerator degree in p:", P.degree(p), " terms:", len(P.coeffs()), " sum |coeff| =", S)
print("bound: |G_p - 1| <= 4*S/(p-1)^2 =", 4 * S, "/(p-1)^2 for |x|,|y|,|b| <= 1")
