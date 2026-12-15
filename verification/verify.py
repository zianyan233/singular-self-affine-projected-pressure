#!/usr/bin/env python3
"""Independent rational replay: literal 4-by-4 products, not the Lean recurrence."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit("Assertions are required; rerun without Python optimization.")

a, b = F(1, 16), F(1, 4)
e = tuple(tuple(F(i == j) for j in range(4)) for i in range(4))
z = (F(0),) * 4
u = (F(1), F(0), F(1), F(0))
q = tuple(tuple(x*y/2 for y in u) for x in u)
A = (tuple(a*v for v in e[1]), z, tuple(a*v for v in e[2]), tuple(a*v for v in e[3]))
B = (tuple(a*v for v in e[0]), tuple(b*v for v in e[1]), tuple(a*v for v in e[2]), z)

def tr(M):
    return tuple(zip(*M))

def dot(x, y):
    return sum((v*w for v, w in zip(x, y)), F(0))

def mul(M, N):
    return tuple(tuple(dot(r, c) for c in tr(N)) for r in M)

def scale(M, c):
    return tuple(tuple(c*x for x in r) for r in M)

def rank(rows):
    R = [list(r) for r in rows]
    k = 0
    for j in range(len(R[0])):
        i = next((i for i in range(k, len(R)) if R[i][j]), None)
        if i is None:
            continue
        R[k], R[i] = R[i], R[k]
        row = [x/R[k][j] for x in R[k]]
        for i in range(k + 1, len(R)):
            R[i] = [x-R[i][j]*y for x, y in zip(R[i], row)]
        k += 1
    return k

assert q == tr(q) and mul(q, q) == q and rank(q) == 1
for M, r in ((A, a), (B, b)):
    assert rank(M) == 3
    gram = mul(tr(M), M)
    assert all(gram[i][j] == 0 for i in range(4) for j in range(4) if i != j)
    assert max(gram[i][i] for i in range(4)) == r*r < F(1, 4)
t = (F(0), F(1), F(1), F(1))
bt = tuple(dot(r, t) for r in B)
b2t = tuple(dot(r, bt) for r in B)
at = tuple(dot(r, t) for r in A)
assert rank((t, bt, b2t, at)) == 4
assert a/(1-a) < 1
print("rank(Q)=1; rank(A)=rank(B)=3; norms a,b<1/2")
print("explicit affine example has full affine hull and separated first-level pieces")
count = 0
for n in range(11):
    total = F(0)
    surviving_switches = 0
    for word in product("AB", repeat=n):
        P = e
        for char in word:
            P = mul(P, A if char == "A" else B)
        R = mul(q, P)
        w = tuple(dot(u, c) for c in tr(P))
        gram = mul(R, tr(R))
        l1 = sum(w)
        sigma_sq = dot(w, w)/2
        assert gram == scale(q, sigma_sq)
        assert 0 < l1*l1/6 <= sigma_sq <= l1*l1/2
        if word.count("A") == 0:
            assert sigma_sq == a**(2*n)
        elif word.count("A") == 1:
            j = word.index("A")
            assert sigma_sq == (a**(2*n) + (a**(j+1)*b**(n-j-1))**2)/2
            surviving_switches += 1
        else:
            assert sigma_sq == a**(2*n)/2
        total += l1
        count += 1
    assert surviving_switches == n
    expected = (2*a**n + b**n)/3 + (2*a)**n
    assert total == expected
    assert b**n/3 <= total <= 2*b**n
    print(f"n={n:2} words={2**n:4} one-switch={n:2} exact L1 partition={total}")
assert count == 2047
assert b/(2*a) == 2
print(f"PASS: {count} literal products; rate ratio b/(2a)={b/(2*a)}")

def word_matrix(word):
    out = e
    for letter in word:
        out = mul(out, A if letter == "A" else B)
    return out

def projected_sigma_sq(word):
    R = mul(q, word_matrix(word))
    gram = mul(R, tr(R))
    return sum(gram[i][i] for i in range(4))

n = 128
one_switch = "A" + "B"*(n-1)
periodic = "AB"*(n//2)
assert projected_sigma_sq("B"*n) == a**(2*n)
assert projected_sigma_sq(periodic) == a**(2*n)/2
assert projected_sigma_sq(one_switch) > (a/b)**2 * b**(2*n)/2
assert projected_sigma_sq(one_switch) > 2**(2*n) * projected_sigma_sq(periodic)
# Under the fair Bernoulli measure, the periodic-prefix and no-switch
# ratios have exactly the same exponent, with a constant factor in norm².
assert projected_sigma_sq(periodic) / F(1, 2)**(2*n) == (2*a)**(2*n)/2
assert projected_sigma_sq("B"*n) / F(1, 2)**(2*n) == (2*a)**(2*n)
print("PASS: 128-letter transient, recurring-switch, and no-switch controls")
