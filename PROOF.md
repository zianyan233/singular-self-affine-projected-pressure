# A transient switch in projected singular-value pressure

Let (E_{ij}) be the matrix unit (e_i e_j^{mathsf T}) on (mathbb R^4).
Put (a=1/16), (b=1/4), and define
[
 A=a(E_{12}+E_{33}+E_{44}),qquad
 B=a E_{11}+b E_{22}+a E_{33},qquad
 Q=	frac12 uu^{mathsf T},quad u=e_1+e_3.
]
Both matrices have rank three and operator norm at most (1/4<1/2).
(Q) is the orthogonal projection onto (mathbb R u). For a word (w),
write (M_w=M_{w_1}cdots M_{w_n}) in the source's order, with (Q) on the
left. Write (v_w=u^{mathsf T}M_w). Since (QM_w=uv_w/2) has rank one,
(sigma_1(QM_w)=|v_w|_2/sqrt2). In particular for (sin(0,1]) its
singular-value weight is (igl(|v_w|_2/sqrt2igr)^s).

## 1. Cylinder mechanics

Exactly three forms are possible:
[
 v_w=egin{cases}
 (a^n,0,a^n,0), &w=B^n,\
 (0,a^{j+1}b^{n-j-1},a^n,0), & w=B^jAB^{n-j-1},\
 (0,0,a^n,0), & w	ext{ contains at least two occurrences of }A .
 end{cases}
]
Indeed on row vectors with last coordinate zero, right multiplication by
(A) sends ((x,y,z,0)) to ((0,ax,az,0)), and (B) sends it to
((ax,by,az,0)). The first switch creates the expanding-relative-to-(a)
second coordinate and the second removes it permanently. The third
coordinate is never removed. Thus no term in the relevant partition sum
or variational numerator is zero.

## 2. Finite pressure and its exact value

For (nge1), write (Z_n(s)=sum_{|w|=n}arphi^s(QM_w)).
Every one of the (2^n) words contributes at least ((a^n/sqrt2)^s).
The single word (AB^{n-1}) also gives a lower bound
((a/(bsqrt2))^s b^{sn}).
The at most (n) words with exactly one (A) contribute at most (b^{sn})
each by submultiplicativity of the operator norm; all other words
contribute at most (a^{sn}). Hence
[
 max{2^{-s/2}(2a^s)^n,(a/(bsqrt2))^s(b^s)^n}
  le Z_n(s) le (2a^s)^n+n(b^s)^n.
]
Consequently (P_Q(s)=max{log 2+slog a,slog b}).
An independent exact count at (s=1), using the coordinate sum rather than
the Euclidean norm, gives
(sum_w|v_w|_1=(2a^n+b^n)/3+(2a)^n).
The summed coordinate norm can substitute in the pressure only up to
bounded factors: (|v_w|_1/sqrt6le sigma_1(QM_w)le|v_w|_1/sqrt2).

## 3. The stationary variational value

Let (mu) be **any** shift-invariant probability measure, not necessarily
ergodic. The set (L) of sequences with (A) at position 0 and no later
(A) is measurable. Its inverse images (sigma^{-j}L) for (jge0)
are disjoint and all have mass (mu(L)), so all have measure zero. Their
union is precisely the sequences with a nonzero finite number of (A)'s.
Consequently for (mu)-almost every sequence the formulas in §1 imply
that (	frac1nlogarphi^s(QM_{x|n})	o slog a).

For completeness, without appealing to the entropy theorem for the upper
bound: for any (c>2), the union of length-(n) cylinders with mass less
than (c^{-n}) has mass at most ((2/c)^n). By Borel–Cantelli and a
countable sequence (cdownarrow2), the entropy term
(-n^{-1}logmu([x|n])) has (limsuplelog2) almost everywhere.
The standard finite-alphabet Shannon–McMillan–Breiman theorem for stationary
measures ensures its a.e. limit exists (the upper bound just proved also
applies directly to the limsup). The fair Bernoulli probability is
shift invariant and assigns mass (2^{-n}) to every cylinder, so it
attains the bound almost surely.

The right side of Morris–Sert (2.5) is therefore exactly
(log 2+slog a), even if one replaces its limit by a limsup.
For (1/2<sle 1), the left side is (slog b), which is strictly larger.
At (s=1) the sides are (-log 4) and (-log 8), respectively.
For (s=3/4) the gap is (	frac12log2), strictly inside the parameter
interval. This disproves the unchanged general singular-system extension,
not the original invertible theorem.

## 4. Affine and projection controls

Take (T_A(v)=Av+t), (T_B(v)=Bv), (t=(0,1,1,1)^{mathsf T}).
The third coordinate of the compact attractor belongs to
([0,1/(1-a)]); the first-level images have third coordinates in disjoint
intervals ([1,1+a/(1-a)]) and ([0,a/(1-a)]). Its affine hull is full:
it contains (0,t,Bt,B^2t,T_A(t)). The differences (t,Bt,B^2t) span
the last three coordinates, and (T_A(t)-t=At) has first coordinate (a).
Thus reducibility of the cocycle does not force the affine set into a
proper affine subspace.

For comparison, remove the projection. The four-dimensional word norm
is at most (a^n) for any word with at least two (A)'s, and at most (b^n)
otherwise (there are only (n+1) exceptions). (B^n) has norm exactly
(b^n) and every word maintains at least (a^n) on (e_3). The ordinary
pressure at (s=1) is again (log b), but the stationary point mass at
(B^infty) now attains it. The obstruction is to the *projected*
variational formula, not the ordinary formula for singular matrices.
