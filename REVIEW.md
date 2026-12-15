# Proof checks

This is an internal mathematical check, not external peer review.

- **Order of the product.** The observable row begins as $(1,0,1,0)$. Right multiplication by $A$ gives $(0,ax,az,0)$ and right multiplication by $B$ gives $(ax,by,az,0)$. In particular the second coordinates for $AB$ and $BA$ are $ab$ and $a^2$, respectively. The projection never moves to the right of the word product.
- **Pressure lower and upper bounds.** For every length, the single word $AB^{n-1}$ contributes at rate $b^s$. Precisely $n$ words of length $n$ contain one $A$. All others have norm at most $a^n$. The surviving third entry gives a uniform lower bound of $a^n/\sqrt2$ on all word norms.
- **Stationary side.** For an invariant probability, the events of having a last $A$ at time $k$ are disjoint with the same mass, hence have mass zero. This does not assume ergodicity. The small-cylinder bound and Borel–Cantelli give the upper bound on normalized information; Shannon–McMillan–Breiman supplies existence almost surely. The fair Bernoulli measure attains equality in the stationary expression. The same upper bound excludes equality even if one takes a limsup.
- **No zero or endpoint artifact.** Every projected word has rank one and positive weight. The inequality is strict on $1/2<s\le1$ and thus includes interior parameters. With no projection, the stationary point mass on $B^\infty$ attains the ordinary pressure at $s=1$.
- **Geometric realization.** The first-level third-coordinate intervals are disjoint. The specific points in the attractor exhibit a full affine hull. Neither the example nor the verification asserts minimal dimension.
- **Boundary of formalization.** The kernel-checked $s=1$ argument suffices for the strict inequality once the projected norm is identified. It uses the weaker stationary upper bound $\log(3/16)$; the exact stationary value and the full parameter interval are in the manuscript.
