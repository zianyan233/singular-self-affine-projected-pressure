# Adversarial review

## Target fidelity

The source is the version-of-record Contextual Remark 3 following
Theorem 1, and the disputed statement is the variational equality (2.5).
The paper excludes this example because its generators are singular.
The submitted answer is negative to extending the complete theorem
with its original pressure and invariant-measure formula. It neither
claims a mistake in the published theorem nor excludes a reformulated
variational principle. Reference [62, Proposition 4] in the source is an
ordinary equilibrium-state mixing example, distinct from a gap in (2.5).

## Attempts to falsify the result

1. **Left versus right projection.** Tested literal multiplication in the
   printed order. For (BA) the second coordinate is (a^2); for (AB)
   it is (ab). Reversing the order or moving (Q) is not implicit in
   the proof or verifier.
2. **Pressure from rare words.** The lower bound is the explicit single
   word (AB^{n-1}), at every length, not an unjustified interchange of
   limits. A separate coordinate-sum transfer recursion has eigenvalues
   (a,b,2a), and its partition function lies between fixed multiples of
   the Euclidean partition at (s=1). The branch at (b) is reachable
   once from the initial row but not recurrent for any stationary measure
   on symbol sequences that uses (A).
3. **Nonergodic measures and essential suprema.** The disjoint last-(A)
   argument does not use ergodicity and excludes *all* sequences with a
   positive finite number of switches up to a null set for every
   invariant measure individually. The counting/entropy bound is
   measure-by-measure, so taking an essential supremum before the
   supremum over measures does not recover the missing branch.
4. **Rank and zero conventions.** Both generators have rank three, the
   orthogonal projection has rank one, every projected product has rank
   one, and every pressure contribution is strictly positive. The
   formula fails on the whole interval (1/2<sle1), including an
   interior point. It is not caused by (s=0), an endpoint convention,
   or (log0).
5. **Collapse in physical space.** The explicit affine example has full
   affine hull and strong separation. The effect is also absent at
   (Q=I): the ordinary pressure can be witnessed by the stationary
   point mass at (B^infty). The (mathbb R^4) example does not assert
   that dimension four is minimal.
6. **Limit existence.** The word estimates give a true pressure limit.
   The stationary side has a limit almost surely by finite-alphabet
   Shannon–McMillan–Breiman and the row calculation. Moreover its
   limsup is already too small, independently of that theorem.

## Verification scope

The unbounded proof is in PROOF.md. The exact verifier uses Fraction
matrices, including the squared singular values through a rank-one Gram
identity, exhaustive word checks through length ten, contraction and
affine-hull checks. Exhaustion is not used to prove the infinite claim.
Lean checks the literal projected-product identity, Euclidean word
pressure at s = 1, and an almost-sure upper bound on the normalized
log quotient for every stationary finite measure. That bound is
log(3/16) < log(1/4), enough for the counterexample without sharpening
the cylinder threshold. The paper proves the exact log(1/8) value and
the full parameter range of the gap.
