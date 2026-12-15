STATUS: SOLVED

Negative answer to extending Morris–Sert Theorem 1 with its original
variational formula (2.5) to arbitrary singular contracting affine systems.
At s = 1 the true projected pressure is −log 4 and the stationary
variational value is −log 8. The gap persists for 1/2 < s ≤ 1, even with
strictly positive projected word weights and a separated affine realization
of full affine hull.

- Source and scope: [TARGET.md](TARGET.md).
- Complete counterexample: [proof](PROOF.md), [paper](paper/main.pdf),
  [adversarial review](REVIEW.md).
- Lean 4/Mathlib: [build and axiom audit](lean/build.log). The s = 1
  separation is formalized using the Euclidean rank-one weight.
- Exact replay: [verifier](verification/verify.py) and [log](verify.log);
  2,047 literal products plus 128-letter controls.
- Local package only; no push, repository creation, or email.
