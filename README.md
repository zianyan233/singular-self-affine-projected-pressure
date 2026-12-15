# A transient switch in projected singular-value pressure

Independent counterexample to extending the projected-pressure variational
formula in Morris and Sert, *Inventiones mathematicae* (2026),
[Theorem 1(b), equation (2.5)](https://doi.org/10.1007/s00222-026-01439-z),
to arbitrary singular affine systems. The open extension is explicitly
raised in Contextual Remark 3 after Theorem 1.

Two rank-three strict contractions of `R^4` and a rank-one orthogonal
projection have pressure `−log 4` at `s = 1`; the supremum over stationary
measures is `−log 8`. All projected word weights are positive, and the gap
persists for every `1/2 < s ≤ 1`. This does not refute the invertible theorem
or rule out a different variational principle for singular systems.

## Artifacts

- [Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex)
- [Locked source and question](TARGET.md) · [complete proof](PROOF.md) · [adversarial review](REVIEW.md)
- [Lean 4 formalization](lean/SingularPressure.lean) · [Lean build and axiom audit](lean/build.log)
- [Exact replay](verification/verify.py) · [replay log](verify.log)

Lean formalizes the literal projected-product calculation, the Euclidean
word pressure at `s = 1`, and a strict almost-sure bound under every
stationary finite measure using recurrence and cylinder counting. The
elementary rank-one norm identification, exact variational value, and
full interval of parameters are also proved in the written paper.
The separate rational replay verifies the matrix and Gram identities on
all 2,047 words of length at most ten.

## Reproduce

```sh
python3 verification/verify.py
cd lean
lake exe cache get   # optional on a fresh checkout with no Mathlib cache
./build.sh
```

To rebuild the PDF, run `pdflatex main.tex` twice in `paper/`.
See [CITATION.cff](CITATION.cff) and [LICENSE](LICENSE).
