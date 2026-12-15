# A transient switch obstructs the projected-pressure variational formula

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25226059.svg)](https://doi.org/10.5281/zenodo.25226059)

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · Independent research preprint · 15 December 2026

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Source question](TARGET.md) · [Proof checks](REVIEW.md) · [Formal scope](STATUS.md)

## Problem Source

Ian D. Morris and Cagri Sert, [*Projections of self-affine fractals*](https://doi.org/10.1007/s00222-026-01439-z), *Inventiones mathematicae* (2026). In [§2, Contextual Remark 3, PDF p. 13](https://wrap.warwick.ac.uk/id/eprint/202458/1/Morris_et_al-2026-Inventiones_mathematicae.pdf#page=13), they ask about extending Theorem 1 to non-invertible affine iterated function systems. The counterexample concerns [Theorem 1(b), equation (2.5), PDF p. 11](https://wrap.warwick.ac.uk/id/eprint/202458/1/Morris_et_al-2026-Inventiones_mathematicae.pdf#page=11).

## Result

Two singular rank-three strict contractions in $\mathbb R^4$ and a rank-one orthogonal projection give a strict gap between the pressure of projected finite words and the original shift-invariant variational expression for every $1/2<s\le1$. At $s=1$ these two values are $-\log 4$ and $-\log 8$, respectively. All projected word weights are positive, and the maps admit an affine realization with strong separation and full affine hull.

One switch produces words that contribute at the higher exponential rate. Almost every sequence under any invariant probability either never switches or switches again, which loses that contribution. The example rules out keeping the published equality unchanged for all singular systems. It does not refute the invertible theorem, rule out reformulations, or claim a minimal example.

## Verification

[Lean modules](STATUS.md#lean) · [Axiom probes](lean/Probe.lean) · [Exact Lean output](lean/Probe.log) · [Python checks](verification/verify.py) · [Replay log](verification/verify.log)

Lean 4.33.1 checks the projected matrix product, a finite partition formula, recurrence and a cylinder bound, the $s=1$ pressure limit, and the strict almost-sure upper bound using $\log(3/16)$ rather than the exact stationary value $\log(1/8)$. All six axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The rank-one norm identification, exact stationary value, general $s$ and affine realization are paper arguments. The Python verifier uses exact arithmetic to check 2,047 products and additional finite identities.

Run from the repository root with Python 3.10+, Elan and the dependencies pinned under `lean/`:

```sh
sha256sum -c SHA256SUMS
python3 -I -B verification/verify.py | diff -u verification/verify.log -
cd lean
sh verify.sh
```

A fresh checkout may need the matching Mathlib cache (`lake exe cache get` from `lean/`). The Python checks supplement the proofs. To regenerate the paper, run `pdflatex -no-shell-escape -halt-on-error main.tex` twice in `paper/`.

## Provenance

AI assisted the research, writing, formalization and checking. This preprint has not undergone external peer review. The journal named above published the source question, not this preprint. See [citation metadata](CITATION.cff) and the [original license](LICENSE).
