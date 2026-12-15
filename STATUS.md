# Verification scope

## Lean

The source is organized into five modules in namespace `SingularPressure`. The [probe file](lean/Probe.lean) and [recorded output](lean/Probe.log) cover the following declarations, without any axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

| Declaration | Verified statement |
| --- | --- |
| `projected_product` | The literal projected matrix product has the stated rank-one outer-product representation. |
| `partition_formula` | The coordinate-sum partition over binary continuations has the exact closed form. |
| `recurrence` | Almost surely, each occurrence of the letter represented by `true` in a stationary stream is followed by another such occurrence. |
| `ae_cylinderBound` | Cylinder masses are eventually at least $(1/3)^n$ almost surely. |
| `projected_pressure` | The normalized log partition with the Euclidean row weight converges to $\log(1/4)$. |
| `variational_counterexample` | For each invariant finite measure an eventual almost-sure upper bound on the normalized log quotient tends to $\log(3/16)$, strictly below $\log(1/4)$. |

The [toolchain](lean/lean-toolchain) is Lean 4.33.1; the [manifest](lean/lake-manifest.json) pins Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The accepted source files are [SPRows.lean](lean/SPRows.lean), [SPProduct.lean](lean/SPProduct.lean), [SPMeasures.lean](lean/SPMeasures.lean), [SPPressure.lean](lean/SPPressure.lean) and [SingularPressure.lean](lean/SingularPressure.lean).

The [paper](paper/main.pdf) identifies the Euclidean row weight with the single singular value, computes the exact stationary expression $\log(1/8)$ at $s=1$, extends both formulae to $0<s\le1$, and gives the affine realization. These arguments are not claimed as Lean theorems.

## Exact finite tests

The [standard-library script](verification/verify.py) checks 2,047 products through word length ten. It also checks rank, contraction, separation and affine-hull identities and selected length-128 patterns. See the [replay log](verification/verify.log). The finite tests do not prove the asymptotic assertions.
