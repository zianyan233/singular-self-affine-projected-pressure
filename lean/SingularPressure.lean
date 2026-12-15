module

public import SPProduct
public import SPMeasures
public import SPPressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option autoImplicit false

public section

open Filter Function Set MeasureTheory
open scoped ENNReal Topology

namespace SingularPressure

/-- Even almost-sure upper limits under stationary measures are strictly
below the exponential rate of the word partition. -/
theorem variational_counterexample :
    Tendsto (fun n : ℕ => Real.log (euclidPartition n start) / (n : ℝ))
      atTop (𝓝 (Real.log b)) ∧
    Real.log (3*a) < Real.log b ∧
    ∀ (μ : Measure Stream) [IsFiniteMeasure μ], MeasurePreserving shift μ μ →
      ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
        Real.log (projectedNorm (row x n) / (μ (cylinder n (initial n x))).toReal) / (n : ℝ) ≤
          Real.log 2 / (n : ℝ) + Real.log (3*a) := by
  refine ⟨projected_pressure, Real.log_lt_log (by positivity [a_pos]) (by norm_num [a, b]), ?_⟩
  intro μ _ hμ
  filter_upwards [ae_cylinderBound μ, ae_row_bound μ hμ, ae_quotientBound μ hμ]
    with x hcy hrow hbound
  filter_upwards [hcy, hrow, hbound, eventually_gt_atTop (0 : ℕ)] with n hc hr hb hn
  rw [← log_power_over (3*a) 2 (by positivity [a_pos]) (by norm_num) n hn]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hm : 0 < (μ (cylinder n (initial n x))).toReal :=
    lt_of_lt_of_le (by positivity) hc
  have hw : 0 < projectedNorm (row x n) := by
    have h := (projectedNorm_bounds (row x n) (row_nonneg x n)).1
    linarith [pow_pos a_pos n, hr.1]
  apply Real.log_le_log (div_pos hw hm)
  exact (div_le_div_of_nonneg_right (projectedNorm_bounds (row x n) (row_nonneg x n)).2 hm.le).trans hb

end SingularPressure
