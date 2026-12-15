module

public import SPRows
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option autoImplicit false

public section

open Filter

namespace SingularPressure

open scoped Topology

theorem log_power_over (r c : ℝ) (hr : 0 < r) (hc : 0 < c) (n : ℕ) (hn : 0 < n) :
    Real.log (c*r^n) / (n : ℝ) = Real.log c / (n : ℝ) + Real.log r := by
  rw [Real.log_mul hc.ne' (pow_pos hr n).ne', Real.log_pow, add_div]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [mul_comm (n : ℝ), mul_div_cancel_right₀ _ hn']

theorem log_constant_limit (c r : ℝ) :
    Tendsto (fun n : ℕ => Real.log c / (n : ℝ) + Real.log r) atTop (𝓝 (Real.log r)) := by
  simpa only [zero_add] using (tendsto_const_div_atTop_nhds_zero_nat (Real.log c)).add_const (Real.log r)

theorem projected_pressure :
    Tendsto (fun n : ℕ => Real.log (euclidPartition n start) / (n : ℝ))
      atTop (𝓝 (Real.log b)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (log_constant_limit (1/9) b) (log_constant_limit 2 b) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [← log_power_over b (1/9) b_pos (by norm_num) n hn]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.log_le_log (by positivity [b_pos])
    linarith [(partition_bounds n).1, (euclidPartition_bounds n start start_nonneg).1]
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [← log_power_over b 2 b_pos (by norm_num) n hn]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hh : 0 < euclidPartition n start := by
      have h := (partition_bounds n).1
      have h' := (euclidPartition_bounds n start start_nonneg).1
      linarith [pow_pos b_pos n]
    apply Real.log_le_log hh
    linarith [(partition_bounds n).2, (euclidPartition_bounds n start start_nonneg).2]

end SingularPressure
