module

public import SPRows
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

open Filter Function Set MeasureTheory
open scoped ENNReal

namespace SingularPressure

theorem recurrence (μ : Measure Stream) [IsFiniteMeasure μ]
    (hμ : MeasurePreserving shift μ μ) :
    ∀ᵐ x ∂μ, ∀ i, x i = true → ∃ j > i, x j = true := by
  let events : Set Stream := {x | x 0 = true}
  have hm : MeasurableSet events := by
    change MeasurableSet ((fun x : Stream => x 0) ⁻¹' ({true} : Set Bool))
    exact (measurable_pi_apply 0) (measurableSet_singleton true)
  filter_upwards [hμ.conservative.ae_forall_image_mem_imp_frequently_image_mem hm.nullMeasurableSet]
    with x hx i hi
  have hfirst : shift^[i] x ∈ events := by simpa [events, shift_apply_iterate] using hi
  obtain ⟨j, hji, hj⟩ := frequently_atTop.1 (hx i hfirst) (i+1)
  exact ⟨j, by omega, by simpa [events, shift_apply_iterate] using hj⟩

theorem ae_row_bound (μ : Measure Stream) [IsFiniteMeasure μ]
    (hμ : MeasurePreserving shift μ μ) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, a^n ≤ weight (row x n) ∧ weight (row x n) ≤ 2*a^n := by
  filter_upwards [recurrence μ hμ] with x hx
  by_cases h : ∃ i, x i = true
  · obtain ⟨i, hi⟩ := h
    obtain ⟨j, hij, hj⟩ := hx i hi
    filter_upwards [eventually_gt_atTop j] with n hn
    have htwo := switches_two hi hj hij hn
    obtain ⟨hz, _, hx0, hy0⟩ := row_invariants x n
    simp only [weight, hz, hx0 (by omega), hy0 htwo, zero_add, le_refl, true_and]
    nlinarith [pow_nonneg a_pos.le n]
  · have hzero (n : ℕ) : switches x n = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have hh : x n = false := Bool.eq_false_iff.2 (fun he => h ⟨n, he⟩)
        simp [switches, ih, hh]
    exact Eventually.of_forall (fun n => by
      obtain ⟨hz, h0, _, _⟩ := row_invariants x n
      obtain ⟨hx0, hy0⟩ := h0 (hzero n)
      simp only [weight, hz, hx0, hy0, add_zero]
      constructor <;> nlinarith [pow_nonneg a_pos.le n])


def initial (n : ℕ) (x : Stream) : Fin n → Bool := fun i => x i

def cylinder (n : ℕ) (v : Fin n → Bool) : Set Stream :=
  {x | initial n x = v}

theorem badCylindersBound (μ : Measure Stream) (n : ℕ) :
    μ {x | μ (cylinder n (initial n x)) < (1/3 : ℝ≥0∞)^n} ≤ (2/3 : ℝ≥0∞)^n := by
  classical
  let C : (Fin n → Bool) → Set Stream := fun v =>
    if μ (cylinder n v) < (1/3 : ℝ≥0∞)^n then cylinder n v else ∅
  have hc : {x | μ (cylinder n (initial n x)) < (1/3 : ℝ≥0∞)^n} = ⋃ v, C v := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hx
      refine ⟨initial n x, ?_⟩
      dsimp only [C]
      rw [if_pos hx]
      rfl
    · rintro ⟨v, hv⟩
      by_cases h : μ (cylinder n v) < (1/3 : ℝ≥0∞)^n
      · dsimp only [C] at hv
        rw [if_pos h] at hv
        change initial n x = v at hv
        rwa [hv]
      · dsimp only [C] at hv
        rw [if_neg h] at hv
        exact False.elim hv
  rw [hc]
  refine (measure_iUnion_le C).trans ?_
  rw [tsum_fintype]
  calc
    ∑ v, μ (C v) ≤ ∑ _v : Fin n → Bool, (1/3 : ℝ≥0∞)^n := by
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases h : μ (cylinder n v) < (1/3 : ℝ≥0∞)^n
      · dsimp only [C]
        rw [if_pos h]
        exact h.le
      · dsimp only [C]
        rw [if_neg h, measure_empty]
        exact zero_le
    _ = (2/3 : ℝ≥0∞)^n := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
      congr 1
      simp only [div_eq_mul_inv, one_mul]

theorem ae_cylinderBound (μ : Measure Stream) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, (1/3 : ℝ)^n ≤ (μ (cylinder n (initial n x))).toReal := by
  let P : ℕ → Stream → Prop := fun n x => μ (cylinder n (initial n x)) < (1/3 : ℝ≥0∞)^n
  have hsum : (∑' n, μ {x | P n x}) ≠ ∞ := by
    have hg : (∑' n : ℕ, (2/3 : ℝ≥0∞)^n) ≠ ∞ := by
      rw [ENNReal.tsum_geometric]
      apply ENNReal.inv_ne_top.2
      apply ne_of_gt
      apply tsub_pos_of_lt
      rw [ENNReal.div_lt_iff (by simp) (by simp), one_mul]
      norm_num
    exact ne_top_of_le_ne_top hg (ENNReal.tsum_le_tsum (badCylindersBound μ))
  have hn := measure_eq_zero_iff_ae_notMem.1 (measure_setOfPred_frequently_eq_zero hsum)
  filter_upwards [hn] with x hx
  change ¬ (∃ᶠ n in atTop, P n x) at hx
  have hh : ∀ᶠ n in atTop, ¬ P n x := by simpa only [Filter.Frequently, not_not] using hx
  filter_upwards [hh] with n hn
  have hm : (1/3 : ℝ≥0∞) ^ n ≤ μ (cylinder n (initial n x)) := le_of_not_gt hn
  have he := ENNReal.toReal_mono (measure_ne_top μ _) hm
  simpa [ENNReal.toReal_pow, ENNReal.toReal_div] using he

theorem ae_quotientBound (μ : Measure Stream) [IsFiniteMeasure μ]
    (hμ : MeasurePreserving shift μ μ) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      weight (row x n) / (μ (cylinder n (initial n x))).toReal ≤ 2*(3*a)^n := by
  filter_upwards [ae_row_bound μ hμ, ae_cylinderBound μ] with x hx hc
  filter_upwards [hx, hc] with n hv hcy
  have hpos : 0 < (μ (cylinder n (initial n x))).toReal :=
    lt_of_lt_of_le (by positivity) hcy
  apply (div_le_iff₀ hpos).2
  calc weight (row x n) ≤ 2*a^n := hv.2
    _ = (2 * (3*a)^n) * (1/3 : ℝ)^n := by
      rw [mul_assoc, ← mul_pow]
      congr 2
      ring
    _ ≤ 2*(3*a)^n * (μ (cylinder n (initial n x))).toReal :=
      mul_le_mul_of_nonneg_left hcy (by positivity [a_pos])

end SingularPressure
