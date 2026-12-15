module

public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Reflection
public import Mathlib.Tactic

public section

open Filter Function Set MeasureTheory
open scoped ENNReal

namespace SingularPressure

abbrev Stream := ℕ → Bool

noncomputable def a : ℝ := 1 / 16
noncomputable def b : ℝ := 1 / 4

theorem a_pos : 0 < a := by norm_num [a]
theorem b_pos : 0 < b := by norm_num [b]

structure Row where
  x : ℝ
  y : ℝ
  z : ℝ

/-- Right multiplication on the first three coordinates of the observed row. -/
noncomputable def step (v : Row) (switch : Bool) : Row :=
  if switch then ⟨0, a * v.x, a * v.z⟩ else ⟨a * v.x, b * v.y, a * v.z⟩

def start : Row := ⟨1, 0, 1⟩
noncomputable def weight (v : Row) : ℝ := v.x + v.y + v.z

/-- Sum of terminal weights over every length-n binary continuation. -/
noncomputable def partition : ℕ → Row → ℝ
  | 0, v => weight v
  | n + 1, v => partition n (step v false) + partition n (step v true)

theorem partition_formula (n : ℕ) (v : Row) :
    partition n v = ((2 * a ^ n + b ^ n) / 3) * v.x + b ^ n * v.y + (2*a) ^ n * v.z := by
  induction n generalizing v with
  | zero => norm_num [partition, weight]
  | succ n ih =>
    simp only [partition, ih, step, Bool.false_eq_true, ite_false, ite_true, pow_succ]
    have hb : b = 4*a := by norm_num [a, b]
    rw [hb]
    ring

theorem partition_bounds (n : ℕ) :
    b^n / 3 ≤ partition n start ∧ partition n start ≤ 2 * b^n := by
  rw [partition_formula]
  have h1 : a^n ≤ b^n := pow_le_pow_left₀ a_pos.le (by norm_num [a, b]) _
  have h2 : (2*a)^n ≤ b^n :=
    pow_le_pow_left₀ (by positivity [a_pos]) (by norm_num [a, b]) _
  have h3 : 0 ≤ (2*a)^n := by positivity [a_pos]
  simp only [start, mul_one, mul_zero, add_zero]
  constructor <;> nlinarith [pow_nonneg a_pos.le n]

def switches (x : Stream) : ℕ → ℕ
  | 0 => 0
  | n + 1 => switches x n + if x n then 1 else 0

noncomputable def row (x : Stream) : ℕ → Row
  | 0 => start
  | n + 1 => step (row x n) (x n)

theorem row_invariants (x : Stream) (n : ℕ) :
    (row x n).z = a^n ∧
    (switches x n = 0 → (row x n).x = a^n ∧ (row x n).y = 0) ∧
    (0 < switches x n → (row x n).x = 0) ∧
    (2 ≤ switches x n → (row x n).y = 0) := by
  induction n with
  | zero => simp [row, start, switches]
  | succ n ih =>
    rcases ih with ⟨hz, h0, h1, h2⟩
    cases hx : x n
    · simp only [row, switches, hx, step, ite_false, Bool.false_eq_true, Nat.add_zero, pow_succ]
      refine ⟨by rw [hz, mul_comm], ?_, ?_, ?_⟩
      · intro h
        obtain ⟨hx', hy'⟩ := h0 h
        rw [hx', hy', mul_zero, mul_comm a]
        exact ⟨rfl, rfl⟩
      · intro h
        rw [h1 h, mul_zero]
      · intro h
        rw [h2 h, mul_zero]
    · simp only [row, switches, hx, step, ite_true, pow_succ]
      refine ⟨by rw [hz, mul_comm], by omega, by simp, ?_⟩
      intro h
      rw [h1 (by omega), mul_zero]

theorem switches_mono (x : Stream) : Monotone (switches x) :=
  monotone_nat_of_le_succ (fun n => by simp only [switches]; omega)

theorem switches_pos {x : Stream} {j n : ℕ} (h : x j = true) (hj : j < n) :
    0 < switches x n := by
  have hm := switches_mono x (show j + 1 ≤ n by omega)
  simp only [switches, h, ite_true] at hm
  omega

theorem switches_two {x : Stream} {i j n : ℕ}
    (hi : x i = true) (hj : x j = true) (hij : i < j) (hjn : j < n) :
    2 ≤ switches x n := by
  have hp := switches_pos hi hij
  have hm := switches_mono x (show j + 1 ≤ n by omega)
  simp only [switches, hj, ite_true] at hm
  omega

def shift (x : Stream) (i : ℕ) : Bool := x (i + 1)

theorem shift_apply_iterate (x : Stream) (k i : ℕ) : (shift^[k] x) i = x (i+k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simpa [shift, Nat.add_assoc, Nat.add_comm 1 k] using ih (i+1)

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
      rw [ite_eq_left hx]
      rfl
    · rintro ⟨v, hv⟩
      by_cases h : μ (cylinder n v) < (1/3 : ℝ≥0∞)^n
      · dsimp only [C] at hv
        rw [ite_eq_left h] at hv
        change initial n x = v at hv
        rwa [hv]
      · dsimp only [C] at hv
        rw [ite_eq_right h] at hv
        exact False.elim hv
  rw [hc]
  refine (measure_iUnion_le C).trans ?_
  rw [tsum_fintype]
  calc
    ∑ v, μ (C v) ≤ ∑ _v : Fin n → Bool, (1/3 : ℝ≥0∞)^n := by
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases h : μ (cylinder n v) < (1/3 : ℝ≥0∞)^n
      · dsimp only [C]
        rw [ite_eq_left h]
        exact h.le
      · dsimp only [C]
        rw [ite_eq_right h, measure_empty]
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
    exact ne_top_of_le_ne_top hg (tsum_le_tsum (badCylindersBound μ))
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


def nonnegRow (v : Row) : Prop := 0 ≤ v.x ∧ 0 ≤ v.y ∧ 0 ≤ v.z

theorem step_nonneg (v : Row) (hv : nonnegRow v) (i : Bool) : nonnegRow (step v i) := by
  rcases hv with ⟨hx, hy, hz⟩
  cases i
  · exact ⟨mul_nonneg a_pos.le hx, mul_nonneg b_pos.le hy, mul_nonneg a_pos.le hz⟩
  · exact ⟨le_refl _, mul_nonneg a_pos.le hx, mul_nonneg a_pos.le hz⟩

theorem start_nonneg : nonnegRow start := by norm_num [nonnegRow, start]

theorem row_nonneg (x : Stream) (n : ℕ) : nonnegRow (row x n) := by
  induction n with
  | zero => exact start_nonneg
  | succ n ih => exact step_nonneg _ ih _

/-- Exact unique singular value of the rank-one operator u vᵀ / 2. -/
noncomputable def projectedNorm (v : Row) : ℝ :=
  Real.sqrt ((v.x^2 + v.y^2 + v.z^2)/2)

theorem projectedNorm_bounds (v : Row) (hv : nonnegRow v) :
    weight v / 3 ≤ projectedNorm v ∧ projectedNorm v ≤ weight v := by
  obtain ⟨hx, hy, hz⟩ := hv
  have hpos : 0 ≤ (v.x^2 + v.y^2 + v.z^2) / 2 := by positivity
  have hs := Real.sq_sqrt hpos
  have hnorm := Real.sqrt_nonneg ((v.x^2 + v.y^2 + v.z^2) / 2)
  have hw : 0 ≤ weight v := by unfold weight; positivity
  unfold projectedNorm weight at *
  constructor
  · apply le_of_sq_le_sq _ hnorm
    nlinarith [sq_nonneg (v.x-v.y), sq_nonneg (v.y-v.z), sq_nonneg (v.z-v.x)]
  · apply le_of_sq_le_sq _ hw
    nlinarith [mul_nonneg hx hy, mul_nonneg hx hz, mul_nonneg hy hz,
      sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]

noncomputable def euclidPartition : ℕ → Row → ℝ
  | 0, v => projectedNorm v
  | n+1, v => euclidPartition n (step v false) + euclidPartition n (step v true)

theorem euclidPartition_bounds (n : ℕ) (v : Row) (hv : nonnegRow v) :
    partition n v / 3 ≤ euclidPartition n v ∧ euclidPartition n v ≤ partition n v := by
  induction n generalizing v with
  | zero => exact projectedNorm_bounds v hv
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih _ (step_nonneg v hv false)
    obtain ⟨h3, h4⟩ := ih _ (step_nonneg v hv true)
    simp only [partition, euclidPartition]
    constructor <;> linarith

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


noncomputable def generator (i : Bool) : Matrix (Fin 4) (Fin 4) ℝ :=
  if i then !![0,a,0,0; 0,0,0,0; 0,0,a,0; 0,0,0,a]
  else !![a,0,0,0; 0,b,0,0; 0,0,a,0; 0,0,0,0]

noncomputable def coords (v : Row) : Fin 4 → ℝ := ![v.x,v.y,v.z,0]

theorem row_mul_generator (v : Row) (i : Bool) :
    Matrix.vecMul (coords v) (generator i) = coords (step v i) := by
  funext j
  cases i <;> fin_cases j <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, generator, coords, step, mul_comm]

noncomputable def projection : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.vecMulVec ![(1/2 : ℝ), 0, 1/2, 0] (coords start)

noncomputable def prefixProduct (x : Stream) : ℕ → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => 1
  | n+1 => prefixProduct x n * generator (x n)

theorem projected_product (x : Stream) (n : ℕ) :
    projection * prefixProduct x n =
      Matrix.vecMulVec ![(1/2 : ℝ), 0, 1/2, 0] (coords (row x n)) := by
  induction n with
  | zero => exact Matrix.mul_one projection
  | succ n ih =>
    rw [prefixProduct, ← mul_assoc, ih, Matrix.vecMulVec_mul, row_mul_generator, row]

end SingularPressure
