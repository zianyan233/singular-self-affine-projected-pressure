module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

open Function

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

end SingularPressure
