module

public import SPRows
public import Mathlib.Data.Matrix.Reflection
import Mathlib.Tactic.FinCases

set_option autoImplicit false

@[expose] public section

open Function

namespace SingularPressure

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
