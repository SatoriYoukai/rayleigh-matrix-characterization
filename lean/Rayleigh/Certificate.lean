import Rayleigh.Basic

noncomputable section
namespace Rayleigh

def W : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j => A i j * A j i

def witness (i : Fin 10) : ℝ := if block i = 0 then -(1 / 2) else 1 / 3

def quad (v : Fin 10 → ℝ) : ℝ := ∑ i, v i * ∑ j, W i j * v j

private theorem base_product_off_diagonal (g h : Fin 3) (hne : g ≠ h) :
    base g h * base h g = if g = 0 ∨ h = 0 then r ^ 2 else s ^ 2 := by
  simp only [pow_two]
  fin_cases g <;> fin_cases h <;> first | exact (hne rfl).elim | rfl

private theorem W_apply (i j : Fin 10) :
    W i j = if i = j then 1 else if block i = block j then 1 - δ (block i)
      else if block i = 0 ∨ block j = 0 then r ^ 2 else s ^ 2 := by
  change A i j * A j i = _
  by_cases hij : i = j
  · subst j
    simp [A]
  · rw [if_neg hij]
    by_cases hb : block i = block j
    · rw [if_pos hb]
      simp only [A, Matrix.of_apply, if_pos hb, if_pos hb.symm]
      by_cases hji : j ≤ i
      · have hnij : ¬ i ≤ j := fun h => hij (le_antisymm h hji)
        rw [if_pos hji, if_neg hnij, one_mul, hb]
      · have hij' : i ≤ j := le_of_not_ge hji
        rw [if_neg hji, if_pos hij', mul_one]
    · rw [if_neg hb]
      simp only [A, Matrix.of_apply, if_neg hb, if_neg (Ne.symm hb)]
      exact base_product_off_diagonal (block i) (block j) hb

private theorem sum_fin_ten (f : Fin 10 → ℝ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 :=
  (FinVec.sum_eq f).symm

theorem witness_zero : ∑ i, witness i = 0 := by
  simp +decide only [sum_fin_ten, witness, block, if_pos, if_neg]
  norm_num

set_option maxRecDepth 1024 in
set_option maxHeartbeats 1000000 in
/-- The two kinds of rows have different sums against the witness. -/
private theorem row_value (i : Fin 10) :
    (∑ j, W i j * witness j) =
      if block i = 0 then -(1 + 3 * (1 - δ 0)) / 2 + 2 * r ^ 2
      else -2 * r ^ 2 + (1 + 2 * (1 - δ (block i))) / 3 + s ^ 2 := by
  fin_cases i
  all_goals
    simp +decide only [sum_fin_ten, W_apply, witness, block, δ, if_pos, if_neg]
    norm_num [r, s]

theorem witness_value : quad witness = -(313425388281 / 511686431200000000) := by
  unfold quad
  simp_rw [row_value]
  simp +decide only [sum_fin_ten, witness, block, δ, if_pos, if_neg]
  norm_num [r, s]

theorem witness_negative : quad witness - (∑ i, witness i)^2 / 10 < 0 := by
  rw [witness_value, witness_zero]
  norm_num

end Rayleigh
