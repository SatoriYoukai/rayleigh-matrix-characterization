import Rayleigh.Core
import Rayleigh.Det
import Rayleigh.Mask
import Rayleigh.Deriv

/-!
Positivity for nonnegative diagonal fields and all principal minors.
The two block coefficients may vanish individually, but the positive
shifted product ensures they cannot both vanish in the same block.
-/

noncomputable section
namespace Rayleigh

open Matrix

theorem P_nn (x : Fin 10 → ℝ) (hx : ∀ i, 0 ≤ x i) (g : Fin 3) : 0 ≤ P x g := by
  unfold P
  exact Finset.prod_nonneg fun i _ => hx i

theorem Q_nn (x z : Fin 10 → ℝ) (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, 0 ≤ z i)
    (g : Fin 3) : 0 ≤ Q x z g := by
  unfold Q
  refine div_nonneg (sub_nonneg.mpr ?_) (δ_pos g).le
  unfold P H
  exact Finset.prod_le_prod (fun i _ => hx i)
    (fun i _ => le_add_of_nonneg_right (mul_nonneg (δ_pos g).le (hz i)))

private theorem core_field_pos (x z : Fin 10 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hz : ∀ i, 0 ≤ z i) (h : valid x z) : 0 < core (P x) (Q x z) := by
  have hp := P_nn x hx
  have hq := Q_nn x z hx hz
  refine core_pos _ _ hp hq ?_
  intro g
  rcases (hq g).eq_or_lt with he | hpos
  · have hh : P x g + δ g * Q x z g = H x z g := by
      rw [Q, mul_div_cancel₀ _ (δ_pos g).ne']
      ring
    rw [← he, mul_zero, add_zero] at hh
    rw [← he, add_zero, hh]
    exact H_pos x z h g
  · exact add_pos_of_nonneg_of_pos (hp g) hpos

/-- The complementary masks select a principal minor, including the empty one. -/
theorem principal_pos (t : Finset (Fin 10)) :
    0 < (A.submatrix (fun i : ↥t => i.val) (fun i : ↥t => i.val)).det := by
  let d : Fin 10 → ℝ := fun i => if i ∈ t then 0 else 1
  let z : Fin 10 → ℝ := fun i => if i ∈ t then 1 else 0
  have h : valid d z := by
    intro i
    by_cases hi : i ∈ t
    · simpa [d, z, hi] using δ_pos (block i)
    · simp [d, z, hi]
  rw [← det_mask A t]
  change 0 < (diagonal d + diagonal z * A).det
  rw [det_formula d z h]
  refine core_field_pos d z ?_ ?_ h
  · intro i
    by_cases hi : i ∈ t <;> simp [d, hi]
  · intro i
    by_cases hi : i ∈ t <;> simp [z, hi]

private theorem valid_one_field (x : Fin 10 → ℝ) (hx : ∀ i, 0 ≤ x i) : valid x 1 := by
  intro i
  exact add_pos_of_nonneg_of_pos (hx i) (mul_pos (δ_pos (block i)) zero_lt_one)

theorem F_eq_core (x : Fin 10 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    F x = core (P x) (Q x 1) := by
  rw [F, add_comm, ← det_formula x 1 (valid_one_field x hx), Matrix.diagonal_one', Matrix.one_mul]

theorem F_pos (x : Fin 10 → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 < F x := by
  rw [F_eq_core x hx]
  exact core_field_pos x 1 hx (fun _ => zero_le_one) (valid_one_field x hx)

end Rayleigh
