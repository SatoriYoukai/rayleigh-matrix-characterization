import Rayleigh.Tri

/-!
Reduction of the determinant to the three blocks. The denominators are
positive parameters and shifted products, so either field may have zero entries.
-/

noncomputable section
namespace Rayleigh

open Matrix

theorem H_pos (d z : Fin 10 → ℝ) (h : valid d z) (g : Fin 3) : 0 < H d z g := by
  unfold H
  apply Finset.prod_pos
  intro i hi
  simpa only [(mem_group i g).mp hi] using h i

private theorem lift_block_apply (X : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 10) :
    (U * X * Uᵀ) i j = X (block i) (block j) := by
  simp [Matrix.mul_apply, U, ite_mul, mul_ite]

private theorem base_diag_one (g : Fin 3) : base g g = 1 := by
  fin_cases g <;> rfl

private theorem A_decomp : A = lower + U * (base - diagonal δ) * Uᵀ := by
  ext i j
  rw [Matrix.add_apply, lift_block_apply, Matrix.sub_apply, Matrix.diagonal_apply]
  by_cases hij : block i = block j
  · by_cases h : j ≤ i <;> simp [A, lower, hij, h, base_diag_one]
  · simp [A, lower, hij]

private theorem det_G (d z : Fin 10 → ℝ) :
    (G d z).det = (diagonal (H d z)).det := by
  have ht : (G d z).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [G, lower, hij.ne, not_le.mpr hij]
  rw [Matrix.det_of_isLowerTriangular _ ht, Matrix.det_diagonal,
    ← Finset.prod_fiberwise Finset.univ block (fun i => G d z i i)]
  apply Finset.prod_congr rfl
  intro g _
  change (∏ i ∈ group g, G d z i i) = H d z g
  unfold H
  apply Finset.prod_congr rfl
  intro i hi
  simp [G, lower, (mem_group i g).mp hi, mul_comm]

private theorem det_factor (d z : Fin 10 → ℝ) (h : valid d z) :
    diagonal d + diagonal z * A =
      G d z * (1 + sol d z * ((base - diagonal δ) * Uᵀ)) := by
  rw [A_decomp, Matrix.mul_add, ← add_assoc, Matrix.mul_add, Matrix.mul_one,
    ← Matrix.mul_assoc (G d z) (sol d z), G_sol d z h, Matrix.mul_assoc (diagonal z) U,
    Matrix.mul_assoc U]
  rfl

private theorem clear_products (d z : Fin 10 → ℝ) (h : valid d z) :
    (1 + (base - diagonal δ) * (Uᵀ * sol d z)) * diagonal (H d z) =
      diagonal (P d) + base * diagonal (Q d z) := by
  have hq : (Uᵀ * sol d z) * diagonal (H d z) = diagonal (Q d z) := by
    rw [Ut_sol d z h, Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext g
    exact div_mul_cancel₀ _ (H_pos d z h g).ne'
  have hh : diagonal (H d z) = diagonal (P d) + diagonal δ * diagonal (Q d z) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
    apply congrArg Matrix.diagonal
    funext g
    rw [Q, mul_div_cancel₀ _ (δ_pos g).ne']
    ring
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, hq, hh, Matrix.sub_mul]
  abel

/-- The determinant of the clone matrix with two diagonal fields. -/
theorem det_formula (d z : Fin 10 → ℝ) (h : valid d z) :
    (diagonal d + diagonal z * A).det = core (P d) (Q d z) := by
  unfold core
  rw [det_factor d z h, Matrix.det_mul, det_G, Matrix.det_one_add_mul_comm,
    Matrix.mul_assoc (base - diagonal δ), mul_comm, ← Matrix.det_mul, clear_products d z h]

end Rayleigh
