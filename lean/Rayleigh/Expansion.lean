import Rayleigh.Deriv
import Rayleigh.Mask

noncomputable section
namespace Rayleigh

open Matrix

private theorem det_sum_rows {ι : Type} [Fintype ι] [DecidableEq ι]
    (X Y : Matrix ι ι ℝ) :
    (X + Y).det = ∑ t : Finset ι,
       (detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ)
         (t.piecewise (fun i => X i) (fun i => Y i)) := by
  exact (detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ).map_add_univ
    (fun i => X i) (fun i => Y i)

private theorem det_scaled_rows {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (c : ι → ℝ) :
    (detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ) (fun i => c i • M i) =
      (∏ i, c i) * M.det := by
  exact (detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ).map_smul_univ c (fun i => M i)

private theorem det_expand {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    (B + diagonal x).det = ∑ t : Finset ι,
      (diagonal (fun i => if i ∈ tᶜ then 0 else 1) +
        diagonal (fun i => if i ∈ tᶜ then 1 else 0) * B).det * ∏ i ∈ t, x i := by
  rw [add_comm, det_sum_rows]
  apply Finset.sum_congr rfl
  intro t _
  let M : Matrix ι ι ℝ :=
    diagonal (fun i => if i ∈ tᶜ then 0 else 1) +
      diagonal (fun i => if i ∈ tᶜ then 1 else 0) * B
  have hrow : t.piecewise (fun i => diagonal x i) (fun i => B i) =
      fun i => (if i ∈ t then x i else 1) • M i := by
    funext i j
    by_cases hi : i ∈ t <;>
      simp [Finset.piecewise, M, Matrix.add_apply, Matrix.diagonal_mul,
        Matrix.diagonal_apply, hi, mul_ite]
  rw [hrow, det_scaled_rows M (fun i => if i ∈ t then x i else 1), Finset.prod_ite_mem,
    Finset.univ_inter, mul_comm]

/-- The coordinates chosen from the diagonal contribute the monomial.
The rows chosen from the original matrix contribute the complementary minor. -/
theorem F_expansion (x : Fin 10 → ℝ) :
    F x = ∑ t : Finset (Fin 10),
      (A.submatrix (fun i : ↥(tᶜ) => i.val) (fun i : ↥(tᶜ) => i.val)).det *
        ∏ i ∈ t, x i := by
  rw [F, det_expand]
  apply Finset.sum_congr rfl
  intro t _
  exact congrArg (fun z : ℝ => z * ∏ i ∈ t, x i) (det_mask A tᶜ)

end Rayleigh
