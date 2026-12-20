import Rayleigh.Pairs
import Rayleigh.Positive
import Rayleigh.Expansion
import Rayleigh.Certificate

noncomputable section
namespace Rayleigh

open Matrix

theorem bump_nonneg (x : Fin 10 → ℝ) (hx : ∀ k, 0 ≤ x k) (i : Fin 10) :
    ∀ k, 0 ≤ bump x i k := by
  intro k
  by_cases he : k = i
  · subst k
    rw [bump_self]
    exact add_nonneg (hx i) zero_le_one
  · rw [bump_other _ he]
    exact hx k

theorem det_shifts (x : Fin 10 → ℝ) (hx : ∀ k, 0 ≤ x k) (i j : Fin 10) (hne : i ≠ j) :
    F x * F (bump (bump x i) j) ≤ F (bump x i) * F (bump x j) := by
  have hi := bump_nonneg x hx i
  have hj := bump_nonneg x hx j
  rw [F_eq_core x hx, F_eq_core _ (bump_nonneg _ hi j), F_eq_core _ hi, F_eq_core _ hj]
  by_cases he : block i = block j
  · exact same_block x hx (P_nn x hx) (Q_nn x 1 hx (fun _ => zero_le_one)) i j hne he
  · exact different_blocks x hx i j hne he

def weightOf (t : Finset (Fin 10)) : ℝ :=
  (A.submatrix (fun i : ↥(tᶜ) => i.val) (fun i : ↥(tᶜ) => i.val)).det / (A + 1).det

def generating (x : Fin 10 → ℝ) : ℝ :=
  ∑ t : Finset (Fin 10), weightOf t * ∏ i ∈ t, x i

theorem generating_eq : generating = fun x => F x / (A + 1).det := by
  funext x
  rw [F_expansion, Finset.sum_div, generating]
  apply Finset.sum_congr rfl
  intro t _
  exact div_mul_eq_mul_div _ _ _

theorem normalizer_pos : 0 < (A + 1).det := by
  simpa only [F, Matrix.diagonal_one'] using F_pos 1 (fun _ => zero_le_one)

theorem weight_sum : ∑ t, weightOf t = 1 := by
  have he : generating 1 = 1 := by
    rw [generating_eq]
    simp only [F, Matrix.diagonal_one', div_self normalizer_pos.ne']
  simpa [generating] using he

theorem rayleigh_all (x : Fin 10 → ℝ) (hx : ∀ k, 0 ≤ x k) (i j : Fin 10) :
    generating x * partialAt (partialAt generating i) j x ≤
      partialAt generating i x * partialAt generating j x := by
  rw [generating_eq]
  exact rayleigh_div_of_shifts x (det_shifts x hx) _ i j

/-- A ten-dimensional Rayleigh P-matrix with unit diagonal and a strictly
negative direction for the matrix of products of opposite entries. -/
theorem counterexample :
    (∀ i : Fin 10, A i i = 1) ∧
    (∀ t : Finset (Fin 10), 0 < (A.submatrix (fun i : ↥t => i.val) (fun i : ↥t => i.val)).det) ∧
    0 < (A + 1).det ∧
    (∀ t, 0 < weightOf t) ∧ (∑ t, weightOf t = 1) ∧
    (∀ x : Fin 10 → ℝ, (∀ k, 0 ≤ x k) → ∀ i j : Fin 10,
      generating x * partialAt (partialAt generating i) j x ≤
        partialAt generating i x * partialAt generating j x) ∧
    (∑ i, witness i = 0) ∧
    quad witness = -(313425388281 / 511686431200000000) ∧
    quad witness - (∑ i, witness i)^2 / 10 < 0 := by
  refine ⟨?_, principal_pos, normalizer_pos, ?_, weight_sum, rayleigh_all,
    witness_zero, witness_value, witness_negative⟩
  · intro i
    simp [A]
  · intro t
    exact div_pos (principal_pos tᶜ) normalizer_pos

end Rayleigh
