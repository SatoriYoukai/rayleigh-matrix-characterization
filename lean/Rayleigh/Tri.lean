import Rayleigh.Basic

noncomputable section
namespace Rayleigh

open Matrix

private def weight (d z : Fin 10 → ℝ) (g : Fin 3) (i : Fin 10) : ℝ :=
  z i / (d i + δ g * z i)

/-- Forward substitution in each block.  The product is the residual before row `i`. -/
def sol (d z : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 3) ℝ := Matrix.of fun i g =>
  if block i = g then
    weight d z g i * ∏ j ∈ group g with j < i, (1 - δ g * weight d z g j)
  else 0

/-- Telescoping on any initial segment of a block, including the entire block. -/
private theorem residual (d z : Fin 10 → ℝ) (g : Fin 3) (t : Finset (Fin 10))
    (ht : t ⊆ group g)
    (hinit : ∀ i ∈ t, ∀ j ∈ group g, j < i → j ∈ t) :
    (∏ i ∈ t, (1 - δ g * weight d z g i)) =
      1 - δ g * ∑ i ∈ t, sol d z i g := by
  rw [Finset.prod_one_sub_ordered t (fun i => δ g * weight d z g i), Finset.mul_sum]
  apply congrArg (fun x : ℝ => 1 - x)
  refine Finset.sum_congr rfl ?_
  intro i hi
  have he : t.filter (fun j => j < i) = (group g).filter (fun j => j < i) := by
    ext j
    simp only [Finset.mem_filter]
    exact ⟨fun hj => ⟨ht hj.1, hj.2⟩, fun hj => ⟨hinit i hi j hj.1 hj.2, hj.2⟩⟩
  rw [he, sol, Matrix.of_apply, if_pos ((mem_group i g).mp (ht hi)), mul_assoc]

private theorem lower_sol (d z : Fin 10 → ℝ) (i : Fin 10) (g : Fin 3) :
    (lower * sol d z) i g =
      δ (block i) * (sol d z i g + ∑ j ∈ group (block i) with j < i, sol d z j g) := by
  have he : (group (block i)).filter (fun j => j ≤ i) =
      insert i ((group (block i)).filter (fun j => j < i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert, mem_group]
    constructor
    · rintro ⟨hb, hj⟩
      exact (lt_or_eq_of_le hj).elim (fun h => Or.inr ⟨hb, h⟩) Or.inl
    · rintro (rfl | ⟨hb, hj⟩)
      · exact ⟨rfl, le_rfl⟩
      · exact ⟨hb, hj.le⟩
  calc
    _ = δ (block i) * ∑ j ∈ group (block i) with j ≤ i, sol d z j g := by
      rw [Matrix.mul_apply, Finset.mul_sum, group, Finset.filter_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro j _
      simp only [lower, Matrix.of_apply, ite_mul, zero_mul, eq_comm (a := block i)]
    _ = _ := by rw [he, Finset.sum_insert (by simp)]

theorem G_sol (d z : Fin 10 → ℝ) (h : valid d z) :
    G d z * sol d z = diagonal z * U := by
  ext i g
  rw [G, Matrix.add_mul, Matrix.mul_assoc, Matrix.add_apply, Matrix.diagonal_mul,
    Matrix.diagonal_mul, Matrix.diagonal_mul, lower_sol, U, Matrix.of_apply]
  by_cases hi : block i = g
  · subst g
    rw [if_pos rfl, mul_one]
    have hr := residual d z (block i) ((group (block i)).filter (fun j => j < i))
      (Finset.filter_subset _ _) (by
        intro k hk j hj hjk
        exact Finset.mem_filter.mpr ⟨hj, hjk.trans (Finset.mem_filter.mp hk).2⟩)
    have hs : (d i + δ (block i) * z i) * sol d z i (block i) =
        z i * (1 - δ (block i) * ∑ j ∈ group (block i) with j < i, sol d z j (block i)) := by
      rw [← hr, sol, Matrix.of_apply, if_pos rfl, ← mul_assoc, weight,
        mul_div_cancel₀ _ (h i).ne']
    linear_combination hs
  · have hz : (∑ j ∈ group (block i) with j < i, sol d z j g) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro j hj
      have hj' := (mem_group j _).mp (Finset.mem_filter.mp hj).1
      rw [sol, Matrix.of_apply, if_neg (show block j ≠ g from fun e => hi (hj'.symm.trans e))]
    rw [hz, sol, Matrix.of_apply, if_neg hi, if_neg hi]
    ring

private theorem sum_sol (d z : Fin 10 → ℝ) (h : valid d z) (g : Fin 3) :
    (∑ i ∈ group g, sol d z i g) = Q d z g / H d z g := by
  have hden : ∀ i ∈ group g, 0 < d i + δ g * z i := by
    intro i hi
    rw [← (mem_group i g).mp hi]
    exact h i
  have hH : H d z g ≠ 0 := (Finset.prod_pos hden).ne'
  have hr : P d g / H d z g = 1 - δ g * ∑ i ∈ group g, sol d z i g := by
    rw [← residual d z g (group g) (Finset.Subset.refl _) (fun _ _ _ hj _ => hj),
      P, H, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl ?_
    intro i hi
    rw [weight, ← mul_div_assoc, ← div_self (hden i hi).ne', ← sub_div, add_sub_cancel_right]
  apply mul_left_cancel₀ (δ_pos g).ne'
  rw [Q, ← mul_div_assoc, mul_div_cancel₀ _ (δ_pos g).ne', sub_div, div_self hH, hr]
  ring

theorem Ut_sol (d z : Fin 10 → ℝ) (h : valid d z) :
    Uᵀ * sol d z = diagonal (fun g => Q d z g / H d z g) := by
  ext g k
  have he : (Uᵀ * sol d z) g k = ∑ i ∈ group g, sol d z i k := by
    rw [Matrix.mul_apply, group, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [Matrix.transpose_apply, U, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [he, Matrix.diagonal_apply]
  by_cases hg : g = k
  · subst k
    rw [if_pos rfl, sum_sol d z h]
  · rw [if_neg hg]
    refine Finset.sum_eq_zero ?_
    intro i hi
    have hi' : block i ≠ k := fun e => hg (((mem_group i g).mp hi).symm.trans e)
    rw [sol, Matrix.of_apply, if_neg hi']

end Rayleigh
