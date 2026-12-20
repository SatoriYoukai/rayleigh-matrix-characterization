import Rayleigh.Basic

/-!
Coordinate derivatives of the determinant. The unit difference agrees exactly
with the derivative since changing one diagonal entry only changes one row.
-/

noncomputable section
namespace Rayleigh

open Matrix

def F (x : Fin 10 → ℝ) : ℝ := (A + diagonal x).det

def partialAt (f : (Fin 10 → ℝ) → ℝ) (i : Fin 10) (x : Fin 10 → ℝ) : ℝ :=
  deriv (fun t => f (Function.update x i t)) (x i)

private theorem F_affine (x : Fin 10 → ℝ) (i : Fin 10) :
    ∃ a b : ℝ, ∀ t : ℝ, F (Function.update x i t) = a + t * b := by
  let M := A + diagonal x
  let e : Fin 10 → ℝ := fun k => if i = k then 1 else 0
  refine ⟨(M.updateRow i (A i)).det, (M.updateRow i e).det, ?_⟩
  intro t
  have hr : A + diagonal (Function.update x i t) = M.updateRow i (A i + t • e) := by
    ext j k
    by_cases hj : j = i
    · subst j
      rw [Matrix.updateRow_self, Matrix.add_apply, Matrix.diagonal_apply,
        Function.update_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hk : i = k <;> simp [e, hk]
    · rw [Matrix.updateRow_ne hj]
      simp only [M, Matrix.add_apply, Matrix.diagonal_apply, Function.update_of_ne hj]
  rw [F, hr, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]

theorem hasDerivAt_F_update (x : Fin 10 → ℝ) (i : Fin 10) (u : ℝ) :
    HasDerivAt (fun t => F (Function.update x i t)) (F (bump x i) - F x) u := by
  obtain ⟨a, b, hab⟩ := F_affine x i
  have hx : F x = a + x i * b := by
    simpa only [Function.update_eq_self] using hab (x i)
  have slope : F (bump x i) - F x = b := by
    rw [bump, hab, hx]
    ring
  rw [slope, funext hab]
  exact (hasDerivAt_mul_const (x := u) b).const_add a

theorem partialAt_F (x : Fin 10 → ℝ) (i : Fin 10) :
    partialAt F i x = F (bump x i) - F x :=
  (hasDerivAt_F_update x i (x i)).deriv

theorem partialAt_F_same (x : Fin 10 → ℝ) (i : Fin 10) :
    partialAt (partialAt F i) i x = 0 := by
  obtain ⟨a, b, hab⟩ := F_affine x i
  have he : (fun t : ℝ => partialAt F i (Function.update x i t)) = fun _ => b := by
    funext t
    rw [partialAt_F, bump, Function.update_self, Function.update_idem, hab, hab]
    ring
  rw [partialAt, he]
  exact (hasDerivAt_const (x i) b).deriv

theorem partialAt_F_mixed (x : Fin 10 → ℝ) (i j : Fin 10) (hij : i ≠ j) :
    partialAt (partialAt F i) j x =
      (F (bump (bump x i) j) - F (bump x i)) - (F (bump x j) - F x) := by
  have he : (fun t : ℝ => partialAt F i (Function.update x j t)) =
      fun t => F (Function.update (bump x i) j t) - F (Function.update x j t) := by
    funext t
    rw [partialAt_F, bump, bump, Function.update_of_ne hij, Function.update_comm hij.symm]
  rw [partialAt, he]
  exact ((hasDerivAt_F_update (bump x i) j (x j)).sub (hasDerivAt_F_update x j (x j))).deriv

theorem rayleigh_of_shifts (x : Fin 10 → ℝ)
    (h : ∀ i j : Fin 10, i ≠ j →
      F x * F (bump (bump x i) j) ≤ F (bump x i) * F (bump x j)) (i j : Fin 10) :
    F x * partialAt (partialAt F i) j x ≤ partialAt F i x * partialAt F j x := by
  by_cases hij : i = j
  · subst j
    rw [partialAt_F_same, mul_zero]
    exact mul_self_nonneg _
  · rw [partialAt_F_mixed x i j hij, partialAt_F, partialAt_F]
    linear_combination h i j hij

theorem partialAt_div_const (f : (Fin 10 → ℝ) → ℝ) (c : ℝ) (i : Fin 10) :
    partialAt (fun y => f y / c) i = fun y => partialAt f i y / c := by
  funext y
  unfold partialAt
  rw [deriv_div_const]

/-- Normalize the determinant by a constant, in particular by `det (A + 1)`. -/
theorem rayleigh_div_of_shifts (x : Fin 10 → ℝ)
    (h : ∀ i j : Fin 10, i ≠ j →
      F x * F (bump (bump x i) j) ≤ F (bump x i) * F (bump x j)) (c : ℝ) (i j : Fin 10) :
    F x / c * partialAt (partialAt (fun y => F y / c) i) j x ≤
      partialAt (fun y => F y / c) i x * partialAt (fun y => F y / c) j x := by
  simp only [partialAt_div_const, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (rayleigh_of_shifts x h i j) (mul_self_nonneg c)

end Rayleigh
