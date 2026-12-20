import Rayleigh.Basic

noncomputable section
namespace Rayleigh

@[simp] theorem bump_self (x : Fin 10 → ℝ) (i : Fin 10) : bump x i i = x i + 1 := by
  simp [bump]

theorem bump_other (x : Fin 10 → ℝ) {i k : Fin 10} (h : k ≠ i) : bump x i k = x k := by
  simp [bump, h]

theorem off_block (x : Fin 10 → ℝ) (i : Fin 10) (g : Fin 3) (h : g ≠ block i) :
    P (bump x i) g = P x g ∧ Q (bump x i) 1 g = Q x 1 g := by
  have he (k : Fin 10) (hk : k ∈ group g) : bump x i k = x k := by
    apply bump_other
    exact fun e => h (((mem_group k g).mp hk).symm.trans (congrArg block e))
  have hp : P (bump x i) g = P x g := Finset.prod_congr rfl he
  have hh : H (bump x i) 1 g = H x 1 g := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [he k hk]
  exact ⟨hp, by rw [Q, Q, hp, hh]⟩

private theorem split_one (x : Fin 10 → ℝ) (i : Fin 10) (g : Fin 3)
    (hi : block i = g) (c : ℝ) (y : Fin 10 → ℝ) (he : ∀ k, k ≠ i → y k = x k) :
    (∏ k ∈ group g, (y k + c)) =
      (y i + c) * ∏ k ∈ (group g).erase i, (x k + c) := by
  rw [← Finset.mul_prod_erase _ _ ((mem_group i g).mpr hi)]
  apply congrArg ((y i + c) * ·)
  refine Finset.prod_congr rfl ?_
  intro k hk
  rw [he k (Finset.mem_erase.mp hk).1]

/-- Increasing one coordinate gives a nonnegative cross difference. -/
theorem response (x : Fin 10 → ℝ) (hx : ∀ k, 0 ≤ x k) (i : Fin 10) :
    0 ≤ P (bump x i) (block i) * Q x 1 (block i) -
      P x (block i) * Q (bump x i) 1 (block i) := by
  have hp (y : Fin 10 → ℝ) (he : ∀ k, k ≠ i → y k = x k) :
      P y (block i) = y i * ∏ k ∈ (group (block i)).erase i, x k := by
    simpa only [P, add_zero] using split_one x i (block i) rfl 0 y he
  have hh (y : Fin 10 → ℝ) (he : ∀ k, k ≠ i → y k = x k) :
      H y 1 (block i) = (y i + δ (block i)) *
        ∏ k ∈ (group (block i)).erase i, (x k + δ (block i)) := by
    simpa only [H, Pi.one_apply, mul_one] using split_one x i (block i) rfl (δ (block i)) y he
  have hb : ∀ k, k ≠ i → bump x i k = x k := fun _ hk => bump_other x hk
  have hδ := δ_pos (block i)
  calc
    0 ≤ (∏ k ∈ (group (block i)).erase i, x k) *
        ∏ k ∈ (group (block i)).erase i, (x k + δ (block i)) :=
      mul_nonneg (Finset.prod_nonneg fun k _ => hx k)
        (Finset.prod_nonneg fun k _ => add_nonneg (hx k) hδ.le)
    _ = _ := by
      simp only [Q, hp x (fun _ _ => rfl), hp _ hb, hh x (fun _ _ => rfl), hh _ hb, bump_self]
      field_simp
      ring

/-- Separate two coordinates while keeping the other factors fixed. -/
theorem split_two (x : Fin 10 → ℝ) (i j : Fin 10) (g : Fin 3)
    (hi : block i = g) (hj : block j = g) (hne : i ≠ j) (c : ℝ)
    (y : Fin 10 → ℝ) (he : ∀ k, k ≠ i → k ≠ j → y k = x k) :
    (∏ k ∈ group g, (y k + c)) =
      (y i + c) * (y j + c) * ∏ k ∈ ((group g).erase i).erase j, (x k + c) := by
  have hj' : j ∈ (group g).erase i :=
    Finset.mem_erase.mpr ⟨hne.symm, (mem_group j g).mpr hj⟩
  rw [← Finset.mul_prod_erase _ _ ((mem_group i g).mpr hi),
    ← Finset.mul_prod_erase _ _ hj', ← mul_assoc]
  apply congrArg ((y i + c) * (y j + c) * ·)
  refine Finset.prod_congr rfl ?_
  intro k hk
  obtain ⟨hkj, hk'⟩ := Finset.mem_erase.mp hk
  rw [he k (Finset.mem_erase.mp hk').1 hkj]

end Rayleigh
