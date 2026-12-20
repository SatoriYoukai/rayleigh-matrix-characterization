import Rayleigh.Shift
import Rayleigh.Core

noncomputable section
namespace Rayleigh

private def bil (a b c e u v w z : ℝ) :=
  a * u * w + b * v * w + c * u * z + e * v * z

private theorem bil_ineq (a b c e u v w z u' v' w' z' : ℝ)
    (h : 0 ≤ b * c - a * e) (hu : 0 ≤ u' * v - u * v') (hw : 0 ≤ w' * z - w * z') :
    bil a b c e u v w z * bil a b c e u' v' w' z' ≤
      bil a b c e u' v' w z * bil a b c e u v w' z' := by
  apply sub_nonneg.mp
  calc
    0 ≤ (b*c-a*e) * (u'*v-u*v') * (w'*z-w*z') := mul_nonneg (mul_nonneg h hu) hw
    _ = _ := by unfold bil; ring

private theorem bump_comm (x : Fin 10 → ℝ) (i j : Fin 10) (hne : i ≠ j) :
    bump (bump x i) j = bump (bump x j) i := by
  funext k
  by_cases hk : k = i
  · subst k
    rw [bump_other _ hne, bump_self, bump_self, bump_other _ hne]
  by_cases hj : k = j
  · subst k
    rw [bump_self, bump_other _ hne.symm, bump_other _ hne.symm, bump_self]
  rw [bump_other _ hj, bump_other _ hk, bump_other _ hk, bump_other _ hj]

def valAt (x : Fin 10 → ℝ) : ℝ := core (P x) (Q x 1)

theorem different_blocks (x : Fin 10 → ℝ) (hx : ∀ k, 0 ≤ x k) (i j : Fin 10)
    (hne : i ≠ j) (h : block i ≠ block j) :
    valAt x * valAt (bump (bump x i) j) ≤ valAt (bump x i) * valAt (bump x j) := by
  obtain ⟨a, b, c, e, hsign, he⟩ := core_double (block i) (block j) h (P x) (Q x 1)
  have form (y : Fin 10 → ℝ)
      (hy : ∀ k, k ≠ block i → k ≠ block j → P y k = P x k ∧ Q y 1 k = Q x 1 k) :
      valAt y = bil a b c e (P y (block i)) (Q y 1 (block i)) (P y (block j)) (Q y 1 (block j)) :=
    he _ _ hy
  have h₀ : ∀ k, k ≠ block i → k ≠ block j → P x k = P x k ∧ Q x 1 k = Q x 1 k :=
    fun _ _ _ => ⟨rfl, rfl⟩
  have h₂ (k) (hi : k ≠ block i) (hj : k ≠ block j) :
      P (bump (bump x i) j) k = P x k ∧ Q (bump (bump x i) j) 1 k = Q x 1 k := by
    rw [(off_block _ j k hj).1, (off_block _ j k hj).2]
    exact off_block x i k hi
  rw [form x h₀, form _ h₂, form (bump x i) (fun k hi _ => off_block x i k hi),
    form (bump x j) (fun k _ hj => off_block x j k hj)]
  rw [(off_block (bump x i) j _ h).1, (off_block (bump x i) j _ h).2, bump_comm x i j hne,
    (off_block (bump x j) i _ h.symm).1, (off_block (bump x j) i _ h.symm).2,
    (off_block x i _ h.symm).1, (off_block x i _ h.symm).2,
    (off_block x j _ h).1, (off_block x j _ h).2]
  exact bil_ineq _ _ _ _ _ _ _ _ _ _ _ _ hsign (response x hx i) (response x hx j)

private def joint (a b d u v : ℝ) := a * (u + d) * (v + d) - b * u * v

private theorem joint_ineq (a b d u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    joint a b d u v * joint a b d (u + 1) (v + 1) ≤
      joint a b d (u + 1) v * joint a b d u (v + 1) := by
  apply sub_nonneg.mp
  calc
    0 ≤ a*b*d^2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg d)
    _ = _ := by unfold joint; ring

theorem same_block (x : Fin 10 → ℝ) (hx : ∀ k, 0 ≤ x k)
    (hp : ∀ k, 0 ≤ P x k) (hq : ∀ k, 0 ≤ Q x 1 k)
    (i j : Fin 10) (hne : i ≠ j) (h : block i = block j) :
    valAt x * valAt (bump (bump x i) j) ≤ valAt (bump x i) * valAt (bump x j) := by
  let g := block i
  let t := ((group g).erase i).erase j
  let u := ∏ k ∈ t, x k
  let v := ∏ k ∈ t, (x k + δ g)
  have hu : 0 ≤ u := Finset.prod_nonneg (fun k _ => hx k)
  have hv : 0 ≤ v := Finset.prod_nonneg (fun k _ => add_nonneg (hx k) (δ_pos g).le)
  obtain ⟨a, b, ha, hb, he⟩ := core_single g (P x) (Q x 1) hp hq
  have form (y : Fin 10 → ℝ) (hy : ∀ k, k ≠ i → k ≠ j → y k = x k) :
      valAt y = joint (a * v) (b * u) (δ g) (y i) (y j) := by
    have hok (k : Fin 3) (hk : k ≠ g) : P y k = P x k ∧ Q y 1 k = Q x 1 k := by
      have hz (l : Fin 10) (hl : l ∈ group k) : y l = x l := by
        have hb' := (mem_group l k).mp hl
        apply hy l
        · exact fun e => hk (hb'.symm.trans (congrArg block e))
        · exact fun e => hk (hb'.symm.trans ((congrArg block e).trans h.symm))
      have hp' : P y k = P x k := Finset.prod_congr rfl hz
      have hh : H y 1 k = H x 1 k := by
        apply Finset.prod_congr rfl
        intro l hl
        rw [hz l hl]
      exact ⟨hp', by rw [Q, Q, hp', hh]⟩
    have ep : P y g = y i * y j * u := by
      simpa only [P, u, t, add_zero] using split_two x i j g rfl h.symm hne 0 y hy
    have eh : H y 1 g = (y i + δ g) * (y j + δ g) * v := by
      simpa only [H, v, t, Pi.one_apply, mul_one] using
        split_two x i j g rfl h.symm hne (δ g) y hy
    rw [valAt, he _ _ hok, Q, mul_div_cancel₀ _ (δ_pos g).ne', ep, eh, joint]
    ring
  rw [form x (fun _ _ _ => rfl),
    form (bump (bump x i) j) (fun k hki hkj => (bump_other _ hkj).trans (bump_other x hki)),
    form (bump x i) (fun _ hi _ => bump_other x hi), form (bump x j) (fun _ _ hj => bump_other x hj)]
  simp only [bump_self, bump_other _ hne, bump_other _ hne.symm]
  exact joint_ineq _ _ _ _ _ (mul_nonneg ha hv) (mul_nonneg hb hu)

end Rayleigh
