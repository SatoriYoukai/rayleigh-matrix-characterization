import Rayleigh.Basic

noncomputable section
namespace Rayleigh

open Matrix

set_option maxHeartbeats 1000000

/- The two- and three-index principal minors of the symmetric base matrix.
   We only use m₂ at distinct indices. -/
private def m₂ (g h : Fin 3) : ℝ := 1 - base g h ^ 2
private def m₃ : ℝ := 7761 / 320000000000

private theorem b00 : base 0 0 = 1 := rfl
private theorem b01 : base 0 1 = r := rfl
private theorem b02 : base 0 2 = r := rfl
private theorem b10 : base 1 0 = r := rfl
private theorem b11 : base 1 1 = 1 := rfl
private theorem b12 : base 1 2 = s := rfl
private theorem b20 : base 2 0 = r := rfl
private theorem b21 : base 2 1 = s := rfl
private theorem b22 : base 2 2 = 1 := rfl
private theorem d0 : δ 0 = 199 / 15992200 := rfl
private theorem d1 : δ 1 = 7761 / 159980000 := rfl
private theorem d2 : δ 2 = 7761 / 159980000 := rfl

attribute [local simp] b00 b01 b02 b10 b11 b12 b20 b21 b22 d0 d1 d2

private theorem orders : ∀ g h k : Fin 3, g ≠ h → g ≠ k → h ≠ k →
    (g = 0 ∧ h = 1 ∧ k = 2) ∨ (g = 0 ∧ h = 2 ∧ k = 1) ∨
    (g = 1 ∧ h = 0 ∧ k = 2) ∨ (g = 1 ∧ h = 2 ∧ k = 0) ∨
    (g = 2 ∧ h = 0 ∧ k = 1) ∨ (g = 2 ∧ h = 1 ∧ k = 0) := by decide

private theorem core_standard (p q : Fin 3 → ℝ) :
    core p q = p 0 * p 1 * p 2 + q 0 * p 1 * p 2 + p 0 * q 1 * p 2 + p 0 * p 1 * q 2
      + m₂ 0 1 * q 0 * q 1 * p 2 + m₂ 0 2 * q 0 * p 1 * q 2
      + m₂ 1 2 * p 0 * q 1 * q 2 + m₃ * q 0 * q 1 * q 2 := by
  rw [core, det_fin_three]
  simp +decide [Matrix.add_apply, Matrix.mul_diagonal, m₂]
  norm_num [m₃, r, s]
  ring

private theorem core_expand (g h k : Fin 3) (hgh : g ≠ h) (hgk : g ≠ k) (hhk : h ≠ k)
    (p q : Fin 3 → ℝ) :
    core p q = p g * p h * p k + q g * p h * p k + p g * q h * p k + p g * p h * q k
      + m₂ g h * q g * q h * p k + m₂ g k * q g * p h * q k
      + m₂ h k * p g * q h * q k + m₃ * q g * q h * q k := by
  rw [core_standard]
  rcases orders g h k hgh hgk hhk with
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals simp [m₂] <;> ring

/-- Every term of the product has coefficient at least the smallest principal minor. -/
theorem core_pos (p q : Fin 3 → ℝ) (hp : ∀ g, 0 ≤ p g) (hq : ∀ g, 0 ≤ q g)
    (hn : ∀ g, 0 < p g + q g) : 0 < core p q := by
  have h₀ : 0 < m₃ := by norm_num [m₃]
  refine lt_of_lt_of_le (mul_pos (mul_pos (mul_pos h₀ (hn 0)) (hn 1)) (hn 2)) ?_
  apply sub_nonneg.mp
  rw [core_standard]
  have h₁ : 0 ≤ 1 - m₃ := by norm_num [m₃]
  have h₀₁ : 0 ≤ m₂ 0 1 - m₃ := by norm_num [m₂, m₃, r]
  have h₀₂ : 0 ≤ m₂ 0 2 - m₃ := by norm_num [m₂, m₃, r]
  have h₁₂ : 0 ≤ m₂ 1 2 - m₃ := by norm_num [m₂, m₃, s]
  calc
    0 ≤ (1 - m₃) * (p 0 * p 1 * p 2 + q 0 * p 1 * p 2 +
          p 0 * q 1 * p 2 + p 0 * p 1 * q 2)
        + (m₂ 0 1 - m₃) * q 0 * q 1 * p 2 + (m₂ 0 2 - m₃) * q 0 * p 1 * q 2
        + (m₂ 1 2 - m₃) * p 0 * q 1 * q 2 := by
          positivity [hp 0, hp 1, hp 2, hq 0, hq 1, hq 2]
    _ = _ := by ring

private theorem minor_facts (g h k : Fin 3) (hgh : g ≠ h) (hgk : g ≠ k) (hhk : h ≠ k) :
    0 ≤ 1 - δ g ∧ 0 ≤ m₂ g h - δ g ∧ 0 ≤ m₂ g k - δ g ∧
    0 ≤ m₂ h k ∧ m₃ = δ g * m₂ h k ∧
    m₃ = 1 + 2 * base g h * base g k * base h k
      - base g h ^ 2 - base g k ^ 2 - base h k ^ 2 := by
  rcases orders g h k hgh hgk hhk with
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals norm_num [m₂, m₃, r, s]

/-- Separating a single group exposes two nonnegative coefficients. -/
theorem core_single (g : Fin 3) (p q : Fin 3 → ℝ) (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ u v : Fin 3 → ℝ,
      (∀ k, k ≠ g → u k = p k ∧ v k = q k) →
      core u v = a * (u g + δ g * v g) - b * u g := by
  have others : ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
  obtain ⟨h, k, hgh, hgk, hhk⟩ := others g
  obtain ⟨h₁, h₂, h₃, h₄, ht, _⟩ := minor_facts g h k hgh hgk hhk
  let D := p h * p k + q h * p k + p h * q k + m₂ h k * q h * q k
  let E := (1 - δ g) * p h * p k + (m₂ g h - δ g) * q h * p k
    + (m₂ g k - δ g) * p h * q k
  have hd : 0 < δ g := δ_pos g
  have hD : 0 ≤ D := by
    unfold D
    positivity [hp h, hp k, hq h, hq k]
  have hE : 0 ≤ E / δ g := by
    unfold E
    positivity [hp h, hp k, hq h, hq k]
  refine ⟨D + E / δ g, E / δ g, add_nonneg hD hE, hE, ?_⟩
  intro u v huv
  obtain ⟨hu, hv⟩ := huv h hgh.symm
  obtain ⟨hu', hv'⟩ := huv k hgk.symm
  rw [core_expand g h k hgh hgk hhk, hu, hv, hu', hv', ht]
  unfold D E
  field_simp
  ring

/-- The mixed coefficient inequality is a square, even at signed inputs. -/
theorem core_double (g h : Fin 3) (hne : g ≠ h) (p q : Fin 3 → ℝ) :
    ∃ a b c e : ℝ, 0 ≤ b * c - a * e ∧ ∀ u v : Fin 3 → ℝ,
      (∀ k, k ≠ g → k ≠ h → u k = p k ∧ v k = q k) →
      core u v = a * u g * u h + b * v g * u h + c * u g * v h + e * v g * v h := by
  have other : ∀ i j : Fin 3, ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by decide
  obtain ⟨k, hgk, hhk⟩ := other g h
  refine ⟨p k + q k, p k + m₂ g k * q k, p k + m₂ h k * q k,
    m₂ g h * p k + m₃ * q k, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, ht⟩ := minor_facts g h k hne hgk hhk
    rw [ht]
    unfold m₂
    calc
      0 ≤ (base g h * p k + (base g h - base g k * base h k) * q k) ^ 2 := sq_nonneg _
      _ = _ := by ring
  · intro u v huv
    obtain ⟨hu, hv⟩ := huv k hgk.symm hhk.symm
    rw [core_expand g h k hne hgk hhk, hu, hv]
    ring

end Rayleigh
