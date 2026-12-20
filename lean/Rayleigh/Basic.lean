import Mathlib

noncomputable section
namespace Rayleigh

open Matrix

def r : ℝ := 3999 / 4000
def s : ℝ := 39961 / 40000

def block (i : Fin 10) : Fin 3 := if i.val < 4 then 0 else if i.val < 7 then 1 else 2

def group (g : Fin 3) : Finset (Fin 10) := Finset.univ.filter (fun i => block i = g)

@[simp] theorem mem_group (i : Fin 10) (g : Fin 3) : i ∈ group g ↔ block i = g := by
  simp [group]

def δ (g : Fin 3) : ℝ := if g = 0 then 199 / 15992200 else 7761 / 159980000

theorem δ_pos (g : Fin 3) : 0 < δ g := by
  unfold δ
  split <;> norm_num

def base : Matrix (Fin 3) (Fin 3) ℝ := !![1, r, r; r, 1, s; r, s, 1]

def A : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j =>
  if block i = block j then (if j ≤ i then 1 else 1 - δ (block i))
  else base (block i) (block j)

def U : Matrix (Fin 10) (Fin 3) ℝ := Matrix.of fun i g => if block i = g then 1 else 0

def lower : Matrix (Fin 10) (Fin 10) ℝ := Matrix.of fun i j =>
  if block i = block j ∧ j ≤ i then δ (block i) else 0

def G (d z : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ := diagonal d + diagonal z * lower

def P (d : Fin 10 → ℝ) (g : Fin 3) : ℝ := ∏ i ∈ group g, d i

def H (d z : Fin 10 → ℝ) (g : Fin 3) : ℝ := ∏ i ∈ group g, (d i + δ g * z i)

def Q (d z : Fin 10 → ℝ) (g : Fin 3) : ℝ := (H d z g - P d g) / δ g

def core (p q : Fin 3 → ℝ) : ℝ := (diagonal p + base * diagonal q).det

def valid (d z : Fin 10 → ℝ) : Prop := ∀ i, 0 < d i + δ (block i) * z i

def bump (x : Fin 10 → ℝ) (i : Fin 10) : Fin 10 → ℝ := Function.update x i (x i + 1)

end Rayleigh
