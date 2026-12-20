import Rayleigh.Basic

noncomputable section

namespace Rayleigh

/-- Keeping the rows in `s` and using identity rows outside `s` extracts the principal minor. -/
theorem det_mask (A : Matrix (Fin 10) (Fin 10) ℝ) (s : Finset (Fin 10)) :
    (Matrix.diagonal (fun i => if i ∈ s then 0 else 1) +
      Matrix.diagonal (fun i => if i ∈ s then 1 else 0) * A).det =
    (A.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)).det := by
  let M : Matrix (Fin 10) (Fin 10) ℝ :=
    Matrix.diagonal (fun i => if i ∈ s then 0 else 1) +
      Matrix.diagonal (fun i => if i ∈ s then 1 else 0) * A
  have entry (i j : Fin 10) :
      M i j = if i ∈ s then A i j else if i = j then 1 else 0 := by
    by_cases hi : i ∈ s <;>
      simp [M, Matrix.add_apply, Matrix.diagonal_apply, Matrix.diagonal_mul, hi]
  have lowerLeft (i : Fin 10) (hi : i ∉ s) (j : Fin 10) (hj : j ∈ s) : M i j = 0 := by
    have hij : i ≠ j := by
      intro h
      subst j
      exact hi hj
    simp [entry, hi, hij]
  have selected : M.toSquareBlockProp (fun i => i ∈ s) =
      A.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val) := by
    apply Matrix.ext
    intro i j
    change M i.val j.val = A i.val j.val
    rw [entry, if_pos i.property]
  have complement : M.toSquareBlockProp (fun i => i ∉ s) = 1 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.one_apply]
    change M i.val j.val = (if i = j then 1 else 0)
    rw [entry, if_neg i.property]
    by_cases hij : i = j
    · subst j
      simp
    · have hval : i.val ≠ j.val := fun h => hij (Subtype.ext h)
      simp [hval, hij]
  change M.det = _
  rw [Matrix.twoBlockTriangular_det M (fun i => i ∈ s) lowerLeft,
    selected, complement, Matrix.det_one, mul_one];
    exact congrArg
      (fun f : Fintype ↥s => @Matrix.det ↥s inferInstance f ℝ inferInstance
        (A.submatrix (fun i : ↥s => i.val) (fun i : ↥s => i.val)))
      (Subsingleton.elim _ _)

end Rayleigh
