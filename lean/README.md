# A ten-dimensional Rayleigh matrix with an indefinite quadratic form

The entry point [`Rayleigh.counterexample`](Rayleigh.lean) verifies the
order-ten example over the reals. Every principal minor is strictly
positive. The probability generating function built from complementary
principal minors satisfies every Rayleigh inequality on the closed
nonnegative orthant. The matrix $W_{ij}=A_{ij}A_{ji}$ has a negative
quadratic form on an explicit vector of sum zero, so the same vector also
excludes positive semidefiniteness of $W-J/10$, where $J$ is all ones.

This result concerns a strengthening of the rank inequalities. The
ultra-log-concavity question of Borcea, Brändén and Liggett (Question 3.1)
remains open here. The implications for the Hessian and Lorentzian
polynomials are discussed in the manuscript. The Lean statement ends at
the explicit quadratic certificate.

## Proof map

- [Basic](Rayleigh/Basic.lean) defines the matrix with index type
  `Fin 10`, ordered in blocks of sizes 4, 3 and 3. Its diagonal and
  lower triangle within each block are 1. Its strict upper triangle
  there is $1-\delta_g$. [Tri](Rayleigh/Tri.lean) solves a triangular
  system. [Det](Rayleigh/Det.lean) uses it to evaluate
  $\det(\operatorname{diag}(d)+\operatorname{diag}(z)A)$ by a
  three-by-three determinant.
- [Mask](Rayleigh/Mask.lean) selects any principal submatrix with
  complementary binary masks. [Core](Rayleigh/Core.lean) proves
  positivity and the one-block and two-block formulas for the reduced
  determinant. [Positive](Rayleigh/Positive.lean) applies positivity
  both to the masks and to nonnegative diagonal fields.
- [Shift](Rayleigh/Shift.lean) separates individual coordinates from
  the block products. [Pairs](Rayleigh/Pairs.lean) proves the
  four-point inequalities for pairs of different coordinates in the
  same block and in distinct blocks.
- [Expansion](Rayleigh/Expansion.lean) identifies the determinant with
  the complementary-minor generating function before normalization.
  [Deriv](Rayleigh/Deriv.lean) uses real derivatives along coordinate
  lines. Affineness in each variable converts the four-point inequalities
  into the mixed-derivative inequalities. The repeated-coordinate case
  follows from the vanishing second derivative.
- [Certificate](Rayleigh/Certificate.lean) evaluates the quadratic
  form exactly at the vector with blockwise entries $-1/2,1/3,1/3$.
  [Rayleigh.lean](Rayleigh.lean) assembles the theorem, including the
  positivity and normalization of the weights.

## Rebuild

[Lean 4.33.1](lean-toolchain), [Mathlib](lakefile.toml) and its
[dependencies](lake-manifest.json) are pinned. With Elan, Git, network
access and GNU Coreutils, run these commands from this directory.

~~~sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Rayleigh
lake env lean Audit.lean
~~~

[Audit.lean](Audit.lean) prints the main definitions, theorem types and
axiom dependencies. The only expected axioms are `propext`,
`Classical.choice` and `Quot.sound`.
