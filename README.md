# A recursive characterization of Rayleigh matrices

Siyuan Li

The [paper](main.pdf) and its [LaTeX source](main.tex) give a finite recursive answer to
[Question 3.3 of Borcea, Brändén and Liggett](https://arxiv.org/pdf/0707.2340v2#page=17)
for complex P-matrices. At a cut, a single extra coordinate on either side encodes the effect of all diagonal perturbations on the opposite side. An irreducible matrix without a cut passes the test exactly when it is diagonally similar to a Hermitian matrix or to a real matrix satisfying a coefficient sign condition on its opposite cofactors.

## Two examples

A ten-dimensional example has a Rayleigh generating polynomial that fails log-concavity in the positive orthant. Its homogenization fails the Lorentzian condition. In a separate example of order thirteen, the probability of including a particular coordinate decreases when one conditions on rank five instead of rank four. Neither example resolves Question 3.1 on ultra-log-concavity of the rank sequence.

For general Rayleigh measures, a drop in the probability of including one coordinate appeared in [Borcea, Brändén and Liggett, Counterexample 2](https://arxiv.org/pdf/0707.2340v2#page=43) and [Kahn and Neiman, Theorem 28 and Proposition 29](https://arxiv.org/pdf/0712.3507v3#page=13). Those examples assign zero weight to some subsets. The thirteen-dimensional example here comes from complementary principal minors of a P-matrix and assigns strictly positive weight to every subset.

## Verification

The [Lean 4 project](lean/README.md) concerns the specific matrix $A$ used in the ten-dimensional construction. The [main theorem](lean/Rayleigh.lean) states strict positivity of all principal minors, normalization, the Rayleigh inequalities on the nonnegative orthant and the exact negative quadratic certificate. The paper explains how inversion gives the measure with a non-Lorentzian homogenization. The recursive classification and the example in dimension thirteen are paper proofs.

To check the files and rebuild with GNU Coreutils, pdfLaTeX, Elan, Git and network access, run the following commands at the repository root.

~~~sh
sha256sum -c SHA256SUMS
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex
cd lean
sha256sum -c SHA256SUMS
lake exe cache get
lake build Rayleigh
lake env lean Audit.lean
~~~

The PDF build uses the AMS packages, geometry and hyperref. A new build can change the PDF metadata. The [audit](lean/Audit.lean) prints the definitions, theorem type and axiom dependencies.

## Disclosure

Siyuan Li set the research goals and acceptance criteria. OpenAI Codex with GPT models developed the proofs, wrote the manuscript and Lean code, and conducted the internal reviews. There has been no independent human verification.
