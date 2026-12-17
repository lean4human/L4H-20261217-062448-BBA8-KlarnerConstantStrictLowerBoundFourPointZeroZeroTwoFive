# The strict lower bound for Klarner’s constant

## Original statement

Prove that $t(n)^{1/n}$ has a limit $\lambda$ satisfying $4.0025<\lambda$.

## Source or original work

Barequet, Rote and Shalah obtained a certified lower bound of 4.00253176 in the cited conference paper. TOPP records the weaker strict bound.

## Definitions and assumptions

Let $t(n)$ count edge-connected sets of $n\ge1$ unit grid squares up to translation. Allow holes. Rotations and reflections give separate classes unless a translation identifies the shapes.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Counting Polyominoes

https://raw.githubusercontent.com/edemaine/topp/a60f0f12450cbb508a86c6608fe88c4dc8774553/Problems/P.000037

File SHA-256: 2adc145af6f3aa6d52bb409ae407edd5dd87185fa923755bccac5a376225549a

Problem 37, Partial and Related Results, strict lower bound

Currently it is known that $4.0025 < \lambda \le 4.5238$,
while the precise value of $\lambda$ remains open
(empirically $\lambda \approx 4.0626$).
Barequet, Rote, and Shalah~\cite{brs-lambda4-16} proved the lower bound
$\lambda > 4.0025$.
