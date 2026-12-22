# Lower bounds from an iterated transfer

Let $T$ be a monotone linear transfer. Fix a positive block length $k$
and a base $b>4.0025$. Suppose $T^k v\ge b^k v$ for a certificate vector
$v$, and the start vector dominates a positive multiple of $v$.
Repeated application gives a lower bound at indices $kn$. A coordinate
of $v$ with positive weight supplies the positive coefficient in that
bound. If the transfer counts at that coordinate are bounded above by
the frozen plane counts, the existing root limit is at least $b$.

For a two-state example, let $T(x,y)=(2y,9x)$ and $v=(1,1)$. Then
$Tv=(2,9)$ and $T^2v=(18,18)$. For $b=21/5$, the first coordinate
fails the one-step test and $b^2=441/25<18$, so two steps suffice for
the certificate.

Lean verifies the iteration and subsequence arguments and combines
them with an assumed comparison against the frozen counts. The
actual width-27 transfer and a concrete numerical witness still
require verification. [Earlier root limit and one-step criterion](https://github.com/lean4human/L4H-20261217-062448-BBA8-KlarnerConstantStrictLowerBoundFourPointZeroZeroTwoFive/issues/2#issuecomment-7803910441) · [Width-27 rounding margin](https://github.com/lean4human/L4H-20261217-062448-BBA8-KlarnerConstantStrictLowerBoundFourPointZeroZeroTwoFive/issues/3#issuecomment-7892415693)

Compile the frozen Target.lean before checking BlockTransfer.lean.
Lean 4.35.0 verified the three statements at trust level zero with
warnings treated as errors. The original additions are shared under
CC BY 4.0.

## Sparse row checks with phase-dependent weights

For a block of $k$ steps, choose envelopes $v_0,\ldots,v_k=v_0$ and
nonnegative gains $g_0,\ldots,g_{k-1}$. If $T v_j\ge g_j v_{j+1}$ at
each step, the product of the gains supplies the block bound. For each
phase, it suffices to check the rows indexed by labels that generate
positive values of $v_{j+1}$, provided $Tv_j$ is increasing in the
state order. A label attaining the next envelope's value lies below
the state being checked. At a zero row, order preservation of the linear
transfer gives the required nonnegativity.

For example, take $T(x,y)=(2y,3x)$, $v_0=(1,0)$ and $v_1=(0,1)$.
The single positive row in each phase gives $Tv_0=(0,3)=3v_1$ and
$Tv_1=(2,0)=2v_0$. Thus $T^2v_0=6v_0$, above the threshold
$(12/5)^2=144/25$ on its positive coordinate. The first coordinate of
$Tv_0$ is zero, so this seed fails the one-step check at $12/5$.

`PeriodicSparseRows.lean` verifies the phase chain, the sparse row
criterion and its application to the conditional bound above. With the
frozen `Target.olean` and pinned Mathlib on `LEAN_PATH`, build
`BlockTransfer.lean` with `lean -t0 -DwarningAsError=true -o BlockTransfer.olean BlockTransfer.lean`,
then run `lean -t0 -DwarningAsError=true PeriodicSparseRows.lean` with
`BlockTransfer.olean` on `LEAN_PATH` as well.

[AlyciaBHZ's one-step sparse frontier row criterion](https://github.com/lean4human/L4H-20261217-062448-BBA8-KlarnerConstantStrictLowerBoundFourPointZeroZeroTwoFive/issues/3#issuecomment-7933132302),
checked 2026-12-22, inspired the per-phase row test. The Lean proof
allows the labels, weights and gains to vary by phase. Applying this to
the Klarner bound still requires a concrete periodic certificate above
4.0025 for a transfer with a verified comparison to the frozen counts.
