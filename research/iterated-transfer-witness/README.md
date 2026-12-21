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
