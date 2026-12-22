-- SPDX-License-Identifier: CC-BY-4.0
import Target
import Mathlib

open Filter Topology

namespace KlarnerBlockTransfer

/-- A lower certificate for a power of the transfer bounds its iterates
at positive multiples of the block length. -/
theorem block_growth {I : Type*} (T : Module.End ℝ (I → ℝ))
    (monotone : Monotone T) (block : ℕ) {base scale : ℝ}
    (baseNonneg : 0 ≤ base) (scaleNonneg : 0 ≤ scale)
    {start certificate : I → ℝ}
    (initial : scale • certificate ≤ start)
    (step : (base ^ block) • certificate ≤ (T ^ block) certificate) (n : ℕ) :
    (scale * base ^ (block * n)) • certificate ≤ (T ^ (block * n)) start := by
  let U := T ^ block
  have monoU : Monotone U := by
    rw [show ⇑U = T^[block] from Module.End.coe_pow T block]
    exact monotone.iterate _
  have growth (m : ℕ) : (scale * (base ^ block) ^ m) • certificate ≤ (U ^ m) start := by
    induction m with
    | zero => simpa using initial
    | succ m ih =>
      let weight := scale * (base ^ block) ^ m
      have nonneg : 0 ≤ weight := mul_nonneg scaleNonneg
        (pow_nonneg (pow_nonneg baseNonneg _) _)
      rw [pow_succ, ← mul_assoc, ← smul_smul, pow_succ', Module.End.mul_apply]
      change weight • ((base ^ block) • certificate) ≤ U ((U ^ m) start)
      have scaled : weight • ((base ^ block) • certificate) ≤ weight • (U certificate) :=
        fun i => mul_le_mul_of_nonneg_left (step i) nonneg
      exact scaled.trans (by rw [← map_smul]; exact monoU ih)
  simpa only [U, pow_mul] using growth n

/-- A lower envelope on an infinite arithmetic subsequence suffices when
the full positive-root sequence has a limit. -/
theorem limit_of_block_envelope (counts : ℕ → ℝ) {L base scale : ℝ} {block : ℕ}
    (basePos : 0 < base) (scalePos : 0 < scale) (blockPos : 0 < block)
    (limit : Tendsto (fun n : ℕ => counts n ^ (n : ℝ)⁻¹) atTop (𝓝 L))
    (bound : ∀ n : ℕ, 0 < n → scale * base ^ (block * n) ≤ counts (block * n)) :
    base ≤ L := by
  have subsequence : Tendsto (fun n : ℕ => block * n) atTop atTop := by
    refine tendsto_atTop.2 fun k => eventually_atTop.2 ⟨k, fun n hn => ?_⟩
    exact hn.trans (by simpa using Nat.mul_le_mul_right n blockPos)
  have inverseLimit : Tendsto (fun n : ℕ => ((block * n : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp subsequence
  have factorLimit : Tendsto (fun n : ℕ =>
      Real.exp (Real.log scale * ((block * n : ℕ) : ℝ)⁻¹) * base) atTop (𝓝 base) := by
    simpa using ((Real.continuous_exp.continuousAt.tendsto.comp
      (inverseLimit.const_mul (Real.log scale))).mul_const base)
  apply le_of_tendsto_of_tendsto factorLimit (limit.comp subsequence)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n positive
  let m := block * n
  have mPos : 0 < (m : ℝ) := by exact_mod_cast Nat.mul_pos blockPos positive
  have termPos : 0 < scale * base^m := mul_pos scalePos (pow_pos basePos m)
  have comparison := Real.rpow_le_rpow termPos.le (bound n positive) (inv_nonneg.mpr mPos.le)
  have cancel : (m : ℝ) * Real.log base * (m : ℝ)⁻¹ = Real.log base := by
    calc
      _ = ((m : ℝ) * (m : ℝ)⁻¹) * Real.log base := by ring
      _ = _ := by rw [mul_inv_cancel₀ mPos.ne', one_mul]
  change (scale * base^m) ^ (m : ℝ)⁻¹ ≤ counts m ^ (m : ℝ)⁻¹ at comparison
  rw [Real.rpow_def_of_pos termPos, Real.log_mul scalePos.ne' (pow_pos basePos m).ne',
    Real.log_pow, add_mul, cancel, Real.exp_add, Real.exp_log basePos] at comparison
  exact comparison

/-- A block certificate and a comparison with the frozen counts imply the
strict target once the root limit has been established. -/
theorem target_of_block_transfer {I : Type*} (T : Module.End ℝ (I → ℝ))
    (monotone : Monotone T) (block : ℕ) (blockPos : 0 < block) (i : I)
    {L base scale : ℝ} (strict : 40025 / 10000 < base) (scalePos : 0 < scale)
    (limit : Tendsto (fun n : ℕ => fixedN37 n ^ (n : ℝ)⁻¹) atTop (𝓝 L))
    {start certificate : I → ℝ} (reachablePositive : 0 < certificate i)
    (initial : scale • certificate ≤ start)
    (step : (base ^ block) • certificate ≤ (T ^ block) certificate)
    (comparison : ∀ n, ((T ^ (block * n)) start) i ≤ fixedN37 (block * n)) :
    wishpool_target_prop := by
  have basePos : 0 < base := lt_trans (by norm_num) strict
  have bound (n : ℕ) (_ : 0 < n) :
      (scale * certificate i) * base ^ (block * n) ≤ fixedN37 (block * n) := by
    have h := (block_growth T monotone block basePos.le scalePos.le initial step n i).trans
      (comparison n)
    change (scale * base ^ (block * n)) * certificate i ≤ _ at h
    simpa only [mul_assoc, mul_comm (certificate i)] using h
  have lower := limit_of_block_envelope fixedN37 basePos (mul_pos scalePos reachablePositive)
    blockPos limit bound
  exact ⟨L, limit, strict.trans_le lower⟩

end KlarnerBlockTransfer

#print axioms KlarnerBlockTransfer.block_growth
#print axioms KlarnerBlockTransfer.limit_of_block_envelope
#print axioms KlarnerBlockTransfer.target_of_block_transfer
