-- SPDX-License-Identifier: CC-BY-4.0
import BlockTransfer

namespace KlarnerBlockTransfer

open scoped BigOperators

/-- A chain of one-step inequalities gives a lower certificate
for the corresponding power of the transfer. -/
theorem phase_growth {I : Type*} (T : Module.End ℝ (I → ℝ))
    (monotone : Monotone T) (block : ℕ)
    (gain : ℕ → ℝ) (cert : ℕ → I → ℝ)
    (nonneg : ∀ j < block, 0 ≤ gain j)
    (step : ∀ j < block, gain j • cert (j+1) ≤ T (cert j)) :
    (∏ j ∈ Finset.range block, gain j) • cert block ≤ (T ^ block) (cert 0) := by
  have growth (n : ℕ) (bound : n ≤ block) :
      (∏ j ∈ Finset.range n, gain j) • cert n ≤ (T ^ n) (cert 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have earlier : n < block := by omega
      have positive : 0 ≤ ∏ j ∈ Finset.range n, gain j :=
        Finset.prod_nonneg fun j hj => nonneg j ((Finset.mem_range.mp hj).trans earlier)
      have scaled :
          (∏ j ∈ Finset.range n, gain j) • (gain n • cert (n + 1)) ≤
            (∏ j ∈ Finset.range n, gain j) • T (cert n) :=
        fun i => mul_le_mul_of_nonneg_left (step n earlier i) positive
      rw [Finset.prod_range_succ, ← smul_smul, pow_succ', Module.End.mul_apply]
      exact scaled.trans (by rw [← map_smul]; exact monotone (ih earlier.le))
  exact growth block le_rfl

/-- Each phase checks only the rows that attain the positive values of the
next envelope. The witnesses and the gains may vary with the phase. -/
theorem block_certificate_of_sparse_phases {I : Type*} [Preorder I]
    (T : Module.End ℝ (I → ℝ)) (monotone : Monotone T) (block : ℕ)
    (gain : ℕ → ℝ) (cert : ℕ → I → ℝ) (labels : ℕ → Finset I) (weight : ℕ → I → ℝ)
    (gainNonneg : ∀ j < block, 0 ≤ gain j)
    (certNonneg : ∀ j ≤ block, (0 : I → ℝ) ≤ cert j)
    (imageMonotone : ∀ j < block, Monotone (T (cert j)))
    (covered : ∀ j < block, ∀ s, 0 < cert (j+1) s →
      ∃ a ∈ labels j, a ≤ s ∧ cert (j+1) s = weight j a)
    (rows : ∀ j < block, ∀ a ∈ labels j, gain j * weight j a ≤ (T (cert j)) a)
    (periodic : cert block = cert 0)
    {base : ℝ} (threshold : base ^ block ≤ ∏ j ∈ Finset.range block, gain j) :
    (base ^ block) • cert 0 ≤ (T ^ block) (cert 0) := by
  have step (j : ℕ) (within : j < block) : gain j • cert (j+1) ≤ T (cert j) := by
    intro s
    by_cases pos : 0 < cert (j+1) s
    · obtain ⟨a, listed, ordered, value⟩ := covered j within s pos
      change gain j * cert (j+1) s ≤ (T (cert j)) s
      rw [value]
      exact (rows j within a listed).trans (imageMonotone j within ordered)
    · have nonneg := monotone (certNonneg j within.le)
      rw [map_zero] at nonneg
      exact (mul_nonpos_of_nonneg_of_nonpos (gainNonneg j within) (le_of_not_gt pos)).trans (nonneg s)
  have growth := phase_growth T monotone block gain cert gainNonneg step
  rw [periodic] at growth
  intro s
  exact (mul_le_mul_of_nonneg_right threshold (certNonneg 0 (Nat.zero_le block) s)).trans
    (growth s)

/-- The sparse phases can supply the block condition in the frozen target's
existing growth reduction. -/
theorem target_of_periodic_sparse_phases {I : Type*} [Preorder I]
    (T : Module.End ℝ (I → ℝ)) (monotone : Monotone T) (block : ℕ) (positive : 0 < block)
    (gain : ℕ → ℝ) (cert : ℕ → I → ℝ) (labels : ℕ → Finset I) (weight : ℕ → I → ℝ)
    (gainNonneg : ∀ j < block, 0 ≤ gain j)
    (certNonneg : ∀ j ≤ block, (0 : I → ℝ) ≤ cert j)
    (imageMonotone : ∀ j < block, Monotone (T (cert j)))
    (covered : ∀ j < block, ∀ s, 0 < cert (j+1) s →
      ∃ a ∈ labels j, a ≤ s ∧ cert (j+1) s = weight j a)
    (rows : ∀ j < block, ∀ a ∈ labels j, gain j * weight j a ≤ (T (cert j)) a)
    (periodic : cert block = cert 0)
    {L base scale : ℝ} (strict : 40025 / 10000 < base) (scalePos : 0 < scale)
    (threshold : base ^ block ≤ ∏ j ∈ Finset.range block, gain j)
    (limit : Filter.Tendsto (fun n : ℕ => fixedN37 n ^ (n : ℝ)⁻¹) Filter.atTop (nhds L))
    (i : I) (seedPositive : 0 < cert 0 i) (start : I → ℝ) (initial : scale • cert 0 ≤ start)
    (comparison : ∀ n, ((T ^ (block*n)) start) i ≤ fixedN37 (block*n)) :
    wishpool_target_prop :=
  target_of_block_transfer T monotone block positive i strict scalePos limit seedPositive initial
    (block_certificate_of_sparse_phases T monotone block gain cert labels weight
      gainNonneg certNonneg imageMonotone covered rows periodic threshold) comparison

end KlarnerBlockTransfer

#print axioms KlarnerBlockTransfer.phase_growth
#print axioms KlarnerBlockTransfer.block_certificate_of_sparse_phases
#print axioms KlarnerBlockTransfer.target_of_periodic_sparse_phases
