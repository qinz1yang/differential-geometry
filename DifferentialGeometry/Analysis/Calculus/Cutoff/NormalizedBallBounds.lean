module

public import DifferentialGeometry.Analysis.Calculus.Cutoff.LocalizedNormalizedBallCutoffs

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped BigOperators NNReal ContDiff Topology
open Set Metric

namespace DifferentialGeometry.Analysis
universe u

theorem exists_uniform_normalized_ball_cutoff_bounds
    (N : ℕ) (Λ : ℝ≥0) :
    ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (m : ℕ) (I : Set H) (hI : I.Finite) (ρ : H → ℝ) (U : Set H) (r : ℝ),
        IsOpen U →
        (∀ i ∈ I, 0 < ρ i) →
        0 < r →
        ((I ∩ {i | (closedBall i (2 * ρ i) ∩ U).Nonempty}).ncard ≤ N) →
        (∀ i ∈ I, (closedBall i (2 * ρ i) ∩ U).Nonempty → r ≤ Λ * ρ i) →
        (∀ y ∈ U, ∃ i ∈ I, dist y i ≤ ρ i) →
        ∀ j ≤ m, ∀ x ∈ U,
          (∑ i ∈ hI.toFinset, ‖iteratedFDeriv ℝ j
            (fun y => ballCutoff i (ρ i) (2 * ρ i) y /
              (∑ k ∈ hI.toFinset, ballCutoff k (ρ k) (2 * ρ k) y)) x‖) ≤
            B m / r ^ j := by
  classical
  choose B hB hbound using fun m : ℕ =>
    exists_bound_iteratedFDeriv_normalized_ballCutoffs_of_active_card_le.{u, u} m N Λ
  refine ⟨B, hB, ?_⟩
  intro H _ _ m I hI ρ U r hU hρ hr hactive hscale hcover j hjm x hx
  have hcard : (((hI.toFinset : Set H) ∩
      {i | (closedBall i (2 * ρ i) ∩ U).Nonempty}).ncard ≤ N) := by
    simpa only [hI.coe_toFinset] using hactive
  have hρ' : ∀ i ∈ hI.toFinset, 0 < ρ i := by
    intro i hi
    exact hρ i (hI.mem_toFinset.mp hi)
  have hsc : ∀ i ∈ hI.toFinset,
      (closedBall i (2 * ρ i) ∩ U).Nonempty → r ≤ Λ * ρ i := by
    intro i hi
    exact hscale i (hI.mem_toFinset.mp hi)
  have hcov : ∀ y ∈ U, ∃ i ∈ hI.toFinset, dist y i ≤ ρ i := by
    intro y hy
    obtain ⟨i, hi, hdist⟩ := hcover y hy
    exact ⟨i, hI.mem_toFinset.mpr hi, hdist⟩
  have h := hbound m H H hI.toFinset (fun i => i) ρ U hU hcard hρ' r hr hsc hcov j hjm x hx
  simpa only [hI.coe_toFinset] using h

end DifferentialGeometry.Analysis
