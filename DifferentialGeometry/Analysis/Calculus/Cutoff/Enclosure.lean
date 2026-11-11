module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Basic

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Analysis

theorem contMDiff_indicator_comp_of_enclosure {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
    [ChartedSpace H M] {η : M → ℝ} {O : Set M} (hO : IsOpen O) {p : M}
    {L c r : ℝ} (hLO : ball p L ⊆ O) (hη : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η O)
    (hηc : Continuous η) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : ∀ s, c < |s| → ψ s = 0)
    (hr : r < L) (hcpt : IsCompact (closedBall p r))
    (hencl : ∀ x ∈ ball p L, |η x| ≤ c → dist x p ≤ r) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ ((ball p L).indicator (ψ ∘ η)) ∧
      HasCompactSupport ((ball p L).indicator (ψ ∘ η)) ∧
      tsupport ((ball p L).indicator (ψ ∘ η)) ⊆ {x | dist x p ≤ r ∧ |η x| ≤ c} := by
  set χ := (ball p L).indicator (ψ ∘ η) with hχ
  have hS : IsClosed {x : M | dist x p ≤ r ∧ |η x| ≤ c} :=
    (isClosed_le (continuous_id.dist continuous_const) continuous_const).inter
      (isClosed_le (continuous_abs.comp hηc) continuous_const)
  have hsupp : Function.support χ ⊆ {x | dist x p ≤ r ∧ |η x| ≤ c} := by
    intro x hx
    by_cases hxL : x ∈ ball p L
    · have hne : ψ (η x) ≠ 0 := by
        rw [Function.mem_support, hχ, Set.indicator_of_mem hxL] at hx
        exact hx
      have hle : |η x| ≤ c := by
        by_contra h
        exact hne (hψc _ (not_le.mp h))
      exact ⟨hencl x hxL hle, hle⟩
    · exact absurd (Set.indicator_of_notMem hxL _) hx
  have hts : tsupport χ ⊆ {x | dist x p ≤ r ∧ |η x| ≤ c} := closure_minimal hsupp hS
  refine ⟨contMDiff_of_tsupport fun x hx => ?_, ?_, hts⟩
  · have hxL : x ∈ ball p L := mem_ball.mpr ((hts hx).1.trans_lt hr)
    have hev : ψ ∘ η =ᶠ[𝓝 x] χ := by
      filter_upwards [isOpen_ball.mem_nhds hxL] with y hy
      rw [hχ, Set.indicator_of_mem hy]
    have hcomp : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (ψ ∘ η) x :=
      hψ.contMDiff.contMDiffAt.comp x
        ((hη x (hLO hxL)).contMDiffAt (hO.mem_nhds (hLO hxL)))
    exact hcomp.congr_of_eventuallyEq hev.symm
  · exact IsCompact.of_isClosed_subset hcpt (isClosed_tsupport χ)
      (hts.trans fun x hx => mem_closedBall.mpr hx.1)

end DifferentialGeometry.Analysis
