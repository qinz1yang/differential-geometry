module

public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

theorem contDiffOn_comp_of_chart_transport {H E : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : H →L[ℝ] E} {Z P W : Set H} {φ : E → H} {Θ : H → H} {r : ℝ}
    (hφ : ContDiffOn ℝ ∞ φ (ball 0 r))
    (hφZ : MapsTo φ (ball 0 r) Z)
    (hκφ : ∀ b ∈ ball 0 r, κ (φ b) = b)
    (hΘ : ∀ w ∈ Z, ContDiffAt ℝ ∞ Θ w)
    (hΘZ : MapsTo Θ Z (W ∩ P))
    (hκΘ : ∀ w ∈ Z, κ (Θ w) = κ w)
    (hκball : ∀ y ∈ W ∩ P, κ y ∈ ball 0 r)
    (hΘφ : ∀ y ∈ W ∩ P, Θ (φ (κ y)) = y) :
    ContDiffOn ℝ ∞ (Θ ∘ φ) (ball 0 r) ∧
      (∀ b ∈ ball 0 r, Θ (φ b) ∈ W ∩ P ∧ κ (Θ (φ b)) = b) ∧
      ∀ y ∈ W ∩ P, κ y ∈ ball 0 r ∧ Θ (φ (κ y)) = y := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    exact (hΘ (φ b) (hφZ hb)).comp_contDiffWithinAt b (hφ b hb)
  · intro b hb
    exact ⟨hΘZ (hφZ hb), (hκΘ (φ b) (hφZ hb)).trans (hκφ b hb)⟩
  · intro y hy
    exact ⟨hκball y hy, hΘφ y hy⟩

end DifferentialGeometry.Topology.Manifold
