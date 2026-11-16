module

public import DifferentialGeometry.Geometry.Collapse.Inhabitants.DoubleCuspStandingSequenceInst
public import DifferentialGeometry.Geometry.Collapse.StaticCounterexamples

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Geometry.Collapse

theorem exists_doubleCusp_standing_sequence_ratio (K : ℕ) :
    ∃ A : ℝ → ℝ, (∀ w, 0 < A w) ∧ ∀ δ₀ : ℝ, 0 < δ₀ →
      ∃ (W : ℕ → CompactCarrier.{0}) (_ : ∀ n, ConnectedSpace (W n).Carrier)
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))),
        (∀ n, (B n).count = 2) ∧
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δ₀ (n + 1))) ∧
        ∀ n, Riemannian.curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δ₀ (n + 1)) := by
  obtain ⟨A, hA, hseq⟩ := exists_doubleCusp_standing_sequence.{0} K
  refine ⟨A, hA, fun δ₀ hδ₀ => ?_⟩
  obtain ⟨a, ha, B, hc, hvol, hder⟩ := hseq (fun n => boundaryCounterexampleRatio δ₀ (n + 1))
    (fun n => boundaryCounterexampleRatio_pos hδ₀ (Nat.le_add_left 1 n))
  exact ⟨fun _ => annulusCircleCarrier.{0}, fun _ => connectedSpace_productSet (Or.inl rfl),
    fun n => doubleCuspMetric.{0} (a n) (ha n), B, hc, hvol, hder⟩

end DifferentialGeometry.Geometry.Collapse
