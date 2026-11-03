module

public import DifferentialGeometry.Geometry.Collapse.Inhabitants.DoubleCuspBoundaryInst
public import DifferentialGeometry.Geometry.Collapse.StaticCounterexamples

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

theorem exists_doubleCusp_boundary_sequence (K : ℕ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (W : ℕ → CompactCarrier.{0}) (_ : ∀ n, ConnectedSpace (W n).Carrier)
      (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
      (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δ₀ (n + 1))),
      ∀ n, (B n).count = 2 := by
  have hmem (n : ℕ) : ∃ (a : ℝ) (ha : 0 < a)
      (B : NearlyCuspidalBoundary annulusCircleCarrier.{0} (doubleCuspMetric.{0} a ha) K
        (boundaryCounterexampleRatio δ₀ (n + 1))), B.count = 2 := by
    obtain ⟨a, ha, _, B, hc, _⟩ := exists_doubleCuspNearlyCuspidalBoundary.{0} K
      (boundaryCounterexampleRatio_pos hδ₀ (Nat.le_add_left 1 n))
    exact ⟨a, ha, B, hc⟩
  choose a ha B hc using hmem
  exact ⟨fun _ => annulusCircleCarrier.{0}, fun _ => connectedSpace_productSet (Or.inl rfl),
    fun n => doubleCuspMetric.{0} (a n) (ha n), B, hc⟩

end DifferentialGeometry.Geometry.Collapse
