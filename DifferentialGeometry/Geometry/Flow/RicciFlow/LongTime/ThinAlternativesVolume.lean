module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BoundaryWiringG2

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.RicciFlow.LongTime Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

namespace LateCutFamily

variable {P : OrientedThreeStage.{u}} {g : P.Metric}
  {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} {slices : ℕ → RegularSlice F.observation}

theorem boundaryVolumeCollapsed_of_ambient
    (L : DifferentialGeometry.RicciFlow.LongTime.LateCutFamily F K slices) (w : ℝ)
    (hAmb : ∃ N₀ : ℕ, ∀ j, N₀ ≤ j → ∀ C i, L.thin j C i →
      ∀ p : ((L.decomposition j C).component i).Carrier,
        ENNReal.ofReal 10 <
          distanceToBoundary ((L.decomposition j C).component i) (L.metric j C i) p →
        Geometry.Riemannian.volumeCollapsedAtCurvatureScale ((slices j).componentMetric C) w
          (cutPieceMap (L.decomposition j C) i p)) :
    ∃ N : ℕ, ∀ j, N ≤ j → ∀ C i, L.thin j C i →
      boundaryVolumeCollapsed ((L.decomposition j C).component i) (L.metric j C i) w := by
  obtain ⟨N₀, hA⟩ := hAmb
  obtain ⟨N₁, hN⟩ := interior_scale_ambient L (collarNegativePlane K)
  refine ⟨max N₀ N₁, fun j hj C i hi p hD r hr0 hcr => ?_⟩
  obtain ⟨-, -, hrad, hr⟩ := hN j ((le_max_right _ _).trans hj) C i hi p hD
  rw [(hr r hr0 hcr.ge).2.1]
  exact hA j ((le_max_left _ _).trans hj) C i hi p hD r hr0 (hrad.trans hcr)

theorem hasThinVolumeGeometry_of_ambient
    (L : DifferentialGeometry.RicciFlow.LongTime.LateCutFamily F K slices) (w : ℝ)
    (hAmb : ∃ N₀ : ℕ, ∀ j, N₀ ≤ j → ∀ C i, L.thin j C i →
      ∀ p : ((L.decomposition j C).component i).Carrier,
        ENNReal.ofReal 10 <
          distanceToBoundary ((L.decomposition j C).component i) (L.metric j C i) p →
        Geometry.Riemannian.volumeCollapsedAtCurvatureScale ((slices j).componentMetric C) w
          (cutPieceMap (L.decomposition j C) i p))
    (hB : ∀ j C i, L.thin j C i →
      ((L.decomposition j C).component i).model.boundary
          ((L.decomposition j C).component i).Carrier ≠ ∅ →
        Nonempty (NearlyCuspidalBoundary ((L.decomposition j C).component i)
          (L.metric j C i) (K + 4) w)) :
    ∃ N : ℕ, ∀ j, N ≤ j → ∀ C i, L.thin j C i →
      hasThinVolumeGeometry ((L.decomposition j C).component i) (L.metric j C i) K w := by
  obtain ⟨N, hN⟩ := boundaryVolumeCollapsed_of_ambient L w hAmb
  refine ⟨N, fun j hj C i hi => ?_⟩
  have hv := hN j hj C i hi
  by_cases hb : ((L.decomposition j C).component i).model.boundary
      ((L.decomposition j C).component i).Carrier = ∅
  · refine Or.inl ⟨hb, fun p => hv p ?_⟩
    rw [distanceToBoundary_eq_top_of_boundary_empty _ _ hb p]
    exact ENNReal.ofReal_lt_top
  · exact Or.inr ⟨hB j C i hi hb, hv⟩

end LateCutFamily

end DifferentialGeometry.RicciFlow.LongTime
