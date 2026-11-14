module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.StaticInterfaceApplications
public import DifferentialGeometry.Geometry.Collapse.LocalExport.StaticInterfaceBoundary

@[expose] public section

open DifferentialGeometry.RicciFlow.Surgery.Topology

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse
universe u

theorem exists_threshold_fixed_family_rawGraph (K : ℕ) (ι : Type*) [Finite ι]
    (W : ι → CompactCarrier.{u}) [∀ i, ConnectedSpace (W i).Carrier]
    (g : (i : ι) → SmoothRiemannianMetric (W i).model (W i).Carrier)
    (static : ∀ A : ℝ → ℝ, (∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) →
      ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
        ∀ (V : CompactCarrier.{u}) [ConnectedSpace V.Carrier]
          (h : SmoothRiemannianMetric V.model V.Carrier),
          staticCollapseHypotheses V h K A w₀ → Nonempty (RawGraphPresentation V)) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      (∀ i : ι, (W i).model.boundary (W i).Carrier = ∅ →
        (∀ p, volumeCollapsedAtCurvatureScale (g i) w₀ p) →
        Nonempty (RawGraphPresentation (W i))) ∧
      (∀ (i : ι) (B : NearlyCuspidalBoundary (W i) (g i) K w₀),
        boundaryVolumeCollapsed (W i) (g i) w₀ →
        ∃ G : RawGraphPresentation (W i), ∃ e : Fin B.count ≃ Fin G.externalCount,
          ∀ k, Set.range (G.external.torusMap (e k)) = B.component k) := by
  obtain ⟨w₀, hw₀, hwc, hclosed, hboundary⟩ := exists_threshold_components_rawGraph K
    (fun _ => ι) (fun _ i => W i) (fun _ i => g i) (eventual_bound_of_fixed_family K ι W g) static
  exact ⟨w₀, hw₀, hwc, fun i => hclosed 0 i, fun i => hboundary 0 i⟩

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

end DifferentialGeometry.RicciFlow.LongTime
