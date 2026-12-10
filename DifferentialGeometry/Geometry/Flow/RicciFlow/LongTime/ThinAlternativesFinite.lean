module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BoundaryWiringG2

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_negative_plane_of_nearlyCuspidal {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
    (B : NearlyCuspidalBoundary W g (K + 4) (1 / 10000)) :
    ∃ q, ¬ SectionalBoundedBelowAt g q (-(1 / 81 : ℝ)) := by
  let e := B.collar ⟨0, B.count_pos⟩
  let t : Torus := (1, 1)
  have hz : ((t, halfSpacePoint 1 zero_le_one) : CuspHalfSpace) ∈ cuspDomain := by
    change (1 : ℝ) < cuspDepth
    norm_num [cuspDepth]
  exact ⟨_, not_sectionalBoundedBelowAt_collar e (by omega) le_rfl _ hz
    (by change (0 : ℝ) < 1; norm_num)⟩

theorem curvatureRadius_ne_top_of_nearlyCuspidal {W : CompactCarrier.{u}}
    [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
    (B : NearlyCuspidalBoundary W g (K + 4) (1 / 10000)) (p : W.Carrier) :
    DifferentialGeometry.Geometry.Curvature.CurvatureRadius.curvatureRadius g p ≠ ⊤ := by
  obtain ⟨q, hq⟩ := exists_negative_plane_of_nearlyCuspidal B
  refine DifferentialGeometry.Geometry.Curvature.CurvatureRadius.curvatureRadius_ne_top_of_not_sectionalBoundedBelow (fun h => hq ?_) p
  exact (h q).mono (by norm_num)

theorem _root_.DifferentialGeometry.Topology.TorusDecomposition.component_connected
    {M : ConnectedClosedOrientedManifold.{u} 3} (D : TorusDecomposition M)
    (i : Fin D.components.count) : ConnectedSpace (D.component i).Carrier :=
  D.components.connected i

theorem finite_scales_field {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M) (K : ℕ)
    (metric : (i : Fin D.components.count) →
      SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (thin : Fin D.components.count → Prop)
    (hcases : ∀ i, thin i →
      Nonempty (NearlyCuspidalBoundary (D.component i) (metric i) (K + 4) (1 / 10000)) ∨
        ¬ SectionalBoundedBelow (metric i) 0) :
    ∀ i, thin i → ∀ p, DifferentialGeometry.Geometry.Curvature.CurvatureRadius.curvatureRadius (metric i) p ≠ ⊤ := by
  intro i hi p
  have := D.component_connected i
  rcases hcases i hi with hB | h
  · obtain ⟨B⟩ := hB
    exact curvatureRadius_ne_top_of_nearlyCuspidal B p
  · exact DifferentialGeometry.Geometry.Curvature.CurvatureRadius.curvatureRadius_ne_top_of_not_sectionalBoundedBelow h p

theorem finite_scales_of_early_false {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M)
    (metric : (i : Fin D.components.count) →
      SmoothRiemannianMetric (D.component i).model (D.component i).Carrier) :
    ∀ i, (fun _ : Fin D.components.count => False) i → ∀ p, DifferentialGeometry.Geometry.Curvature.CurvatureRadius.curvatureRadius (metric i) p ≠ ⊤ :=
  fun _ h => h.elim

end DifferentialGeometry.RicciFlow.LongTime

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

variable {P : EventData.OrientedThreeStage.{u}} {g : P.Metric}
  {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ} {slices : ℕ → RegularSlice F.observation}

theorem boundaryVolumeCollapsed_of_ambient
    (L : DifferentialGeometry.RicciFlow.LongTime.LateCutFamily F K slices) (w : ℝ)
    (hAmb : ∃ N₀ : ℕ, ∀ j, N₀ ≤ j → ∀ C i, L.thin j C i →
      ∀ p : ((L.decomposition j C).component i).Carrier,
        ENNReal.ofReal 10 <
          distanceToBoundary ((L.decomposition j C).component i) (L.metric j C i) p →
        CurvatureRadius.VolumeScale.volumeCollapsedAtCurvatureScale ((slices j).componentMetric C) w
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
        CurvatureRadius.VolumeScale.volumeCollapsedAtCurvatureScale ((slices j).componentMetric C) w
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
