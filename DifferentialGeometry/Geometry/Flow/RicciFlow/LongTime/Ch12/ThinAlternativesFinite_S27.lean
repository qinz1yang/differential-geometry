import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.BoundaryWiringG2_S16
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutGeometry

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_negative_plane_of_nearlyCuspidal_S27 {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
    (B : NearlyCuspidalBoundary W g (K + 4) (1 / 10000)) :
    ∃ q, ¬ SectionalBoundedBelowAt g q (-(1 / 81 : ℝ)) := by
  let e := B.collar ⟨0, B.count_pos⟩
  let t : Torus := (1, 1)
  have hz : ((t, halfSpacePoint 1 zero_le_one) : CuspHalfSpace) ∈ cuspDomain := by
    change (1 : ℝ) < cuspDepth
    norm_num [cuspDepth]
  exact ⟨_, not_sectionalBoundedBelowAt_collar_S16 e (by omega) le_rfl _ hz
    (by change (0 : ℝ) < 1; norm_num)⟩

theorem curvatureRadius_ne_top_of_not_nonneg_S27 {W : CompactCarrier.{u}}
    [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
    (h : ¬ SectionalBoundedBelow g 0) (p : W.Carrier) : curvatureRadius g p ≠ ⊤ :=
  fun htop => h ((curvatureRadius_eq_top_iff p).mp htop)

theorem curvatureRadius_ne_top_of_nearlyCuspidal_S27 {W : CompactCarrier.{u}}
    [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
    (B : NearlyCuspidalBoundary W g (K + 4) (1 / 10000)) (p : W.Carrier) :
    curvatureRadius g p ≠ ⊤ := by
  obtain ⟨q, hq⟩ := exists_negative_plane_of_nearlyCuspidal_S27 B
  refine curvatureRadius_ne_top_of_not_nonneg_S27 (fun h => hq ?_) p
  exact (h q).mono (by norm_num)

theorem _root_.DifferentialGeometry.Topology.TorusDecomposition.component_connected_S27
    {M : ConnectedClosedOrientedManifold.{u} 3} (D : TorusDecomposition M)
    (i : Fin D.components.count) : ConnectedSpace (D.component i).Carrier :=
  D.components.connected i

theorem finite_scales_field_S27 {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M) (K : ℕ)
    (metric : (i : Fin D.components.count) →
      SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (thin : Fin D.components.count → Prop)
    (hcases : ∀ i, thin i →
      Nonempty (NearlyCuspidalBoundary (D.component i) (metric i) (K + 4) (1 / 10000)) ∨
        ¬ SectionalBoundedBelow (metric i) 0) :
    ∀ i, thin i → ∀ p, curvatureRadius (metric i) p ≠ ⊤ := by
  intro i hi p
  have := D.component_connected_S27 i
  rcases hcases i hi with hB | h
  · obtain ⟨B⟩ := hB
    exact curvatureRadius_ne_top_of_nearlyCuspidal_S27 B p
  · exact curvatureRadius_ne_top_of_not_nonneg_S27 h p

theorem finite_scales_of_early_false_S27 {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M)
    (metric : (i : Fin D.components.count) →
      SmoothRiemannianMetric (D.component i).model (D.component i).Carrier) :
    ∀ i, (fun _ : Fin D.components.count => False) i → ∀ p, curvatureRadius (metric i) p ≠ ⊤ :=
  fun _ h => h.elim

end DifferentialGeometry.RicciFlow.LongTime
