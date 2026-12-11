module

public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.BallMarking
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.Defs
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.LocalMaps

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

namespace OrientedBallChart

universe u

variable {M : ClosedOrientedManifold.{u} 3} (c d : OrientedBallChart M)
  (hdisj : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))

def doubleMarking : BallMarking M Bool where
  ball b := if b then d else c
  reserve_disjoint := by
    intro b e h
    cases b <;> cases e
    · exact False.elim (h rfl)
    · exact hdisj.mono_right (Set.image_mono (_root_.Metric.closedBall_subset_closedBall (by norm_num)))
    · exact hdisj.symm.mono_right (Set.image_mono (_root_.Metric.closedBall_subset_closedBall (by norm_num)))
    · exact False.elim (h rfl)

theorem doubleMarking_ballImages :
    (c.doubleMarking d hdisj).ballImages =
      c.chart '' Metric.ball 0 1 ∪ d.chart '' Metric.ball 0 1 := by
  ext x
  simp only [BallMarking.ballImages, BallMarking.ballImage, doubleMarking, mem_iUnion,
    mem_union]
  constructor
  · rintro ⟨b, hb⟩
    cases b
    · exact Or.inl hb
    · exact Or.inr hb
  · rintro (hc | hd)
    · exact ⟨false, hc⟩
    · exact ⟨true, hd⟩

include hdisj in
theorem isPathConnected_doublePunctured [ConnectedSpace M.Carrier] :
    IsPathConnected ((c.chart '' Metric.ball 0 1 ∪ d.chart '' Metric.ball 0 1)ᶜ : Set M.Carrier) := by
  rw [← c.doubleMarking_ballImages d hdisj]
  exact (c.doubleMarking d hdisj).isPathConnected_ballImages_compl

include hdisj in
theorem pathConnectedSpace_doublePunctured [ConnectedSpace M.Carrier] :
    PathConnectedSpace (c.toBallChart.DoublePunctured d.toBallChart) :=
  isPathConnected_iff_pathConnectedSpace.mp (c.isPathConnected_doublePunctured d hdisj)

end OrientedBallChart

namespace ThreeManifold.SelfAttachment

universe u

variable {M : ClosedOrientedManifold.{u} 3} [ConnectedSpace M.Carrier]
  (c d : OrientedBallChart M)
  (hdisj : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
  (a : Defs.Sphere (n := 3) ≃ₜ Defs.Sphere (n := 3))

theorem pathConnectedSpace_quotient :
    PathConnectedSpace (Defs.Quotient c.toBallChart d.toBallChart hdisj a) := by
  let _ : PathConnectedSpace (c.toBallChart.DoublePunctured d.toBallChart) :=
    c.pathConnectedSpace_doublePunctured d hdisj
  let _ : PathConnectedSpace (Defs.Sphere (n := 3)) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 zero_le_one)
  let _ : PathConnectedSpace (Icc (0 : ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  exact pathConnectedSpace_adjunctionSpace _ _

theorem connectedSpace_quotient :
    ConnectedSpace (Defs.Quotient c.toBallChart d.toBallChart hdisj a) := by
  let _ := pathConnectedSpace_quotient c d hdisj a
  infer_instance

end ThreeManifold.SelfAttachment
end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

abbrev ThreeManifold.SelfAttachment.Smooth.E3 := EuclideanSpace ℝ (Fin 3)
universe u

structure SmoothSelfAttachment {M : ConnectedClosedOrientedManifold.{u} 3}
    (c d : OrientedBallChart M.toClosedOrientedManifold)
    (hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2))
    (a : BoundaryAttachment) where
  [charts : ChartedSpace ThreeManifold.SelfAttachment.Smooth.E3 (ThreeManifold.SelfAttachment.Defs.Quotient c.toBallChart d.toBallChart hcd a.val.toHomeomorph)]
  [smooth : IsManifold (𝓡 3) ∞ (ThreeManifold.SelfAttachment.Defs.Quotient c.toBallChart d.toBallChart hcd a.val.toHomeomorph)]
  orientation : ManifoldOrientation (𝓡 3) (ThreeManifold.SelfAttachment.Defs.Quotient c.toBallChart d.toBallChart hcd a.val.toHomeomorph) 3
  core_localDiffeomorph : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
    (ThreeManifold.SelfAttachment.coreInteriorInclusion c.toBallChart d.toBallChart hcd a.val.toHomeomorph)
  band_localDiffeomorph : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
    (ThreeManifold.SelfAttachment.bandInteriorInclusion c.toBallChart d.toBallChart hcd a.val.toHomeomorph)
  lower_localDiffeomorph : ∀ z, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
    (ThreeManifold.SelfAttachment.lowerCollar c.toBallChart d.toBallChart hcd a.val.toHomeomorph) (ThreeManifold.SelfAttachment.collarZero z)
  upper_localDiffeomorph : ∀ z, IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
    (ThreeManifold.SelfAttachment.upperCollar c.toBallChart d.toBallChart hcd a.val.toHomeomorph) (ThreeManifold.SelfAttachment.collarZero z)
  core_preserves_orientation : ∀ x, Orientation.map (Fin 3)
    (core_localDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
      (M.orientation.orientation x.val) = orientation.orientation
        (ThreeManifold.SelfAttachment.coreInteriorInclusion c.toBallChart d.toBallChart hcd a.val.toHomeomorph x)

namespace SmoothSelfAttachment

variable {M : ConnectedClosedOrientedManifold.{u} 3}
  {c d : OrientedBallChart M.toClosedOrientedManifold}
  {hcd : Disjoint (c.chart '' Metric.closedBall 0 2) (d.chart '' Metric.closedBall 0 2)}
  {a : BoundaryAttachment}

def toConnectedClosedOrientedManifold (s : SmoothSelfAttachment c d hcd a) : ConnectedClosedOrientedManifold.{u} 3 where
  Carrier := ThreeManifold.SelfAttachment.Defs.Quotient c.toBallChart d.toBallChart hcd a.val.toHomeomorph
  topology := inferInstance
  charts := s.charts
  smooth := s.smooth
  hausdorff := inferInstance
  compact := inferInstance
  connected := ThreeManifold.SelfAttachment.connectedSpace_quotient c d hcd a.val.toHomeomorph
  orientation := s.orientation

end SmoothSelfAttachment
end DifferentialGeometry.Topology
