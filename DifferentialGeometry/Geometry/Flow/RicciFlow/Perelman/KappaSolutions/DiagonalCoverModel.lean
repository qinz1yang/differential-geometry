module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderCoverScalarNormalization
public import DifferentialGeometry.Geometry.Metric.Cylinder.ShrinkingCylinderMetric
public import DifferentialGeometry.Geometry.Metric.Pullback.LocalComposition
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

section

set_option autoImplicit false


open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood
open DifferentialGeometry.Topology.Manifold.Background

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem ShrinkingCylinderCover.exists_diagonal_shrinking_model
    (P : PointedFlowData.{u, 0, 0} ThreeModel Neck.ancientTimeInterval)
    (C : ShrinkingCylinderCover P) (hdiagonal : C.DiagonalModel)
    (hbase : PointedFlowScalarAtBase P 1) :
    ∃ d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₘ⟮DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel, ThreeModel⟯ P.M,
      (∀ p : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder, d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p) = C.projection p) ∧
      ∀ t : ℝ, ∀ ht : t ≤ 0,
        localPullMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (P.S.metric t) d)
          DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph =
            Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num)) := by
  obtain ⟨d, hd⟩ := hdiagonal.1
  have hprojection (p : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) :
      d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p) = C.projection p := hd p
  have hcomp : (d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient → P.M) ∘
      DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap = C.projection := funext hprojection
  refine ⟨d, hprojection, ?_⟩
  intro t ht
  have hmetric : localPullMetric (P.S.metric t) C.projection C.projection_local =
      Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro z V W
    have hpull := localPullMetric_inner (P.S.metric t) C.projection C.projection_local z V W
    have hh := C.projection_metric t ht z.1 z.2 V.1 W.1 V.2 W.2
    rw [C.extinctionTime_eq_one_of_scalar_at_base_one hbase] at hh
    exact hpull.trans (hh.trans (Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner t _ z.1 z.2 V.1 W.1 V.2 W.2).symm)
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_localPullMetric]
  have hcompose := localPullMetric_comp (P.S.metric t) d DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
    d.isLocalDiffeomorph DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph
    (isLocalDiffeomorph_comp d.isLocalDiffeomorph DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph)
  rw [hcompose]
  simpa only [hcomp] using hmetric

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions


end
