module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.UniversalKappaGap
public import DifferentialGeometry.Topology.Manifold.WorldBridges

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open CanonicalNeighborhood CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

variable (F : PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

def universalNormalizedFlow {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa F) {t : ℝ} (ht : t ≤ 0) (p : F.M) :
    PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval :=
  curvatureNormalizedFlow F hF.carrier_eq hF.regular_eq t (F.S.scalar t p)
    (ancientKappa_scalar_pos F hF ht p) ht p

theorem universalNormalizedFlow_isAncientKappaSolution {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa F) {t : ℝ} (ht : t ≤ 0) (p : F.M) :
    IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa (universalNormalizedFlow F hF ht p) :=
  isAncientKappaSolution_curvatureNormalizedFlow F hF t (F.S.scalar t p)
    (ancientKappa_scalar_pos F hF ht p) ht p rfl

theorem universalNormalizedFlow_scalarAtBase {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa F) {t : ℝ} (ht : t ≤ 0) (p : F.M) :
    PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (universalNormalizedFlow F hF ht p) 1 :=
  curvatureNormalizedFlow_scalar_base F hF.carrier_eq hF.regular_eq t (F.S.scalar t p)
    (ancientKappa_scalar_pos F hF ht p) ht p rfl

theorem universalNormalizedFlow_not_isShrinkingSphericalSpaceFormFlow {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa F)
    (hnotround : ¬ IsShrinkingSphericalSpaceFormFlow (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F)
    {t : ℝ} (ht : t ≤ 0) (p : F.M) :
    ¬ IsShrinkingSphericalSpaceFormFlow (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (universalNormalizedFlow F hF ht p) := by
  intro hround
  exact hnotround (round_of_curvatureNormalizedFlow_round F Topology.Manifold.finrank_threeSpace_eq_three
    hF.connected t (F.S.scalar t p)
    (ancientKappa_scalar_pos F hF ht p) ht p hround)

theorem universalNormalizedFlow_isAncientKappaSolution_universal {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa F)
    (hnotround : ¬ IsShrinkingSphericalSpaceFormFlow (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) F)
    {t : ℝ} (ht : t ≤ 0) (p : F.M) :
    IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) universalKappaConstant
      (universalNormalizedFlow F hF ht p) := by
  rcases ancientKappaThree_universal_kappa_gap (universalNormalizedFlow F hF ht p)
    (universalNormalizedFlow_isAncientKappaSolution F hF ht p) Topology.Manifold.finrank_threeSpace_eq_three with
    hround | huniversal
  · exact absurd hround
      (universalNormalizedFlow_not_isShrinkingSphericalSpaceFormFlow F hF hnotround ht p)
  · exact huniversal

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
