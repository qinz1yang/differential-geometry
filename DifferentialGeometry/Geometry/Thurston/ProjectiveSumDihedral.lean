module

public import DifferentialGeometry.Geometry.Thurston.ProjectiveSumDihedralChart
public import DifferentialGeometry.Geometry.Thurston.SphericalProductDihedralQuotient
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Composition
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.ThreeManifold.AntipodalPresentation
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.ChoiceIndependence
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.ConnectingCylinder
public import DifferentialGeometry.Topology.UniformSpace.Periodic
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.ProjectiveSumDihedral

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Filter
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.SphericalProduct

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S2" => Metric.sphere (0 : E3) 1
local notation "S3" => Metric.sphere (0 : E4) 1
local notation "CM" => SpatialNeckCylinderModel

universe u

namespace DihedralChart

variable {X : ConnectedClosedOrientedManifold.{u} 3} (D : DihedralChart X)

def presentation : CylinderQuotientPresentation (dihedralGroup 0 (1 / 2)) D.sum.Carrier where
  proj := D.projection
  isLocalDiffeomorph := D.isLocalDiffeomorph_projection
  surjective := D.projection_surjective
  fibres := D.projection_eq_iff

end DihedralChart

def projectiveThreeSpaceAntipodalPresentation :
    AntipodalSpherePresentation projectiveThreeSpaceLift.{u}.Carrier where
  proj x := ClosedOrientedManifold.uliftDiffeomorph.{0, u}
    SphericalSpaceFormGroup.antipodal.manifold.toClosedOrientedManifold
    (SphericalSpaceFormGroup.antipodal.projection x)
  isLocalDiffeomorph := DifferentialGeometry.isLocalDiffeomorph_comp
    (N := SphericalSpaceFormGroup.antipodal.Orbit)
    (ClosedOrientedManifold.uliftDiffeomorph.{0, u}
      SphericalSpaceFormGroup.antipodal.manifold.toClosedOrientedManifold).isLocalDiffeomorph
    SphericalSpaceFormGroup.antipodal.projection_isLocalDiffeomorph
  surjective := (ClosedOrientedManifold.uliftDiffeomorph.{0, u}
    SphericalSpaceFormGroup.antipodal.manifold.toClosedOrientedManifold).surjective.comp
    SphericalSpaceFormGroup.antipodal.projection_surjective
  fibres x y := (ClosedOrientedManifold.uliftDiffeomorph.{0, u}
    SphericalSpaceFormGroup.antipodal.manifold.toClosedOrientedManifold).injective.eq_iff.trans
    (SphericalSpaceFormGroup.antipodal_projection_eq_iff x y)

theorem projectiveSumStandardDihedralPresentation :
    ProjectiveSumStandardDihedralPresentation.{u} :=
  DifferentialGeometry.Topology.ThreeManifold.nonempty_connectedSum_dihedralPresentation
    projectiveThreeSpaceLift.{u} projectiveThreeSpaceAntipodalPresentation

theorem dihedralCylinderQuotientIsProjectiveSum :
    DihedralCylinderQuotientIsProjectiveSum.{u} :=
  dihedralCylinderQuotientIsProjectiveSum_of_standard projectiveSumStandardDihedralPresentation

theorem sphericalProductStandardConnectedSum_of_universalCover_only
    (hU : SphericalProductUniversalCover.{u}) :
    DifferentialGeometry.Topology.ThreeManifold.SphericalProductStandardConnectedSum.{u} :=
  sphericalProductStandardConnectedSum_of_universalCover_of_projectiveSum hU
    projectiveSumStandardDihedralPresentation

end DifferentialGeometry.Geometry.SphericalProduct
