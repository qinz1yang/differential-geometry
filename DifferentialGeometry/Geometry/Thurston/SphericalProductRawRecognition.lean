module

public import DifferentialGeometry.Geometry.Thurston.ProjectiveSumDihedral
public import DifferentialGeometry.Geometry.Thurston.SphericalProductUniversalCover
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereBundle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawConnectedSumConnector
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawGraphPresentationLiftAlong
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierDiffeomorphTransport
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SphericalSpaceFormGraphPresentation
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SphereProductGraphPresentation
import all Mathlib.Algebra.Field.ZMod

public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Thurston

universe u

theorem nonempty_rawGraphPresentation_of_cyclicCylinderPresentation
    (Q : ConnectedClosedOrientedManifold.{u} 3)
    (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (c : ℝ)
    (hA : LinearMap.det (A.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3)) = 1)
    (hc : c ≠ 0)
    (pr : DifferentialGeometry.Geometry.Thurston.CylinderQuotientPresentation
      (Subgroup.zpowers (A, AffineIsometryEquiv.vaddConst ℝ c)) Q.Carrier) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier Q)) := by
  obtain ⟨e⟩ := DifferentialGeometry.Geometry.Thurston.nonempty_diffeomorph_of_cyclic_presentation
    A c hA hc pr
  exact Geometrization.exists_rawGraphPresentation_of_sphereTwoTimesCircle_diffeomorph
    (Geometrization.carrier Q) e

theorem rawGraphPresentation_of_sphericalProduct
    (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (hboundary : W.model.boundary W.Carrier = ∅)
    (G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier)
    (hG : G.model = .sphericalProduct) : Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) := by
  obtain ⟨Q, e, hOrientation⟩ := exists_closedModel_of_boundary_eq_empty W hboundary
  let H := G.pullback e.symm
  have hH : H.model = .sphericalProduct := hG
  obtain ⟨Γ, ⟨pr⟩, hClass⟩ :=
    DifferentialGeometry.Geometry.Thurston.exists_classified_presentation_of_universalCover
      DifferentialGeometry.Geometry.Thurston.sphericalProductUniversalCover Q H hH
  have hRaw : Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier Q)) := by
    rcases hClass with ⟨A, c, hA, hc, rfl⟩ | ⟨c₁, c₂, hne, rfl⟩
    · exact nonempty_rawGraphPresentation_of_cyclicCylinderPresentation Q A c hA hc pr
    · obtain ⟨f⟩ := DifferentialGeometry.Geometry.Thurston.dihedralCylinderQuotientIsProjectiveSum
        Q.Carrier c₁ c₂ hne pr
      obtain ⟨R⟩ := Geometrization.nonempty_rawGraphPresentation_projectiveThreeSpaceLift.{u}
      obtain ⟨S⟩ := GraphManifold.rawGraphPresentation_connectedSum
        projectiveThreeSpaceLift.{u} projectiveThreeSpaceLift.{u} R R
      exact Geometrization.nonempty_rawGraphPresentation_of_carrierDiffeomorph S f.symm
  obtain ⟨R⟩ := hRaw
  exact ⟨R.transport e.symm (Diffeomorph.preservesOrientation_symm hOrientation)⟩

end DifferentialGeometry.Geometry.Thurston
