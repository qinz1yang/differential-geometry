module

public import DifferentialGeometry.Geometry.Thurston.SphericalProductRawRecognition

@[expose] public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Thurston

universe u

theorem nonempty_rawConnectedSum_of_unitCylinderPresentation
    (Q : ConnectedClosedOrientedManifold.{u} 3)
    (pr : DifferentialGeometry.Geometry.Thurston.CylinderQuotientPresentation
      (Subgroup.zpowers ((1 : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin 3)), AffineIsometryEquiv.vaddConst ℝ (1 : ℝ))) Q.Carrier) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier
      (connectedSum Q sphereTwoTimesCircleLift.ulift.{0, u}))) := by
  obtain ⟨G⟩ := nonempty_rawGraphPresentation_of_cyclicCylinderPresentation Q 1 1
    (by exact LinearMap.det_id) one_ne_zero pr
  exact GraphManifold.rawGraphPresentation_connectedSum Q sphereTwoTimesCircleLift.ulift.{0, u}
    G GraphManifold.sphereTwoTimesCircleUliftRawGraphPresentation

noncomputable abbrev antipodalLensRaw :=
  GraphManifold.lensSpaceRawGraphPresentation 2 1 isCoprime_one_right

abbrev antipodalLensFirst : Fin antipodalLensRaw.components.count :=
  ⟨0, antipodalLensRaw.components.count_pos⟩

theorem antipodalLensFibration_lift_projection
    (x : CompactCarrier.openLift.{u} antipodalLensRaw.cutCarrier
      (antipodalLensRaw.components.piece antipodalLensFirst)) :
    (CompactCarrier.fibration antipodalLensRaw.cutCarrier
      (antipodalLensRaw.components.piece antipodalLensFirst)
      (antipodalLensRaw.fibration antipodalLensFirst)).projection x =
        ULift.up ((antipodalLensRaw.fibration antipodalLensFirst).projection
          (CompactCarrier.openDown antipodalLensRaw.cutCarrier
            (antipodalLensRaw.components.piece antipodalLensFirst) x)) := rfl

end DifferentialGeometry.Geometry.Thurston
