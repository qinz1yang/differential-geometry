module

public import DifferentialGeometry.Topology.ThreeManifold.SphereTwoTimesCircleLift
public import DifferentialGeometry.Topology.Manifold.ProductOrientationCongruence
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardFactorOrientation

public section

section SphereTwoTimesCircleOrientationClosureBody

set_option autoImplicit false
noncomputable section

open Manifold Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

theorem sphereTwoTimesCircleOrientationClosure_holds : sphereTwoTimesCircleOrientationClosure := by
  let A := Manifold.sphereAntipodalDiffeomorph (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
  let B := Diffeomorph.refl (𝓡 1) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∞
  have hA : A.preservesOrientation (sphereOrientation 2 (by decide)).opposite
      (sphereOrientation 2 (by decide)) := by
    simpa only [ManifoldOrientation.opposite_opposite] using
      Diffeomorph.preservesOrientation_opposite
        sphereAntipodalDiffeomorph_preservesOrientation_opposite
  have hB : B.preservesOrientation (sphereOrientation 1 (by decide))
      (sphereOrientation 1 (by decide)) := Diffeomorph.preservesOrientation_refl _
  have hρ := DifferentialGeometry.Topology.Manifold.Diffeomorph.prodCongr_preservesOrientation (I := 𝓡 2) (J := 𝓡 1)
    (I' := 𝓡 2) (J' := 𝓡 1) (m := 2) (n := 1)
    (oM := (sphereOrientation 2 (by decide)).opposite) (oN := sphereOrientation 1 (by decide))
    (oM' := sphereOrientation 2 (by decide)) (oN' := sphereOrientation 1 (by decide))
    (by decide) (by decide) A B hA hB
  rw [← productOrientation_opposite (I := 𝓡 2) (J := 𝓡 1) (by decide) (by decide)
    (sphereOrientation 2 (by decide)) (sphereOrientation 1 (by decide))] at hρ
  exact ⟨A.prodCongr B, hρ⟩

end DifferentialGeometry.Topology
end
end SphereTwoTimesCircleOrientationClosureBody

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

theorem isSphereTwoTimesCircleFactor_of_diffeomorph
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (f : M.Carrier ≃ₘ⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ SphereTwoTimesCircle) :
    isSphereTwoTimesCircleFactor M := by
  let F : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphereTwoTimesCircleLift.Carrier :=
    f.trans sphereTwoTimesCircleModelCopy.equiv
  rcases Diffeomorph.preservesOrientation_or_preservesOrientation_opposite F M.orientation
    sphereTwoTimesCircleLiftOrientation with hf | hf
  · exact ⟨F.trans sphereTwoTimesCircleModelCopy.equiv.symm,
      Diffeomorph.preservesOrientation_trans hf sphereTwoTimesCircleLift_preservesOrientation⟩
  · obtain ⟨ρ, hρ⟩ := sphereTwoTimesCircleOrientationClosure_holds
    have hG := Diffeomorph.preservesOrientation_trans hf
      (Diffeomorph.preservesOrientation_opposite sphereTwoTimesCircleLift_preservesOrientation)
    exact ⟨(F.trans sphereTwoTimesCircleModelCopy.equiv.symm).trans ρ,
      Diffeomorph.preservesOrientation_trans hG hρ⟩

theorem isStandardFactor_of_diffeomorph_sphereTwoTimesCircle
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (f : M.Carrier ≃ₘ⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯ SphereTwoTimesCircle) :
    isStandardFactor M :=
  isStandardFactor_of_isSphereTwoTimesCircleFactor
    (isSphereTwoTimesCircleFactor_of_diffeomorph M f)

end DifferentialGeometry.Topology
