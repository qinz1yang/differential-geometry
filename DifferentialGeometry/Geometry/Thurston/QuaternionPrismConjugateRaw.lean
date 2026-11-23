module

public import DifferentialGeometry.Geometry.Thurston.QuaternionPrismCircleBundleRaw
public import DifferentialGeometry.Topology.Manifold.DiffeomorphOrientationDichotomy
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Opposite
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Transport
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Foundations
public import DifferentialGeometry.Topology.ThreeManifold.SphericalSpaceFormOrientationClosure
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry
open scoped Manifold ContDiff

attribute [local instance] uliftChartedSpace isManifold_ulift

universe u

namespace DifferentialGeometry.Geometry.QuaternionPrismConjugateRaw

open DifferentialGeometry.Geometry.QuaternionPrism
open DifferentialGeometry.Geometry.QuaternionPrismCircleBundleRaw

def prismConjugateLiftDiffeomorph (n : ℕ) [NeZero n]
    (φ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    (spaceForm n).manifold.ulift.{0, u}.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (conjSphericalSpaceFormGroup (spaceForm n) φ).manifold.ulift.{0, u}.Carrier :=
  ((uliftDiffeomorph.{0, u} (𝓡 3) (spaceForm n).manifold.Carrier).symm.trans
    (conjOrbitDiffeomorph (spaceForm n) φ)).trans
      (uliftDiffeomorph.{0, u} (𝓡 3)
        (conjSphericalSpaceFormGroup (spaceForm n) φ).manifold.Carrier)

theorem nonempty_rawGraphPresentation_conjugatePrism (n : ℕ) [NeZero n]
    (φ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    Nonempty (RawGraphPresentation (NoCuts.carrier
      (conjSphericalSpaceFormGroup (spaceForm n) φ).manifold.ulift.{0, u})) :=
by
  obtain ⟨R⟩ := prismHopfRawPresentation_ulift n
  exact nonempty_rawGraphPresentation_of_carrierDiffeomorph R
    (prismConjugateLiftDiffeomorph n φ)

end DifferentialGeometry.Geometry.QuaternionPrismConjugateRaw
