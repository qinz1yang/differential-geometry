import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import DifferentialGeometry.Geometry.Bundle.RightInverse
import DifferentialGeometry.Topology.Ehresmann.HorizontalLift
import DifferentialGeometry.Geometry.Submersion.VectorFieldLift

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold Topology
open Bundle

namespace DifferentialGeometry.Topology.Ehresmann

variable {E E' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
variable {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I ∞ M] [IsManifold J ∞ N]

theorem exists_local_smoothDerivativeLift_of_surjective
    (f : M → N) (hf : ContMDiff I J ∞ f)
    (Z : (y : N) → TangentSpace J y)
    (hZ : ContMDiff J J.tangent ∞
      (fun y ↦ (⟨y, Z y⟩ : TangentBundle J N)))
    (x₀ : M) (hsurj : Function.Surjective (mfderiv I J f x₀)) :
    ∃ U ∈ 𝓝 x₀, ∃ X : (x : M) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞
        (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) U ∧
      (∀ x ∈ U, mfderiv I J f x (X x) = Z (f x)) ∧
      (∀ x ∈ U, Z (f x) = 0 → X x = 0) :=
  DifferentialGeometry.Geometry.Submersion.exists_local_vector_field_lift_of_surjective
    f hf Z hZ x₀ hsurj

theorem exists_smoothDerivativeLift_of_surjective
    [T2Space M] [SigmaCompactSpace M]
    (f : M → N) (hf : ContMDiff I J ∞ f)
    (hsurj : ∀ x, Function.Surjective (mfderiv I J f x))
    (Z : (y : N) → TangentSpace J y)
    (hZ : ContMDiff J J.tangent ∞
      (fun y ↦ (⟨y, Z y⟩ : TangentBundle J N))) :
    ∃ X : Cₛ^∞⟮I; E, TangentSpace I⟯,
      (∀ x, mfderiv I J f x (X x) = Z (f x)) ∧
      tsupport X ⊆ f ⁻¹' tsupport Z :=
  DifferentialGeometry.Geometry.Submersion.exists_vector_field_lift_of_surjective
    f hf hsurj Z hZ

end DifferentialGeometry.Topology.Ehresmann
