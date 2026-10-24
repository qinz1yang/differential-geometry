import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import DifferentialGeometry.Geometry.Submersion.BaseDifferential

set_option autoImplicit false

open Set Function Manifold
open scoped ContDiff Manifold

noncomputable section

namespace DifferentialGeometry.Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem surjective_base_differential {EM HM M : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [FiniteDimensional ℝ EM] [TopologicalSpace HM]
    {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
    (F : ι → M → ℝ) (Ψ : ι → E2 → ℝ) (φ : E2 × Circle → M)
    (hφ : IsSmoothEmbedding ((𝓡 2).prod (𝓡 1)) I ∞ φ) (hdim : Module.finrank ℝ EM = 3)
    (x₀ : E2) (z₀ : Circle) (hΨ : ∀ f, DifferentiableAt ℝ (Ψ f) x₀)
    (hFΨ : ∀ f x z, F f (φ (x, z)) = Ψ f x)
    (hsurj : Surjective fun v : TangentSpace I (φ (x₀, z₀)) =>
      fun f : ι => mvfderiv I (F f) (φ (x₀, z₀)) v) :
    Surjective fun v : E2 => fun f : ι => fderiv ℝ (Ψ f) x₀ v :=
  DifferentialGeometry.Geometry.surjective_fderiv_of_surjective_mfderiv_comp
    F Ψ φ hφ hdim x₀ z₀ hΨ hFΨ hsurj

end DifferentialGeometry.Topology
