import DifferentialGeometry.Geometry.Exponential.FiniteMetric.SmoothAgreement
import DifferentialGeometry.Geometry.Exponential.RadialGeodesic
import DifferentialGeometry.Geometry.Metric.ParameterTangentMap
import DifferentialGeometry.Geometry.Exponential.NormalGeodesicVariation

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry

open Riemannian.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem exists_normalGeodesicFamily [T2Space M] (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (N : TopologicalSpace.Opens ℂ) (U : ℂ → M)
    (ν : ∀ q : N, TangentSpace 𝓘(ℝ, E) (U q))
    (hν : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, E).tangent) ∞
      (fun q : N => (⟨U q, ν q⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (φ : N → ℝ) (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ) :
    ∃ (F : ℝ × ℂ → M) (V : Set (ℝ × ℂ)), IsOpen V ∧ (∀ p ∈ V, p.2 ∈ N) ∧
      (∀ z ∈ N, ((0 : ℝ), z) ∈ V) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E) ∞ F V ∧ (∀ z ∈ N, F (0, z) = U z) ∧
      (∀ (z : ℂ) (hz : z ∈ N),
        (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E) F (0, z) (1, 0) : E) =
          φ ⟨z, hz⟩ • (ν ⟨z, hz⟩ : E)) ∧
      (∀ z ∈ N, covDerivAlong g (fun s : ℝ => F (s, z))
        (fun s => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r : ℝ => F (r, z)) s (1 : ℝ)) 0 = 0) ∧
      (∀ (z : ℂ) (hz : z ∈ N), φ ⟨z, hz⟩ = 0 → ∀ t : ℝ, (t, z) ∈ V ∧ F (t, z) = U z) := by
  have _ : Module.finrank ℝ E = 3 := hdim
  exact exists_normalGeodesicFamily_of_contMDiff_opens g N U ν hν φ hφ

end DifferentialGeometry.Geometry
