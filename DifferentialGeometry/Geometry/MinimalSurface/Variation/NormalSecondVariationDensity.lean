import Mathlib.Analysis.Calculus.ContDiff.Deriv
import DifferentialGeometry.Geometry.Comparison.Variation.SmoothEnergy
import DifferentialGeometry.Geometry.Connection.SourceSectionPairing
import DifferentialGeometry.Geometry.Connection.SourceSectionRestriction
import DifferentialGeometry.Geometry.Exponential.Variation.Jacobi
import DifferentialGeometry.Geometry.Measure.Area.ChangeOfFrame
import DifferentialGeometry.Geometry.Measure.Area.ManifoldDensity
import DifferentialGeometry.Geometry.Metric.Pullback.Immersion
import DifferentialGeometry.Geometry.Metric.SourceTangent
import DifferentialGeometry.Geometry.Metric.SourceTangentSmooth
import DifferentialGeometry.Geometry.MinimalSurface.Curvature.DiskTensionTrace
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ConformalEnergy
import DifferentialGeometry.Geometry.Submanifold.Variation.NormalMetricDerivative
import DifferentialGeometry.Geometry.Submanifold.Variation.SecondMetricDerivative
import DifferentialGeometry.Geometry.Measure.Area.SecondMetricDerivative
import DifferentialGeometry.Geometry.MinimalSurface.Variation.NormalStability

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped ContDiff Manifold _root_.Topology BigOperators

namespace DifferentialGeometry.Geometry

open Riemannian Riemannian.Variation Riemannian.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

theorem hasDerivAt_deriv_areaDensity_param_normal
    (N : TopologicalSpace.Opens ℂ) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M)
    (hU : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun q : N => U q))
    (hi : ∀ q : N, Function.Injective
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun p : N => U p) q))
    (ν : ∀ q : N, TangentSpace 𝓘(ℝ, E) (U q))
    (hnormal : ∀ (q : N) (v : ℂ), g.inner (U q) (ν q)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun p : N => U p) q v) = 0)
    (φ : N → ℝ) (Wsec : ∀ q : ℂ, TangentSpace 𝓘(ℝ, E) (U q))
    (hW_eq : ∀ q : N, (Wsec q : E) = φ q • (ν q : E))
    {F : ℝ × ℂ → M} {V : Set (ℝ × ℂ)} (hV : IsOpen V) (hVN : ∀ p ∈ V, p.2 ∈ N)
    (hF : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E) ∞ F V)
    (h0V : ∀ z ∈ N, ((0 : ℝ), z) ∈ V) (hF0 : ∀ z ∈ N, F (0, z) = U z)
    (hvel : ∀ (z : ℂ) (hz : z ∈ N),
      (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, E) F (0, z) (1, 0) : E) = φ ⟨z, hz⟩ • (ν ⟨z, hz⟩ : E))
    (hacc : ∀ z ∈ N, covDerivAlong g (fun s : ℝ => F (s, z))
      (fun s => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r : ℝ => F (r, z)) s (1 : ℝ)) 0 = 0)
    (z : N) (b : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) z))
    (hb : ∀ i j, (g.pullback (fun q : N => U q) hU hi).inner z (b i) (b j) =
      if i = j then 1 else 0) :
    let gN := g.pullback (fun q : N => U q) hU hi
    let P : Fin 2 → TangentSpace 𝓘(ℝ, E) (U z) := fun i =>
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z (b i)
    let DX : Fin 2 → TangentSpace 𝓘(ℝ, E) (U z) := fun i =>
      sourceSectionCovariantDerivative g U Wsec z (b i)
    let h : Fin 2 → Fin 2 → ℝ := fun i j => g.inner (U z) (ν z)
      (secondFundamentalFormAmbientAt gN g (fun q : N => U q) z (b i) (b j))
    HasDerivAt (deriv (fun t => riemannianAreaDensity g (fun y => F (t, y)) z))
      (riemannianAreaDensity g U z *
        ((∑ i : Fin 2, g.inner (U z) (DX i) (DX i)) -
          φ z ^ 2 * (∑ i : Fin 2, g.inner (U z)
            ((riemannOp (LeviCivita g) (U z)) (ν z) (P i) (P i)) (ν z)) -
          φ z ^ 2 * ((h 0 0 - h 1 1) ^ 2 + 4 * (h 0 1) ^ 2))) 0 := DifferentialGeometry.Geometry.hasDerivAt_deriv_areaDensity_param_normal_of_contMDiff
    N g U hU hi ν hnormal φ Wsec hW_eq hV hVN hF h0V hF0 hvel hacc z b hb
end DifferentialGeometry.Geometry
