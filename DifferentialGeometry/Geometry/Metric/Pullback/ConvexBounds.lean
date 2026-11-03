module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients
public import DifferentialGeometry.Analysis.Calculus.UniformEllipticity
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart

@[expose] public section

section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Geometry

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_pullback_metric_bounds_on_convex_chart
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞) (L : F ≃L[ℝ] E)
    {K : Set F} (hK : IsCompact K) (hKconv : Convex ℝ K) (hKsource : MapsTo L K Φ.source) :
    let ψ := fun y => Φ (L y)
    let B := pullbackMetricCoefficients g ψ
    ∃ lam : ℝ, ∃ C : ℝ≥0, 0 < lam ∧
      (∀ y ∈ K, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ B y ξ ξ) ∧ LipschitzOnWith C B K := by
  let ψ := fun y => Φ (L y)
  let U := L ⁻¹' Φ.source
  have hU : IsOpen U := Φ.open_source.preimage L.continuous
  have hψ : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ψ U :=
    Φ.contMDiffOn_toFun.comp L.contDiff.contMDiff.contMDiffOn (fun _ hy => hy)
  have hinj (y : F) (hy : y ∈ K) : Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ψ y) := by
    have hlocal : IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ψ y :=
      (L.toDiffeomorph.isLocalDiffeomorph y).comp 𝓘(ℝ, E) M
        (Φ.isLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (hKsource hy))
    exact (hlocal.mfderivToContinuousLinearEquiv (by simp)).injective
  have hB : ContDiffOn ℝ 1 (pullbackMetricCoefficients g ψ) K :=
    ((contDiffOn_pullback_metric_coefficients g hU hψ).mono hKsource).of_le (by simp)
  have hpos : ∀ y ∈ K, ∀ ξ, ξ ≠ 0 → 0 < pullbackMetricCoefficients g ψ y ξ ξ := by
    intro y hy ξ hξ
    exact pullbackMetricCoefficients_pos g (hinj y hy) hξ
  exact DifferentialGeometry.Analysis.exists_uniform_ellipticity_lipschitz_on_convex
    hK hKconv (pullbackMetricCoefficients g ψ) hB hpos

end DifferentialGeometry.Geometry

end

end
