module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Geometry.MinimalSurface.Variation.DiskMetricVariation
public import DifferentialGeometry.Geometry.Curvature.Riemann.ThreeDimensionalRicci

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold (𝓘(ℝ, E)) ∞ M] [T2Space M]

variable {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {t : ℝ} {U : ℂ → M} {z : ℂ}

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem diskMapMetricVariationDensity_eq_neg_ricciTrace_of_hasDerivAt
    {Ric : M → E → E → ℝ}
    (h : ∀ X Y : E, HasDerivAt (fun r : ℝ => (G r).inner (U z) X Y)
      (-2 * Ric (U z) X Y) t) :
    diskMapMetricVariationDensity G t U z =
      -(Ric (U z) (diskMapPartial U z 1) (diskMapPartial U z 1) +
        Ric (U z) (diskMapPartial U z Complex.I) (diskMapPartial U z Complex.I)) := by
  have h1 := (h (diskMapPartial U z 1) (diskMapPartial U z 1)).deriv
  have h2 := (h (diskMapPartial U z Complex.I) (diskMapPartial U z Complex.I)).deriv
  rw [diskMapMetricVariationDensity, h1, h2]
  ring

namespace Curvature

theorem real_eq_zero_of_eq_neg_self (a : ℝ) (h : a = -a) : a = 0 := by
  linarith only [h]

theorem ricciTensor_add_eq_sectionalCurvature_add_half_metricScalarAt_of_orthonormalBasis
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hON : ∀ i j : Fin 3, g.inner x (basis i) (basis j) = if i = j then (1 : ℝ) else 0) :
    ricciTensor (I := 𝓘(ℝ, E)) g x (basis 0) (basis 0) +
        ricciTensor (I := 𝓘(ℝ, E)) g x (basis 1) (basis 1) =
      sectionalCurvature (I := 𝓘(ℝ, E)) g x (basis 0) (basis 1) +
        metricScalarAt (I := 𝓘(ℝ, E)) g x / 2 := by
  have hdim : Module.finrank ℝ E = 3 := by
    have h : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 3 := by
      simpa using Module.finrank_eq_card_basis basis
    exact h
  exact ricciTensor_add_eq_sectionalCurvature_add_half_metricScalarAt_of_orthonormal
    g x hdim (basis 0) (basis 1) (by simpa using hON 0 0) (by simpa using hON 1 1)
    (by simpa [show (0 : Fin 3) ≠ 1 by decide] using hON 0 1)

end Curvature

end DifferentialGeometry.Geometry
