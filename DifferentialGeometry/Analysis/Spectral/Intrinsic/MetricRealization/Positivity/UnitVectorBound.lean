module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Metric.Perturbation.Pointwise
public import DifferentialGeometry.Analysis.Multilinear.BilinearForm
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Geometry.Metric.RiemannianMetricTensor
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral.MetricRealization

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Tensor.RSTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem metricCauchySchwarzBound_of_unit_self_bound
    (q : SmoothRiemannianMetric I M)
    (A : ∀ x : M, TangentSpace I x →L[ℝ]
      TangentSpace I x →L[ℝ] ℝ)
    (hsymm : ∀ (x : M) (v w : TangentSpace I x),
      A x v w = A x w v)
    {δ : ℝ}
    (hunit : ∀ (x : M) (u : TangentSpace I x),
      q.inner x u u = 1 → |A x u u| ≤ δ) :
    metricCauchySchwarzBound (I := I) (M := M) q A δ := by
  intro x v w
  exact
    let C := q.toRiemannianMetric.toCore x
    letI : NormedAddCommGroup (TangentSpace I x) :=
      C.toNormedAddCommGroupOfTopology
        (q.toRiemannianMetric.continuousAt x)
        (q.toRiemannianMetric.isVonNBounded x)
    letI : InnerProductSpace ℝ (TangentSpace I x) :=
      InnerProductSpace.ofCoreOfTopology C
        (q.toRiemannianMetric.continuousAt x)
        (q.toRiemannianMetric.isVonNBounded x)
    show |A x v w| ≤ δ * Real.sqrt (q.inner x v v) *
      Real.sqrt (q.inner x w w) by
      have hnorm : ∀ u : TangentSpace I x,
          ‖u‖ = Real.sqrt (q.inner x u u) := by
        intro u
        rw [norm_eq_sqrt_real_inner]
        rfl
      have hsq : ∀ u : TangentSpace I x, ‖u‖ ^ 2 = q.inner x u u := by
        intro u
        rw [hnorm u,
          Real.sq_sqrt (metric_inner_self_nonneg (I := I) (M := M) q x u)]
      have hnormunit : ∀ u : TangentSpace I x, ‖u‖ = 1 → |A x u u| ≤ δ := by
        intro u hu
        apply hunit x u
        rw [← hsq u, hu]
        norm_num
      have hbound :=
        DifferentialGeometry.Tensor.Multilinear.abs_bilinForm_le_of_unit_self_le
          (A x) (hsymm x) hnormunit v w
      rwa [hnorm v, hnorm w] at hbound

end DifferentialGeometry.Analysis.Spectral.MetricRealization
