module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.RingTheory.Derivation.Lie
public import DifferentialGeometry.Analysis.Multilinear.BilinearForm
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Geometry.Metric.RiemannianMetricTensor
public import DifferentialGeometry.Geometry.Metric.Perturbation.Pointwise

public section

section

open Bundle Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Positivity




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [Module.Finite ℝ E] in
theorem metricCauchySchwarzBound_of_unit_self_bound
    (q : SmoothRiemannianMetric I M)
    (A : ∀ x : M, TangentSpace I x →L[ℝ]
      TangentSpace I x →L[ℝ] ℝ)
    (hsymm : ∀ (x : M) (v w : TangentSpace I x),
      A x v w = A x w v)
    {δ : ℝ}
    (hunit : ∀ (x : M) (u : TangentSpace I x),
      q.inner x u u = 1 → |A x u u| ≤ δ) :
    DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) q A δ := by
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
        DifferentialGeometry.Analysis.Multilinear.abs_bilinForm_le_of_unit_self_le
          (A x) (hsymm x) hnormunit v w
      rwa [hnorm v, hnorm w] at hbound

omit [Module.Finite ℝ E] in
theorem perturbedInner_self_upper_bound
    (g : SmoothRiemannianMetric I M)
    (h : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound g h δ)
    (x : M) (v : TangentSpace I x) :
    DifferentialGeometry.Geometry.Metric.Perturbation.perturbedInner g h x v v ≤ (1 + δ) * g.inner x v v := by
  have hnn : 0 ≤ g.inner x v v := metric_inner_self_nonneg (I := I) (M := M) g x v
  have hbound := hδ x v v
  have hsq : Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x v v) = g.inner x v v := by
    rw [← Real.sqrt_mul hnn, Real.sqrt_mul_self hnn]
  have hdiag : |h x v v| ≤ δ * g.inner x v v := by
    calc |h x v v|
        ≤ δ * Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x v v) := hbound
      _ = δ * (Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x v v)) := by ring
      _ = δ * g.inner x v v := by rw [hsq]
  have hle : h x v v ≤ δ * g.inner x v v := le_of_abs_le hdiag
  rw [DifferentialGeometry.Geometry.Metric.Perturbation.perturbedInner_apply]
  nlinarith [hle]

omit [Module.Finite ℝ E] in
theorem gInner_self_le_of_gFibreOpBound
    (g : SmoothRiemannianMetric I M)
    (h : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound g h δ)
    (x : M) (v : TangentSpace I x) :
    g.inner x v v + h x v v ≤ (1 + δ) * g.inner x v v := by
  have h := perturbedInner_self_upper_bound (I := I) (M := M) g h hδ x v
  rwa [DifferentialGeometry.Geometry.Metric.Perturbation.perturbedInner_apply] at h




end DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Positivity

end
