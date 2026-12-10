module

public import DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormProduct

@[expose] public section

open DifferentialGeometry.Geometry.Metric.PointwiseInner (abs_tensorInnerPointwise_le_mul tensorInnerPointwise tensorPointwiseNorm)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq_eq_tensorInnerPointwise)

namespace DifferentialGeometry.Analysis.Integration.L2.Pairing

open scoped _root_.Manifold _root_.Topology ContDiff ENNReal
open MeasureTheory
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [BoundarylessManifold I M] in
theorem abs_inner_le_integral_of_pointwise_fiberNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Q B : SmoothCcTensor g r s)
    (rA sA rC sC : ℕ)
    (A : SmoothCcTensor g rA sA) (C : SmoothCcTensor g rC sC)
    (K : ℝ)
    (hQ : ∀ x : M,
      Tensor.FiberNormProduct.fiberLpFun g r s Q x ≤
        K * Tensor.FiberNormProduct.fiberLpFun g rA sA A x * Tensor.FiberNormProduct.fiberLpFun g rC sC C x) :
    |Inner.inner ℝ Q B| ≤
      K * ∫ x, Tensor.FiberNormProduct.fiberLpFun g rA sA A x * Tensor.FiberNormProduct.fiberLpFun g r s B x *
          Tensor.FiberNormProduct.fiberLpFun g rC sC C x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := by
    dsimp only [μ]
    exact riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  have hinner : Integrable
      (fun x => tensorInnerPointwise (I := I) (M := M) g r s x
        (Q.toFun x) (B.toFun x)) μ :=
    SmoothCcTensor.integrable_inner_cross (I := I) (M := M) Q B
  have hprod : Integrable
      (fun x => K * (Tensor.FiberNormProduct.fiberLpFun g rA sA A x * Tensor.FiberNormProduct.fiberLpFun g r s B x *
        Tensor.FiberNormProduct.fiberLpFun g rC sC C x)) μ := by
    have hc : Continuous
        (fun x => K * (Tensor.FiberNormProduct.fiberLpFun g rA sA A x * Tensor.FiberNormProduct.fiberLpFun g r s B x *
          Tensor.FiberNormProduct.fiberLpFun g rC sC C x)) :=
      continuous_const.mul
        (((Tensor.fiberLpFun_continuous (I := I) (M := M) g rA sA A).mul
          (Tensor.fiberLpFun_continuous (I := I) (M := M) g r s B)).mul
          (Tensor.fiberLpFun_continuous (I := I) (M := M) g rC sC C))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint : ∀ x : M,
      |tensorInnerPointwise (I := I) (M := M) g r s x
          (Q.toFun x) (B.toFun x)| ≤
        K * (Tensor.FiberNormProduct.fiberLpFun g rA sA A x * Tensor.FiberNormProduct.fiberLpFun g r s B x *
          Tensor.FiberNormProduct.fiberLpFun g rC sC C x) := by
    intro x
    have hcs := abs_tensorInnerPointwise_le_mul
      (I := I) (M := M) g r s x (Q.toFun x) (B.toFun x)
    have hcs' :
        |tensorInnerPointwise (I := I) (M := M) g r s x
            (Q.toFun x) (B.toFun x)| ≤
          Tensor.FiberNormProduct.fiberLpFun g r s Q x * Tensor.FiberNormProduct.fiberLpFun g r s B x := by
      simpa only [Tensor.FiberNormProduct.fiberLpFun, tensorPointwiseNorm,
        riemannianFiberNormSq_eq_tensorInnerPointwise,
        SmoothCcTensor.toFun_apply] using hcs
    calc
      _ ≤ Tensor.FiberNormProduct.fiberLpFun g r s Q x * Tensor.FiberNormProduct.fiberLpFun g r s B x := hcs'
      _ ≤ (K * Tensor.FiberNormProduct.fiberLpFun g rA sA A x * Tensor.FiberNormProduct.fiberLpFun g rC sC C x) *
          Tensor.FiberNormProduct.fiberLpFun g r s B x :=
        mul_le_mul_of_nonneg_right (hQ x)
          (Tensor.fiberLpFun_nonneg (I := I) (M := M) g r s B x)
      _ = K * (Tensor.FiberNormProduct.fiberLpFun g rA sA A x * Tensor.FiberNormProduct.fiberLpFun g r s B x *
          Tensor.FiberNormProduct.fiberLpFun g rC sC C x) := by ring
  rw [SmoothCcTensor.inner_def]
  unfold tensorL2Inner
  calc
    |∫ x, tensorInnerPointwise (I := I) (M := M) g r s x
        (Q.toFun x) (B.toFun x) ∂μ| ≤
        ∫ x, |tensorInnerPointwise (I := I) (M := M) g r s x
          (Q.toFun x) (B.toFun x)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, K * (Tensor.FiberNormProduct.fiberLpFun g rA sA A x * Tensor.FiberNormProduct.fiberLpFun g r s B x *
          Tensor.FiberNormProduct.fiberLpFun g rC sC C x) ∂μ :=
      integral_mono hinner.abs hprod hpoint
    _ = K * ∫ x, Tensor.FiberNormProduct.fiberLpFun g rA sA A x * Tensor.FiberNormProduct.fiberLpFun g r s B x *
          Tensor.FiberNormProduct.fiberLpFun g rC sC C x ∂μ := by rw [integral_const_mul]

end DifferentialGeometry.Analysis.Integration.L2.Pairing
