module

public import DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormProduct

@[expose] public section

open DifferentialGeometry.TensorMetric (abs_tensorInnerPointwise_le_mul
  riemannianFiberNormSq_eq_tensorInnerPointwise tensorInnerPointwise
  tensorPointwiseNorm)
open DifferentialGeometry.Analysis.Spectral

namespace DifferentialGeometry.Analysis.Integral.L2

open scoped _root_.Manifold _root_.Topology ContDiff ENNReal
open MeasureTheory
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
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
      fiberLpFun g r s Q x ≤
        K * fiberLpFun g rA sA A x * fiberLpFun g rC sC C x) :
    |Inner.inner ℝ Q B| ≤
      K * ∫ x, fiberLpFun g rA sA A x * fiberLpFun g r s B x *
          fiberLpFun g rC sC C x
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
      (fun x => K * (fiberLpFun g rA sA A x * fiberLpFun g r s B x *
        fiberLpFun g rC sC C x)) μ := by
    have hc : Continuous
        (fun x => K * (fiberLpFun g rA sA A x * fiberLpFun g r s B x *
          fiberLpFun g rC sC C x)) :=
      continuous_const.mul
        (((fiberLpFun_continuous (I := I) (M := M) g rA sA A).mul
          (fiberLpFun_continuous (I := I) (M := M) g r s B)).mul
          (fiberLpFun_continuous (I := I) (M := M) g rC sC C))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint : ∀ x : M,
      |tensorInnerPointwise (I := I) (M := M) g r s x
          (Q.toFun x) (B.toFun x)| ≤
        K * (fiberLpFun g rA sA A x * fiberLpFun g r s B x *
          fiberLpFun g rC sC C x) := by
    intro x
    have hcs := abs_tensorInnerPointwise_le_mul
      (I := I) (M := M) g r s x (Q.toFun x) (B.toFun x)
    have hcs' :
        |tensorInnerPointwise (I := I) (M := M) g r s x
            (Q.toFun x) (B.toFun x)| ≤
          fiberLpFun g r s Q x * fiberLpFun g r s B x := by
      simpa only [fiberLpFun, tensorPointwiseNorm,
        riemannianFiberNormSq_eq_tensorInnerPointwise,
        SmoothCcTensor.toFun_apply] using hcs
    calc
      _ ≤ fiberLpFun g r s Q x * fiberLpFun g r s B x := hcs'
      _ ≤ (K * fiberLpFun g rA sA A x * fiberLpFun g rC sC C x) *
          fiberLpFun g r s B x :=
        mul_le_mul_of_nonneg_right (hQ x)
          (fiberLpFun_nonneg (I := I) (M := M) g r s B x)
      _ = K * (fiberLpFun g rA sA A x * fiberLpFun g r s B x *
          fiberLpFun g rC sC C x) := by ring
  rw [SmoothCcTensor.inner_def]
  unfold tensorL2Inner
  calc
    |∫ x, tensorInnerPointwise (I := I) (M := M) g r s x
        (Q.toFun x) (B.toFun x) ∂μ| ≤
        ∫ x, |tensorInnerPointwise (I := I) (M := M) g r s x
          (Q.toFun x) (B.toFun x)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, K * (fiberLpFun g rA sA A x * fiberLpFun g r s B x *
          fiberLpFun g rC sC C x) ∂μ :=
      integral_mono hinner.abs hprod hpoint
    _ = K * ∫ x, fiberLpFun g rA sA A x * fiberLpFun g r s B x *
          fiberLpFun g rC sC C x ∂μ := by rw [integral_const_mul]

end DifferentialGeometry.Analysis.Integral.L2
