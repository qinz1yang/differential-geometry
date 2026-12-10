module

public import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.CoordinateFormula
public import DifferentialGeometry.Geometry.Curvature.Bochner.Integrated
public import DifferentialGeometry.Geometry.Curvature.Bochner.Surface
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.EntropyPoisson
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceRicciAlgebra
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
public import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Inequality

public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Curvature

noncomputable section

open _root_.Bundle Filter MeasureTheory
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff BigOperators Matrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [I.Boundaryless] [T2Space M]

attribute [local instance] DifferentialGeometry.Geometry.Curvature.surfaceSquaresMeasurable
attribute [local instance] DifferentialGeometry.Geometry.Curvature.surfaceSquaresBorel

omit [CompleteSpace E] [IsManifold I 1 M] in
theorem surfaceEntropy_traceFree_hessian_norm
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank Real E = 2)
    (f : C^∞⟮I, M; Real⟯) (x : M) :
    normSq0S (I := I) g x 2
      (hessTensorAt (I := I) g f x -
        (ΔG (I := I) g f x / 2) • metricTensor0S (I := I) g x) =
      normSq0S (I := I) g x 2 (hessTensorAt (I := I) g f x) -
        (ΔG (I := I) g f x) ^ 2 / 2 := by
  have htrace : metricTracePair0SAt (I := I) g (hessTensorAt (I := I) g f x) =
      ΔG (I := I) g f x := by
    rw [← lap_eq_hess_on (I := I) g isOpen_univ f.contMDiff.contMDiffOn
      (Set.mem_univ x)]
    exact laplacian_levi_eq (I := I) g f.contMDiff x
  have hmetric : normSq0S (I := I) g x 2 (metricTensor0S (I := I) g x) = 2 := by
    change metricTracePair0SAt (I := I) g (metricTensor0S (I := I) g x) = 2
    simpa only [hdim, Nat.cast_ofNat] using metricTracePair0SAt_metric (I := I) g x
  have hpair : inner0S (I := I) g x 2
      (hessTensorAt (I := I) g f x) (metricTensor0S (I := I) g x) =
      ΔG (I := I) g f x := by
    rw [_root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_comm]
    exact htrace
  rw [_root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_sub,
    _root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S_smul_right, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_smul, hpair, hmetric]
  ring

omit [CompleteSpace E] in
private theorem surfaceSquares_hessian_norm_continuous
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank Real E = 2)
    (f : C^∞⟮I, M; Real⟯) :
    Continuous (fun x : M => normSq0S (I := I) g x 2
      (hessTensorAt (I := I) g f x)) := by
  let dimensionPositive : NeZero (Module.finrank Real E) := ⟨by rw [hdim]; decide⟩
  exact (DifferentialGeometry.Geometry.Curvature.Bochner.continuous_chartHessFrobeniusSq
    (I := I) g f.contMDiff).congr
      (fun x => (surfaceEntropy_hessian_norm_eq_chart (I := I) g f x).symm)

section ClosedSurface

variable [CompactSpace M]

theorem surfaceEntropy_poisson_bochner
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank Real E = 2)
    (f : C^∞⟮I, M; Real⟯) (r : Real)
    (hpoisson : ∀ x : M, ΔG (I := I) g f x = r - metricScalarAt (I := I) g x) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    (∫ x, (metricScalarAt (I := I) g x - r) ^ 2 ∂μ) =
      (∫ x, normSq0S (I := I) g x 2 (hessTensorAt (I := I) g f x) ∂μ) +
        (1 / 2 : Real) * ∫ x, metricScalarAt (I := I) g x *
          normGradSqFun (I := I) g f x ∂μ := by
  have hb := integral_laplacian_sq_eq_integral_hessian_sq_add_half_scalar_grad_sq g hdim f
  have heq : (∫ x, (ΔG (I := I) g f x) ^ 2
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ x, (metricScalarAt (I := I) g x - r) ^ 2
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    apply integral_congr_ae
    refine Eventually.of_forall (fun x => ?_)
    change (ΔG (I := I) g f x) ^ 2 = (metricScalarAt (I := I) g x - r) ^ 2
    rw [hpoisson x]
    ring
  dsimp only at hb ⊢
  rw [heq] at hb
  exact hb

end ClosedSurface

omit [I.Boundaryless] in
private theorem surfaceSquares_log_gradient_expansion
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; Real⟯) (x : M)
    (hpositive : 0 < metricScalarAt (I := I) g x) :
    let R := fun y : M => metricScalarAt (I := I) g y
    let V := gradFun (I := I) g (fun y => Real.log (R y)) x - gradFun (I := I) g f x
    R x * g.inner x V V =
      normGradSqFun (I := I) g R x / R x -
        2 * g.inner x (gradFun (I := I) g R x) (gradFun (I := I) g f x) +
        R x * normGradSqFun (I := I) g f x := by
  let R := fun y : M => metricScalarAt (I := I) g y
  have hlog : gradFun (I := I) g (fun y => Real.log (R y)) x =
      (R x)⁻¹ • gradFun (I := I) g R x := by
    simpa only [gradient_eq_gradFun] using gradientFun_log (I := I) g
      ((metricScalar_smooth g).mdifferentiableAt (by decide)) hpositive
  change R x * g.inner x
      (gradFun (I := I) g (fun y => Real.log (R y)) x - gradFun (I := I) g f x)
      (gradFun (I := I) g (fun y => Real.log (R y)) x - gradFun (I := I) g f x) = _
  rw [hlog]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, normGradSqFun_def]
  rw [g.symm x (gradFun (I := I) g f x) (gradFun (I := I) g R x)]
  dsimp only [R]
  field_simp [ne_of_gt hpositive]
  ring

section EntropySquares

variable [CompactSpace M] [Nonempty M]

theorem surfaceEntropy_static_two_squares
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank Real E = 2)
    (hpositive : ∀ x : M, 0 < metricScalarAt (I := I) g x)
    (f : C^∞⟮I, M; Real⟯)
    (hpoisson : ∀ x : M, ΔG (I := I) g f x =
      (∫ y, metricScalarAt (I := I) g y
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) /
          (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ -
        metricScalarAt (I := I) g x) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    let R := fun x : M => metricScalarAt (I := I) g x
    let r := (∫ x, R x ∂μ) / μ.real Set.univ
    let V := fun x => gradFun (I := I) g (fun y => Real.log (R y)) x -
      gradFun (I := I) g f x;
    -(∫ x, normGradSqFun (I := I) g R x / R x ∂μ) + (∫ x, (R x - r) ^ 2 ∂μ) =
      -(∫ x, R x * g.inner x (V x) (V x) ∂μ) -
        2 * ∫ x, normSq0S (I := I) g x 2
          (hessTensorAt (I := I) g f x -
            (ΔG (I := I) g f x / 2) • metricTensor0S (I := I) g x) ∂μ := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let R := fun x : M => metricScalarAt (I := I) g x
  let r := (∫ x, R x ∂μ) / μ.real Set.univ
  let V := fun x : M => gradFun (I := I) g (fun y => Real.log (R y)) x -
    gradFun (I := I) g f x
  let finiteVolume : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hRcont : Continuous R := (metricScalar_smooth g).continuous
  have hFint : Integrable (fun x : M => normGradSqFun (I := I) g R x / R x) μ :=
    ((normGradSqFun_continuous g (metricScalar_smooth g)).div hRcont
      (fun x => ne_of_gt (hpositive x))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hPint : Integrable (fun x : M => g.inner x (gradFun (I := I) g R x)
      (gradFun (I := I) g f x)) μ :=
    ((contMDiff_g_inner_of_smooth_sections (I := I) g
      (gradG (I := I) g ⟨R, metricScalar_smooth g⟩)
      (gradG (I := I) g f)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hQint : Integrable (fun x : M => R x * normGradSqFun (I := I) g f x) μ :=
    (hRcont.mul (normGradSqFun_continuous g f.contMDiff)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hHint : Integrable (fun x : M => normSq0S (I := I) g x 2
      (hessTensorAt (I := I) g f x)) μ :=
    (surfaceSquares_hessian_norm_continuous g hdim f).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hSint : Integrable (fun x : M => (R x - r) ^ 2) μ :=
    ((hRcont.sub continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hPair : (∫ x, g.inner x (gradFun (I := I) g R x)
      (gradFun (I := I) g f x) ∂μ) = ∫ x, (R x - r) ^ 2 ∂μ :=
    surfaceEntropy_poisson_gradient_pairing g f hpoisson
  have hBochner : (∫ x, (R x - r) ^ 2 ∂μ) =
      (∫ x, normSq0S (I := I) g x 2 (hessTensorAt (I := I) g f x) ∂μ) +
        (1 / 2 : Real) * ∫ x, R x * normGradSqFun (I := I) g f x ∂μ :=
    surfaceEntropy_poisson_bochner g hdim f r hpoisson
  have hFirstSquare : (∫ x, R x * g.inner x (V x) (V x) ∂μ) =
      (∫ x, normGradSqFun (I := I) g R x / R x ∂μ) -
        2 * (∫ x, (R x - r) ^ 2 ∂μ) +
        (∫ x, R x * normGradSqFun (I := I) g f x ∂μ) := by
    calc
      (∫ x, R x * g.inner x (V x) (V x) ∂μ) =
          ∫ x, normGradSqFun (I := I) g R x / R x -
            2 * g.inner x (gradFun (I := I) g R x) (gradFun (I := I) g f x) +
            R x * normGradSqFun (I := I) g f x ∂μ :=
        integral_congr_ae (Eventually.of_forall (fun x =>
          surfaceSquares_log_gradient_expansion g f x (hpositive x)))
      _ = _ := by
        have hsplit := integral_add (hFint.sub (hPint.const_mul (2 : Real))) hQint
        simp only [Pi.sub_apply] at hsplit
        rw [hsplit, integral_sub hFint (hPint.const_mul (2 : Real)),
          integral_const_mul, hPair]
  have hSecondSquare :
      (∫ x, normSq0S (I := I) g x 2
        (hessTensorAt (I := I) g f x -
          (ΔG (I := I) g f x / 2) • metricTensor0S (I := I) g x) ∂μ) =
      (∫ x, normSq0S (I := I) g x 2 (hessTensorAt (I := I) g f x) ∂μ) -
        (1 / 2 : Real) * ∫ x, (R x - r) ^ 2 ∂μ := by
    calc
      (∫ x, normSq0S (I := I) g x 2
          (hessTensorAt (I := I) g f x -
            (ΔG (I := I) g f x / 2) • metricTensor0S (I := I) g x) ∂μ) =
          ∫ x, normSq0S (I := I) g x 2 (hessTensorAt (I := I) g f x) -
            (1 / 2 : Real) * (R x - r) ^ 2 ∂μ := by
        apply integral_congr_ae
        refine Eventually.of_forall (fun x => ?_)
        change normSq0S (I := I) g x 2
            (hessTensorAt (I := I) g f x -
              (ΔG (I := I) g f x / 2) • metricTensor0S (I := I) g x) =
          normSq0S (I := I) g x 2 (hessTensorAt (I := I) g f x) -
            (1 / 2 : Real) * (R x - r) ^ 2
        rw [surfaceEntropy_traceFree_hessian_norm g hdim f x, hpoisson x]
        change _ - (r - R x) ^ 2 / 2 = _ - (1 / 2 : Real) * (R x - r) ^ 2
        ring
      _ = _ := by rw [integral_sub hHint (hSint.const_mul _), integral_const_mul]
  change -(∫ x, normGradSqFun (I := I) g R x / R x ∂μ) +
      (∫ x, (R x - r) ^ 2 ∂μ) =
    -(∫ x, R x * g.inner x (V x) (V x) ∂μ) -
      2 * ∫ x, normSq0S (I := I) g x 2
        (hessTensorAt (I := I) g f x -
          (ΔG (I := I) g f x / 2) • metricTensor0S (I := I) g x) ∂μ
  rw [hFirstSquare, hSecondSquare]
  linarith

theorem surfaceEntropy_static_first_variation_nonpos
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank Real E = 2)
    (hpositive : ∀ x : M, 0 < metricScalarAt (I := I) g x)
    (f : C^∞⟮I, M; Real⟯)
    (hpoisson : ∀ x : M, ΔG (I := I) g f x =
      (∫ y, metricScalarAt (I := I) g y
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) /
          (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ -
        metricScalarAt (I := I) g x) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    let R := fun x : M => metricScalarAt (I := I) g x
    let r := (∫ x, R x ∂μ) / μ.real Set.univ;
    -(∫ x, normGradSqFun (I := I) g R x / R x ∂μ) +
      (∫ x, (R x - r) ^ 2 ∂μ) ≤ 0 := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let R := fun x : M => metricScalarAt (I := I) g x
  let r := (∫ x, R x ∂μ) / μ.real Set.univ
  let V := fun x : M => gradFun (I := I) g (fun y => Real.log (R y)) x -
    gradFun (I := I) g f x
  have hFirst : 0 ≤ ∫ x, R x * g.inner x (V x) (V x) ∂μ := by
    apply integral_nonneg
    intro x
    apply mul_nonneg (le_of_lt (hpositive x))
    by_cases hv : V x = 0
    · simp only [hv, map_zero]
      exact le_rfl
    · exact le_of_lt (g.pos x (V x) hv)
  have hSecond : 0 ≤ ∫ x, normSq0S (I := I) g x 2
      (hessTensorAt (I := I) g f x -
        (ΔG (I := I) g f x / 2) • metricTensor0S (I := I) g x) ∂μ :=
    integral_nonneg (fun x => normSq0S_nonneg g x 2 _)
  have hIdentity := surfaceEntropy_static_two_squares g hdim hpositive f hpoisson
  change -(∫ x, normGradSqFun (I := I) g R x / R x ∂μ) +
      (∫ x, (R x - r) ^ 2 ∂μ) =
    -(∫ x, R x * g.inner x (V x) (V x) ∂μ) -
      2 * ∫ x, normSq0S (I := I) g x 2
        (hessTensorAt (I := I) g f x -
          (ΔG (I := I) g f x / 2) • metricTensor0S (I := I) g x) ∂μ at hIdentity
  change -(∫ x, normGradSqFun (I := I) g R x / R x ∂μ) +
    (∫ x, (R x - r) ^ 2 ∂μ) ≤ 0
  linarith

end EntropySquares

end

end DifferentialGeometry.Geometry.Curvature
