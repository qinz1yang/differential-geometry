module

public import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.Operator.Basic

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace MaximalRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}

variable {τ : ℝ}

omit [NeZero (Module.finrank ℝ E)] in
private theorem lambda_sq_le (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (TensorEigenIdx.lambda (I := I) (M := M) i) ^ 2 ≤
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ 2 := by
  have hlam := tensor_lambda_nonneg (I := I) (M := M) i
  nlinarith

omit [NeZero (Module.finrank ℝ E)] in
private theorem scaleLaplacianWeightMulTwo
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i τ *
        (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ 2 =
      Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (τ + 2) := by
  have hbase_pos : (0 : ℝ) < 1 + TensorEigenIdx.lambda (I := I) (M := M) i :=
    lt_of_lt_of_le one_pos (Spectral.Tensor.SobolevScale.one_le_one_add_lambda (I := I) (M := M) i)
  rw [Spectral.Tensor.SobolevScale.tensorSobolevWeight, Spectral.Tensor.SobolevScale.tensorSobolevWeight,
    ← Real.rpow_natCast (1 + TensorEigenIdx.lambda (I := I) (M := M) i) 2,
    ← Real.rpow_add hbase_pos]
  norm_num

omit [NeZero (Module.finrank ℝ E)] in
private theorem weightLambdaMulSqLe
    (v : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (τ + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i τ *
        (-(TensorEigenIdx.lambda (I := I) (M := M) i) * v.coeff i) ^ 2 ≤
      Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (τ + 2) * (v.coeff i) ^ 2 := by
  have hw_nonneg : 0 ≤ Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i τ :=
    Spectral.Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) i τ
  have hsq : (-(TensorEigenIdx.lambda (I := I) (M := M) i) * v.coeff i) ^ 2 ≤
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ 2 * (v.coeff i) ^ 2 := by
    have h := lambda_sq_le (I := I) (M := M) i
    nlinarith [sq_nonneg (v.coeff i), h]
  calc Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i τ *
          (-(TensorEigenIdx.lambda (I := I) (M := M) i) * v.coeff i) ^ 2
      ≤ Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i τ *
          ((1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ 2 *
            (v.coeff i) ^ 2) := mul_le_mul_of_nonneg_left hsq hw_nonneg
    _ = Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (τ + 2) * (v.coeff i) ^ 2 := by
        rw [← mul_assoc, scaleLaplacianWeightMulTwo (I := I) (M := M) i]

omit [NeZero (Module.finrank ℝ E)] in
theorem scaleLaplacianWeightedSummable
    (v : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (τ + 2)) :
    Summable (fun i => Spectral.Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i τ *
      (-(TensorEigenIdx.lambda (I := I) (M := M) i) * v.coeff i) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) v.weighted_summable
  · exact mul_nonneg (Spectral.Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) i τ)
      (sq_nonneg _)
  · exact weightLambdaMulSqLe (I := I) (M := M) v i

def scaleLaplacianFun (v : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (τ + 2)) :
    Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s τ where
  coeff i := -(TensorEigenIdx.lambda (I := I) (M := M) i) * v.coeff i
  weighted_summable := scaleLaplacianWeightedSummable (I := I) (M := M) v

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem scaleLaplacianFun_coeff
    (v : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (τ + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (scaleLaplacianFun (I := I) (M := M) v).coeff i =
      -(TensorEigenIdx.lambda (I := I) (M := M) i) * v.coeff i := rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem scaleLaplacianFun_add
    (v w : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (τ + 2)) :
    scaleLaplacianFun (I := I) (M := M) (v + w) =
      scaleLaplacianFun (I := I) (M := M) v + scaleLaplacianFun (I := I) (M := M) w := by
  refine Spectral.Tensor.SobolevScale.TensorHs.ext (funext (fun i => ?_))
  simp only [scaleLaplacianFun_coeff, Spectral.Tensor.SobolevScale.TensorHs.add_coeff]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem scaleLaplacianFun_smul (c : ℝ)
    (v : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (τ + 2)) :
    scaleLaplacianFun (I := I) (M := M) (c • v) =
      c • scaleLaplacianFun (I := I) (M := M) v := by
  refine Spectral.Tensor.SobolevScale.TensorHs.ext (funext (fun i => ?_))
  simp only [scaleLaplacianFun_coeff, Spectral.Tensor.SobolevScale.TensorHs.smul_coeff]
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_scaleLaplacianFun_le
    (v : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (τ + 2)) :
    ‖scaleLaplacianFun (I := I) (M := M) v‖ ≤ ‖v‖ := by
  have hsum := Summable.tsum_le_tsum
    (fun i => weightLambdaMulSqLe (I := I) (M := M) v i)
    (scaleLaplacianWeightedSummable (I := I) (M := M) v) v.weighted_summable
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <|
    (Spectral.Tensor.SobolevScale.TensorHs.norm_sq_eq_tsum (I := I) (M := M)
      (scaleLaplacianFun (I := I) (M := M) v)).trans_le
        (hsum.trans_eq (Spectral.Tensor.SobolevScale.TensorHs.norm_sq_eq_tsum (I := I) (M := M) v).symm)

def tensorScaleLaplacian (τ : ℝ) :
    Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (τ + 2) →L[ℝ]
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s τ :=
  LinearMap.mkContinuous
    { toFun := scaleLaplacianFun (I := I) (M := M)
      map_add' := scaleLaplacianFun_add (I := I) (M := M)
      map_smul' := fun c v => scaleLaplacianFun_smul (I := I) (M := M) c v }
    1
    (fun v => by
      change ‖scaleLaplacianFun (I := I) (M := M) v‖ ≤ 1 * ‖v‖
      rw [one_mul]
      exact norm_scaleLaplacianFun_le (I := I) (M := M) v)

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem tensorScaleLaplacian_apply (τ : ℝ)
    (v : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (τ + 2)) :
    tensorScaleLaplacian (I := I) (M := M) τ v =
      scaleLaplacianFun (I := I) (M := M) v := rfl

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem tensorScaleLaplacian_coeff (τ : ℝ)
    (v : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (τ + 2))
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    (tensorScaleLaplacian (I := I) (M := M) τ v).coeff i =
      -(TensorEigenIdx.lambda (I := I) (M := M) i) * v.coeff i := rfl

variable {τ : ℝ} {T : ℝ}

def timeScaleLaplacian (τ : ℝ) {T : ℝ} :
    timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (τ + 2)) T →L[ℝ]
      timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s τ) T :=
  (tensorScaleLaplacian (I := I) (M := M) τ).compLpL 2 (timeMeasure T)

omit [NeZero (Module.finrank ℝ E)] in
theorem timeScaleLaplacian_coeFn
    (v : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (τ + 2)) T) :
    timeScaleLaplacian (I := I) (M := M) τ v =ᵐ[timeMeasure T]
      fun t => tensorScaleLaplacian (I := I) (M := M) τ (v t) :=
  (tensorScaleLaplacian (I := I) (M := M) τ).coeFn_compLpL
    (p := 2) (μ := timeMeasure T) v

omit [NeZero (Module.finrank ℝ E)] in
theorem timeModeCoeff_timeScaleLaplacian
    (v : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (τ + 2)) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M)
        (timeScaleLaplacian (I := I) (M := M) τ v) i =
      (-(TensorEigenIdx.lambda (I := I) (M := M) i)) •
        timeModeCoeff (I := I) (M := M) v i := by
  refine Lp.ext ?_
  have hlhs := timeModeCoeff_coeFn (I := I) (M := M)
    (timeScaleLaplacian (I := I) (M := M) τ v) i
  have hΔ := timeScaleLaplacian_coeFn (I := I) (M := M)
    (τ := τ) v
  have hsmul := Lp.coeFn_smul (-(TensorEigenIdx.lambda (I := I) (M := M) i))
    (timeModeCoeff (I := I) (M := M) v i)
  have hvcoe := timeModeCoeff_coeFn (I := I) (M := M) v i
  filter_upwards [hlhs, hΔ, hsmul, hvcoe] with t ht hΔt hsmt hvt
  rw [ht, hΔt, tensorScaleLaplacian_coeff, hsmt, Pi.smul_apply, hvt, smul_eq_mul]

private noncomputable def maximalRegularitySpectralData (a : ℝ) {T : ℝ}
    (h_compact : IsCompactOperator (Spectral.Tensor.Spectrum.tensorResolventL2
      (I := I) (M := M) g r s)) :
    SpectralMaximalRegularity (TensorEigenIdx (I := I) (M := M) g r s)
      (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
      (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2)) T where
  lam := fun i => TensorEigenIdx.lambda (I := I) (M := M) i
  hlam := fun i => tensor_lambda_nonneg (I := I) (M := M) i
  domain := tensorSpectralFrame (I := I) (M := M) (g := g) (r := r) (s := s)
    (a := a) (T := T) h_compact
  target := tensorSpectralFrame (I := I) (M := M) (g := g) (r := r) (s := s)
    (a := a + 2) (T := T) h_compact
  lap := timeScaleLaplacian (I := I) (M := M) (g := g) (r := r) (s := s) a
  lap_coeff := fun v i => timeModeCoeff_timeScaleLaplacian (I := I) (M := M)
    (g := g) (r := r) (s := s) (τ := a) v i

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_solves_perMode {a : ℝ} (hT : 0 ≤ T)
    (h_compact : IsCompactOperator (Spectral.Tensor.Spectrum.tensorResolventL2
      (I := I) (M := M) g r s))
    (f : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    timeModeCoeff (I := I) (M := M)
        (maximalRegularityDerivField (I := I) (M := M) a hT f) i =
      (-(TensorEigenIdx.lambda (I := I) (M := M) i)) •
          timeModeCoeff (I := I) (M := M)
            (maximalRegularitySolutionField (I := I) (M := M) a hT f) i +
        timeModeCoeff (I := I) (M := M) f i := by
  let D := maximalRegularitySpectralData (I := I) (M := M) (g := g) (r := r) (s := s)
    (a := a) (T := T) h_compact
  have hsum := summable_solutionModeCoeff (I := I) (M := M) (a := a)
    (T := T) hT h_compact f
  have h := D.spectralOp_solves_perMode hT f hsum i
  simpa [D, maximalRegularitySpectralData, SpectralMaximalRegularity.spectralOp,
    SpectralMaximalRegularity.spectralDeriv, SpectralMaximalRegularity.derivMode,
    SpectralMaximalRegularity.spectralSolution, SpectralMaximalRegularity.solutionMode,
    maximalRegularityDerivField, maximalRegularitySolutionField, derivModeCoeff,
    solutionModeCoeff, tensorSpectralFrame] using h

omit [NeZero (Module.finrank ℝ E)] in
theorem maximalRegularityOp_solves {a : ℝ}
    (h_compact : IsCompactOperator (Spectral.Tensor.Spectrum.tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T)
    (f : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) :
    TimeSobolev.timeH1.timeDeriv _ T
        (maximalRegularityOp (I := I) (M := M) a hT f) =
      timeScaleLaplacian (I := I) (M := M) a
          (maximalRegularitySolutionField (I := I) (M := M) a hT.le f) +
        f := by
  let D := maximalRegularitySpectralData (I := I) (M := M) (g := g) (r := r) (s := s)
    (a := a) (T := T) h_compact
  have hsum := summable_solutionModeCoeff (I := I) (M := M) (a := a)
    (T := T) hT.le h_compact f
  have h := D.spectralOp_solves hT.le f hsum
  simpa [D, maximalRegularitySpectralData, SpectralMaximalRegularity.spectralOp,
    SpectralMaximalRegularity.spectralDeriv, SpectralMaximalRegularity.derivMode,
    SpectralMaximalRegularity.spectralSolution, SpectralMaximalRegularity.solutionMode,
    SpectralMaximalRegularity.spectralLaplacian, maximalRegularityOp,
    maximalRegularityDerivField, maximalRegularitySolutionField, derivModeCoeff,
    solutionModeCoeff, tensorSpectralFrame] using h

end MaximalRegularity
end Parabolic
end Analysis
end DifferentialGeometry
