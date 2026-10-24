import DifferentialGeometry.Analysis.Parabolic.Dirichlet.MaximalRegularity.Synthesis
import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.PerMode.L2
import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.Operator.Spectral

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace Dirichlet
namespace MaximalRegularity

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

private abbrev I_half (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
  (perModeConvolutionL2 perModeConvolutionDerivL2 perModeConvolutionL2_apply
    norm_perModeConvolutionL2Fun_le perModeConvolutionL2_sq_le perModeConvolutionDerivL2_sq_le
    SpectralModes spectralWeight spectralWeight_add_one spectralWeight_add_two
    spectralSolMode spectralDerivMode
    norm_spectralSolMode_le lambda_mul_norm_spectralSolMode_le
    one_add_lambda_mul_norm_spectralSolMode_le
    sqrt_lambda_mul_norm_spectralSolMode_le
    one_add_lambda_sqrt_mul_norm_spectralSolMode_le
    norm_spectralDerivMode_le weighted_spectralSolMode_le
    weighted_spectralSolMode_Ha1_le weighted_spectralDerivMode_le
    summable_spectralSolMode summable_spectralSolMode_Ha1
    summable_spectralDerivMode maximalRegularitySolutionFieldOfSpectral
    maximalRegularityDerivFieldOfSpectral
    maximalRegularitySolutionFieldHa1OfSpectral
    maximalRegularityOp_norm_Ha2_le_of_spectral
    maximalRegularityOp_norm_deriv_le_of_spectral
    maximalRegularitySolFieldHa1_norm_le_of_spectral
    maximalRegularityOp_norm_le_of_spectral SpectralH1 maximalRegularityOpOfSpectral
    maximalRegularityOpOfSpectral_initial maximalRegularityOpOfSpectral_deriv)
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev.Hs

variable {g : SmoothRiemannianMetric (I_half n) M}
variable {a : ℝ} {T : ℝ}

def solModeCoeff (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) : timeL2 ℝ T :=
  perModeConvolutionL2 (dirichletLaplacianEigenvalue i)
    (dirichletLaplacianEigenvalue_nonneg i) hT
    (timeModeCoeff f i)

def derivModeCoeff (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) : timeL2 ℝ T :=
  perModeConvolutionDerivL2 (dirichletLaplacianEigenvalue i)
    (dirichletLaplacianEigenvalue_nonneg i) hT
    (timeModeCoeff f i)


private def timeModeSpectralModes (_hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T) :
    SpectralModes (dirichletLaplacianEigenvalue (g := g)) a T where
  coeff := fun i => timeModeCoeff f i
  weighted_summable := by
    simpa only [spectralWeight, dirichletSobolevWeight] using
      (summable_weight_mul_norm_timeModeCoeff_sq (a := a) (f := f))

@[simp] private lemma timeModeSpectralModes_coeff (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    (timeModeSpectralModes (a := a) hT f).coeff i = timeModeCoeff f i := rfl

private theorem norm_solModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    ‖solModeCoeff (a := a) hT f i‖ ≤
      T * ‖timeModeCoeff f i‖ := by
  simpa only [solModeCoeff, spectralSolMode] using
    norm_spectralSolMode_le (dirichletLaplacianEigenvalue (g := g))
      (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
      (fun i => timeModeCoeff f i) i

private theorem lambda_mul_norm_solModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    dirichletLaplacianEigenvalue i *
        ‖solModeCoeff (a := a) hT f i‖ ≤
      ‖timeModeCoeff f i‖ := by
  simpa only [solModeCoeff, spectralSolMode] using
    lambda_mul_norm_spectralSolMode_le (dirichletLaplacianEigenvalue (g := g))
      (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
      (fun i => timeModeCoeff f i) i

private theorem one_add_lambda_mul_norm_solModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    (1 + dirichletLaplacianEigenvalue i) *
        ‖solModeCoeff (a := a) hT f i‖ ≤
      (1 + T) * ‖timeModeCoeff f i‖ := by
  simpa only [solModeCoeff, spectralSolMode] using
    one_add_lambda_mul_norm_spectralSolMode_le
      (dirichletLaplacianEigenvalue (g := g))
      (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
      (fun i => timeModeCoeff f i) i

private theorem sqrt_lambda_mul_norm_solModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    Real.sqrt (dirichletLaplacianEigenvalue i) *
        ‖solModeCoeff (a := a) hT f i‖ ≤
      Real.sqrt T * ‖timeModeCoeff f i‖ := by
  simpa only [solModeCoeff, spectralSolMode] using
    sqrt_lambda_mul_norm_spectralSolMode_le
      (dirichletLaplacianEigenvalue (g := g))
      (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
      (fun i => timeModeCoeff f i) i

private theorem one_add_lambda_sqrt_mul_norm_solModeCoeff_le
    (hT : 0 < T) (hT1 : T ≤ 1)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    (1 + dirichletLaplacianEigenvalue i) ^ (1 / 2 : ℝ) *
        ‖solModeCoeff (a := a) hT.le f i‖ ≤
      2 * Real.sqrt T * ‖timeModeCoeff f i‖ := by
  simpa only [solModeCoeff, spectralSolMode] using
    one_add_lambda_sqrt_mul_norm_spectralSolMode_le
      (dirichletLaplacianEigenvalue (g := g))
      (dirichletLaplacianEigenvalue_nonneg (g := g)) hT hT1
      (fun i => timeModeCoeff f i) i

private theorem norm_derivModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    ‖derivModeCoeff (a := a) hT f i‖ ≤
      2 * ‖timeModeCoeff f i‖ := by
  simpa only [derivModeCoeff, spectralDerivMode] using
    norm_spectralDerivMode_le (dirichletLaplacianEigenvalue (g := g))
      (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
      (fun i => timeModeCoeff f i) i

private theorem dirichletSobolevWeight_add_two
    (i : DirichletLaplacianEigenIndex g) (σ : ℝ) :
    dirichletSobolevWeight i (σ + 2) =
      dirichletSobolevWeight i σ *
        (1 + dirichletLaplacianEigenvalue i) ^ 2 := by
  simpa only [dirichletSobolevWeight, spectralWeight] using
    spectralWeight_add_two (dirichletLaplacianEigenvalue_nonneg (g := g)) i σ

private theorem weighted_solModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    dirichletSobolevWeight i (a + 2) *
        ‖solModeCoeff (a := a) hT f i‖ ^ 2 ≤
      (1 + T) ^ 2 * (dirichletSobolevWeight i a *
        ‖timeModeCoeff f i‖ ^ 2) := by
  simpa only [solModeCoeff, spectralSolMode, spectralWeight,
    dirichletSobolevWeight] using
    weighted_spectralSolMode_le (dirichletLaplacianEigenvalue (g := g))
      (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
      (fun i => timeModeCoeff f i) i

private theorem dirichletSobolevWeight_add_one
    (i : DirichletLaplacianEigenIndex g) (σ : ℝ) :
    dirichletSobolevWeight i (σ + 1) =
      dirichletSobolevWeight i σ *
        (1 + dirichletLaplacianEigenvalue i) := by
  simpa only [dirichletSobolevWeight, spectralWeight] using
    spectralWeight_add_one (dirichletLaplacianEigenvalue_nonneg (g := g)) i σ

private theorem weighted_solModeCoeff_Ha1_le
    (hT : 0 < T) (hT1 : T ≤ 1)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    dirichletSobolevWeight i (a + 1) *
        ‖solModeCoeff (a := a) hT.le f i‖ ^ 2 ≤
      (2 * Real.sqrt T) ^ 2 * (dirichletSobolevWeight i a *
        ‖timeModeCoeff f i‖ ^ 2) := by
  simpa only [solModeCoeff, spectralSolMode, spectralWeight,
    dirichletSobolevWeight] using
    weighted_spectralSolMode_Ha1_le (dirichletLaplacianEigenvalue (g := g))
      (dirichletLaplacianEigenvalue_nonneg (g := g)) hT hT1
      (fun i => timeModeCoeff f i) i

private theorem summable_solModeCoeff_Ha1 (hT : 0 < T) (hT1 : T ≤ 1)
    (f : timeL2 (DirichletHs g a) T) :
    Summable (fun i => dirichletSobolevWeight i (a + 1) *
      ‖solModeCoeff (a := a) hT.le f i‖ ^ 2) := by
  have hc : Summable (fun i =>
      spectralWeight (dirichletLaplacianEigenvalue (g := g)) a i *
        ‖timeModeCoeff f i‖ ^ 2) := by
    simpa only [spectralWeight, dirichletSobolevWeight] using
      (summable_weight_mul_norm_timeModeCoeff_sq (a := a) (f := f))
  simpa only [solModeCoeff, spectralSolMode, spectralWeight,
    dirichletSobolevWeight] using
    summable_spectralSolMode_Ha1 (dirichletLaplacianEigenvalue (g := g))
      (dirichletLaplacianEigenvalue_nonneg (g := g)) hT hT1
      (c := fun i => timeModeCoeff f i) hc

private theorem summable_solModeCoeff (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T) :
    Summable (fun i => dirichletSobolevWeight i (a + 2) *
      ‖solModeCoeff (a := a) hT f i‖ ^ 2) := by
  have hc : Summable (fun i =>
      spectralWeight (dirichletLaplacianEigenvalue (g := g)) a i *
        ‖timeModeCoeff f i‖ ^ 2) := by
    simpa only [spectralWeight, dirichletSobolevWeight] using
      (summable_weight_mul_norm_timeModeCoeff_sq (a := a) (f := f))
  simpa only [solModeCoeff, spectralSolMode, spectralWeight,
    dirichletSobolevWeight] using
    summable_spectralSolMode (dirichletLaplacianEigenvalue (g := g))
      (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
      (c := fun i => timeModeCoeff f i) hc

private theorem weighted_derivModeCoeff_le (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    dirichletSobolevWeight i a *
        ‖derivModeCoeff (a := a) hT f i‖ ^ 2 ≤
      2 ^ 2 * (dirichletSobolevWeight i a *
        ‖timeModeCoeff f i‖ ^ 2) := by
  simpa only [derivModeCoeff, spectralDerivMode, spectralWeight,
    dirichletSobolevWeight] using
    weighted_spectralDerivMode_le (dirichletLaplacianEigenvalue (g := g))
      (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
      (fun i => timeModeCoeff f i) i

private theorem summable_derivModeCoeff (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T) :
    Summable (fun i => dirichletSobolevWeight i a *
      ‖derivModeCoeff (a := a) hT f i‖ ^ 2) := by
  have hc : Summable (fun i =>
      spectralWeight (dirichletLaplacianEigenvalue (g := g)) a i *
        ‖timeModeCoeff f i‖ ^ 2) := by
    simpa only [spectralWeight, dirichletSobolevWeight] using
      (summable_weight_mul_norm_timeModeCoeff_sq (a := a) (f := f))
  simpa only [derivModeCoeff, spectralDerivMode, spectralWeight,
    dirichletSobolevWeight] using
    summable_spectralDerivMode (dirichletLaplacianEigenvalue (g := g))
      (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
      (c := fun i => timeModeCoeff f i) hc

def maximalRegularityDerivField (a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T) :
    timeL2 (DirichletHs g a) T :=
  timeL2OfModes
    (fun i => derivModeCoeff (a := a) hT f i)

theorem maximalRegularityDerivField_timeModeCoeff (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    timeModeCoeff
        (maximalRegularityDerivField a hT f) i =
      derivModeCoeff (a := a) hT f i :=
  timeL2OfModes_timeModeCoeff _
    (summable_derivModeCoeff (a := a) hT f) i

def maximalRegularitySolField (a : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T) :
    timeL2 (DirichletHs g (a + 2)) T :=
  timeL2OfModes
    (fun i => solModeCoeff (a := a) hT f i)

theorem maximalRegularitySolField_timeModeCoeff (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    timeModeCoeff
        (maximalRegularitySolField a hT f) i =
      solModeCoeff (a := a) hT f i :=
  timeL2OfModes_timeModeCoeff _
    (summable_solModeCoeff (a := a) hT f) i

def maximalRegularitySolFieldHa1 (a : ℝ) {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    timeL2 (DirichletHs g (a + 1)) T :=
  timeL2OfModes (σ := a + 1)
    (fun i => solModeCoeff (a := a) hT.le f i)

theorem maximalRegularitySolFieldHa1_timeModeCoeff (hT : 0 < T)
    (hT1 : T ≤ 1)
    (f : timeL2 (DirichletHs g a) T)
    (i : DirichletLaplacianEigenIndex g) :
    timeModeCoeff
        (maximalRegularitySolFieldHa1 a hT f) i =
      solModeCoeff (a := a) hT.le f i :=
  timeL2OfModes_timeModeCoeff (σ := a + 1) _
    (summable_solModeCoeff_Ha1 (a := a) hT hT1
      f) i

private lemma norm_timeModeSpectralModes (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T) :
    (timeModeSpectralModes (a := a) hT f).norm = ‖f‖ := by
  rw [SpectralModes.norm, ← Real.sqrt_sq (norm_nonneg f),
    norm_sq_eq_tsum_timeModeCoeff]
  apply congrArg Real.sqrt
  apply tsum_congr
  intro i
  simp only [timeModeSpectralModes_coeff, spectralWeight, dirichletSobolevWeight]

private lemma norm_maximalRegularitySolField_eq_spectral (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularitySolField (a := a) hT f‖ =
      (maximalRegularitySolutionFieldOfSpectral
        (dirichletLaplacianEigenvalue (g := g))
        (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
        (timeModeSpectralModes (a := a) hT f)).norm := by
  rw [SpectralModes.norm, ← Real.sqrt_sq (norm_nonneg _),
    norm_sq_eq_tsum_timeModeCoeff]
  apply congrArg Real.sqrt
  apply tsum_congr
  intro i
  rw [maximalRegularitySolField_timeModeCoeff]
  rfl

private lemma norm_maximalRegularitySolFieldHa1_eq_spectral
    (hT : 0 < T) (hT1 : T ≤ 1)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularitySolFieldHa1 (a := a) hT f‖ =
      (maximalRegularitySolutionFieldHa1OfSpectral
        (dirichletLaplacianEigenvalue (g := g))
        (dirichletLaplacianEigenvalue_nonneg (g := g)) hT hT1
        (timeModeSpectralModes (a := a) hT.le f)).norm := by
  rw [SpectralModes.norm, ← Real.sqrt_sq (norm_nonneg _),
    norm_sq_eq_tsum_timeModeCoeff]
  apply congrArg Real.sqrt
  apply tsum_congr
  intro i
  rw [maximalRegularitySolFieldHa1_timeModeCoeff (a := a) hT hT1 f i]
  rfl

private lemma norm_maximalRegularityDerivField_eq_spectral (hT : 0 ≤ T)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularityDerivField (a := a) hT f‖ =
      (maximalRegularityDerivFieldOfSpectral
        (dirichletLaplacianEigenvalue (g := g))
        (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
        (timeModeSpectralModes (a := a) hT f)).norm := by
  rw [SpectralModes.norm, ← Real.sqrt_sq (norm_nonneg _),
    norm_sq_eq_tsum_timeModeCoeff]
  apply congrArg Real.sqrt
  apply tsum_congr
  intro i
  rw [maximalRegularityDerivField_timeModeCoeff]
  rfl

theorem maximalRegularitySolFieldHa1_norm_le
    (hT : 0 < T) (hT1 : T ≤ 1)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularitySolFieldHa1 a hT f‖ ≤
      2 * Real.sqrt T * ‖f‖ := by
  have h := maximalRegularitySolFieldHa1_norm_le_of_spectral
    (dirichletLaplacianEigenvalue (g := g))
    (dirichletLaplacianEigenvalue_nonneg (g := g)) hT hT1
    (timeModeSpectralModes (a := a) hT.le f)
  rwa [← norm_maximalRegularitySolFieldHa1_eq_spectral (a := a) hT hT1 f,
    norm_timeModeSpectralModes (a := a) hT.le f] at h

theorem maximalRegularitySolFieldHa1_add (hT : 0 < T) (hT1 : T ≤ 1)
    (f f' : timeL2 (DirichletHs g a) T) :
    maximalRegularitySolFieldHa1 a hT (f + f') =
      maximalRegularitySolFieldHa1 a hT f +
        maximalRegularitySolFieldHa1 a hT f' := by
  refine timeModeCoeff_injective
    (fun i => ?_)
  rw [maximalRegularitySolFieldHa1_timeModeCoeff
      (a := a) hT hT1 (f + f') i,
    timeModeCoeff_add ,
    maximalRegularitySolFieldHa1_timeModeCoeff
      (a := a) hT hT1 f i,
    maximalRegularitySolFieldHa1_timeModeCoeff
      (a := a) hT hT1 f' i]
  rw [solModeCoeff, solModeCoeff, solModeCoeff,
    timeModeCoeff_add , map_add]

theorem maximalRegularitySolFieldHa1_sub (hT : 0 < T) (hT1 : T ≤ 1)
    (f f' : timeL2 (DirichletHs g a) T) :
    maximalRegularitySolFieldHa1 a hT (f - f') =
      maximalRegularitySolFieldHa1 a hT f -
        maximalRegularitySolFieldHa1 a hT f' := by
  have hadd := maximalRegularitySolFieldHa1_add
    (a := a) hT hT1 (f - f') f'
  rw [sub_add_cancel] at hadd
  rw [hadd, add_sub_cancel_right]

def maximalRegularityOp (a : ℝ) {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    timeH1 (DirichletHs g a) T :=
  TimeSobolev.timeH1.mk (0 : DirichletHs g a)
    (maximalRegularityDerivField a hT.le f)

theorem maximalRegularityOp_timeDeriv
    (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    TimeSobolev.timeH1.timeDeriv _ T
        (maximalRegularityOp a hT f) =
      maximalRegularityDerivField a hT.le f :=
  rfl

theorem maximalRegularityOp_trace0 (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    TimeSobolev.timeH1.trace0 _ T
        (maximalRegularityOp a hT f) = 0 :=
  rfl

theorem maximalRegularityOp_norm_Ha2_le
    (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularitySolField a hT.le f‖ ≤
      (1 + T) * ‖f‖ := by
  have h := maximalRegularityOp_norm_Ha2_le_of_spectral
    (dirichletLaplacianEigenvalue (g := g))
    (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
    (timeModeSpectralModes (a := a) hT.le f)
  rwa [← norm_maximalRegularitySolField_eq_spectral (a := a) hT.le f,
    norm_timeModeSpectralModes (a := a) hT.le f] at h

theorem maximalRegularityOp_norm_deriv_le
    (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularityDerivField a hT.le f‖ ≤
      2 * ‖f‖ := by
  have h := maximalRegularityOp_norm_deriv_le_of_spectral
    (dirichletLaplacianEigenvalue (g := g))
    (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
    (timeModeSpectralModes (a := a) hT.le f)
  rwa [← norm_maximalRegularityDerivField_eq_spectral (a := a) hT.le f,
    norm_timeModeSpectralModes (a := a) hT.le f] at h

private lemma norm_maximalRegularityOp_eq_spectral (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularityOp a hT f‖ =
      (maximalRegularityOpOfSpectral
        (dirichletLaplacianEigenvalue (g := g))
        (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
        (timeModeSpectralModes (a := a) hT.le f)).norm := by
  have hsq : ‖maximalRegularityOp a hT f‖ ^ 2 =
      (maximalRegularityOpOfSpectral
        (dirichletLaplacianEigenvalue (g := g))
        (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
        (timeModeSpectralModes (a := a) hT.le f)).norm ^ 2 := by
    rw [TimeSobolev.timeH1.norm_sq_eq,
      SpectralH1.norm_sq (dirichletLaplacianEigenvalue_nonneg (g := g))]
    have hinit : (maximalRegularityOp a hT f).initial = 0 := rfl
    have hderiv : (maximalRegularityOp a hT f).deriv =
        maximalRegularityDerivField a hT.le f := rfl
    rw [hinit, hderiv, norm_zero]
    have hinitS : (maximalRegularityOpOfSpectral
        (dirichletLaplacianEigenvalue (g := g))
        (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
        (timeModeSpectralModes (a := a) hT.le f)).initial = fun _ => 0 := rfl
    rw [hinitS]
    have hz : (∑' i, spectralWeight (dirichletLaplacianEigenvalue (g := g)) a i *
        (0 : ℝ) ^ 2) = 0 := by
      simp only [sq, mul_zero, tsum_zero]
    rw [hz]
    norm_num
    rw [norm_maximalRegularityDerivField_eq_spectral]
    rw [SpectralModes.norm_sq (dirichletLaplacianEigenvalue_nonneg (g := g))]
    rfl
  have hleft_nn := norm_nonneg (maximalRegularityOp a hT f)
  have hright_nn := (maximalRegularityOpOfSpectral
    (dirichletLaplacianEigenvalue (g := g))
    (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
    (timeModeSpectralModes (a := a) hT.le f)).norm_nonneg
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq hleft_nn, Real.sqrt_sq hright_nn] at h

theorem maximalRegularityOp_norm_le
    (hT : 0 < T)
    (f : timeL2 (DirichletHs g a) T) :
    ‖maximalRegularityOp a hT f‖ ≤ 2 * ‖f‖ := by
  have h := maximalRegularityOp_norm_le_of_spectral
    (dirichletLaplacianEigenvalue (g := g))
    (dirichletLaplacianEigenvalue_nonneg (g := g)) hT
    (timeModeSpectralModes (a := a) hT.le f)
  simpa only [← norm_maximalRegularityOp_eq_spectral (a := a) hT f,
    norm_timeModeSpectralModes (a := a) hT.le f] using h

end MaximalRegularity
end Dirichlet
end Parabolic
end Analysis
end DifferentialGeometry
