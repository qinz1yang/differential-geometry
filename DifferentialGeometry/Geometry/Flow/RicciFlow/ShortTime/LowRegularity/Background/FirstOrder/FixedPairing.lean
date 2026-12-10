module

public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Principal.OperatorFieldApplicationSecondOrderEstimates
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Pairing.FiniteSpectral
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.Forcing.GalerkinTerms
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Remainder.Symmetry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing.BackgroundDifferenceFirstDerivativePairingBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ZeroPerturbation
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.SymmetrizedReindexedCoefficient
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Symmetry

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace BigOperators

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Background.FirstOrder

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference
open DifferentialGeometry.Geometry.Metric.Perturbation

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

def galerkinFirstOrderActionFixedVectorBackground
    (g gBase : SmoothRiemannianMetric I M) {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : δ < 1)
    (hreal : ∀ T : SmoothCcTensor g 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g
        (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) δ)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ) :=
  let T : SmoothCcTensor g 0 2 :=
    ccTensor02Symm (I := I) (M := M) g
      (Galerkin.galerkinCoreRep (I := I) (M := M) g R F c)
  let hT := Galerkin.galerkinRepFib (I := I) (M := M) g hR hreal F c
  let hZ := Intrinsic.MetricRealization.Reconstruction.gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g hR hreal
  smoothCcToTensorHs (I := I) (M := M) g ((1 : ℕ) : ℝ)
    (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 2
      (RicciDeTurckPairing.lowerScaleFirstOrderCoefficientBackgroundDifference (I := I) (M := M) g gBase T hδ hT hZ)
      (CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 T))

def galerkinFirstOrderActionFixedPairingBackground
    (g gBase : SmoothRiemannianMetric I M) {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : δ < 1)
    (hreal : ∀ T : SmoothCcTensor g 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g
        (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) δ)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ)
    (σ : ℝ) : ℝ :=
  ∑ i ∈ F, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ *
    (c i * (galerkinFirstOrderActionFixedVectorBackground (I := I) (M := M) g gBase
      hR hδ hreal F c).coeff i)

def galerkinFirstOrderActionRemainderVectorBackground
    (g gBase : SmoothRiemannianMetric I M) {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : δ < 1)
    (hreal : ∀ T : SmoothCcTensor g 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g
        (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) δ)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ) :=
  let T : SmoothCcTensor g 0 2 :=
    ccTensor02Symm (I := I) (M := M) g
      (Galerkin.galerkinCoreRep (I := I) (M := M) g R F c)
  let hT := Galerkin.galerkinRepFib (I := I) (M := M) g hR hreal F c
  let hZ := Intrinsic.MetricRealization.Reconstruction.gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g hR hreal
  let AB := DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g gBase T hδ hT hZ
  let AS := DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g g T hδ hT hZ
  smoothCcToTensorHs (I := I) (M := M) g ((1 : ℕ) : ℝ)
    (AB.secondOrderAction (I := I) (M := M) T +
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 AB.zeroOrderCoefficient T +
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 2 AS.firstOrderCoefficient
        (CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 T))

theorem galerkinTermVecBackground_split
    (g gBase : SmoothRiemannianMetric I M) {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : δ < 1)
    (hreal : ∀ T : SmoothCcTensor g 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g
        (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) δ)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ) :
    Forcing.galerkinActionVectorBackground (I := I) (M := M) g gBase hR hδ hreal F c =
      galerkinFirstOrderActionRemainderVectorBackground (I := I) (M := M) g gBase hR hδ hreal F c +
        galerkinFirstOrderActionFixedVectorBackground (I := I) (M := M) g gBase hR hδ hreal F c := by
  simp only [Forcing.galerkinActionVectorBackground, galerkinFirstOrderActionRemainderVectorBackground, galerkinFirstOrderActionFixedVectorBackground, RicciDeTurckPairing.lowerScaleFirstOrderCoefficientBackgroundDifference]
  rw [← smoothCcToTensorHs_add]
  apply congrArg
  simp only [LowRegularity.Action.Remainder.LowerScaleActionCoefficients.firstOrderAction, OperatorField.Basic.Spectral.operatorFieldApplication_sub_left]
  abel

def galerkinFirstOrderActionRemainderPairingBackground
    (g gBase : SmoothRiemannianMetric I M) {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : δ < 1)
    (hreal : ∀ T : SmoothCcTensor g 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g
        (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) δ)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ)
    (σ : ℝ) : ℝ :=
  ∑ i ∈ F, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ *
    (c i * (galerkinFirstOrderActionRemainderVectorBackground (I := I) (M := M) g gBase
      hR hδ hreal F c).coeff i)

theorem galerkinTermPair3_split
    (g gBase : SmoothRiemannianMetric I M) {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : δ < 1)
    (hreal : ∀ T : SmoothCcTensor g 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g
        (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) δ)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ) :
    (∑ i ∈ F, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) *
      (c i * (Forcing.galerkinActionVectorBackground (I := I) (M := M) g gBase
        hR hδ hreal F c).coeff i)) =
      galerkinFirstOrderActionRemainderPairingBackground (I := I) (M := M) g gBase
          hR hδ hreal F c 3 +
        galerkinFirstOrderActionFixedPairingBackground (I := I) (M := M) g gBase
          hR hδ hreal F c 3 := by
  rw [galerkinTermVecBackground_split (I := I) (M := M) g gBase hR hδ hreal F c]
  simp only [Tensor.SobolevScale.TensorHs.add_coeff, mul_add, Finset.sum_add_distrib,
    galerkinFirstOrderActionRemainderPairingBackground, galerkinFirstOrderActionFixedPairingBackground]

private theorem lowTerm_symm
    (g gBase : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hTsymm : ccTensor02Symm (I := I) (M := M) g T = T)
    {δ : ℝ} (hδ : δ < 1) (hδ0 : 0 ≤ δ) (hδ3 : δ ≤ 1 / 3)
    (hT : gFibreOpBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) δ)
    (hZ : gFibreOpBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ) :
    let A := DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g gBase T hδ hT hZ
    ccTensor02Symm (I := I) (M := M) g
        (A.secondOrderAction (I := I) (M := M) T + A.firstOrderAction (I := I) (M := M) T) =
      A.secondOrderAction (I := I) (M := M) T + A.firstOrderAction (I := I) (M := M) T := by
  dsimp only
  obtain ⟨_, _, hsplit⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowData_split (I := I) (M := M) g gBase
  have hsplitT := (hsplit T
    (bilin_symm_of_ccTensor02Symm (I := I) (M := M) g hTsymm)
    hδ3 hδ0 hT hZ).1
  have hzero : ccTensor02Symm (I := I) (M := M) g
      (0 : SmoothCcTensor g 0 2) = 0 := by
    simpa only [zero_smul] using
      (ccTensor02Symm_smul (I := I) (M := M) g (0 : ℝ)
        (0 : SmoothCcTensor g 0 2))
  have hsT : ccTensor02Symm (I := I) (M := M) g
      (deTurckSmoothRemainder (I := I) g gBase T hδ hT) =
      deTurckSmoothRemainder (I := I) g gBase T hδ hT := by
    have hrem := ccTensor02Symm_deTurckSmoothRemainder_of_ccTensor02Symm
      (I := I) (M := M) g gBase T hδ (by simpa only [hTsymm] using hT)
    simpa only [hTsymm] using hrem
  have hsZ : ccTensor02Symm (I := I) (M := M) g
      (deTurckSmoothRemainder (I := I) g gBase (0 : SmoothCcTensor g 0 2) hδ hZ) =
      deTurckSmoothRemainder (I := I) g gBase (0 : SmoothCcTensor g 0 2) hδ hZ := by
    have hrem := ccTensor02Symm_deTurckSmoothRemainder_of_ccTensor02Symm
      (I := I) (M := M) g gBase (0 : SmoothCcTensor g 0 2) hδ (by simpa only [hzero] using hZ)
    simpa only [hzero] using hrem
  rw [← hsplitT]
  change ccTensor02Symm (I := I) (M := M) g
      (deTurckSmoothRemainder (I := I) g gBase T hδ hT -
        deTurckSmoothRemainder (I := I) g gBase
          (0 : SmoothCcTensor g 0 2) hδ hZ) = _
  rw [ccTensor02Symm_sub, hsT, hsZ]

theorem galerkinTermPair3_diag
    (g gBase : SmoothRiemannianMetric I M) {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : δ < 1) (hδ0 : 0 ≤ δ) (hδ3 : δ ≤ 1 / 3)
    (hreal : ∀ T : SmoothCcTensor g 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g
        (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) δ)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ) :
    let θ : ℝ := min 1 (R / ‖Intrinsic.HeatSemigroup.Galerkin.galerkinLowView (I := I) (M := M) g 1
      (finiteEigenComboHs (I := I) (M := M) g F c (((1 : ℕ) : ℝ) + 2))‖)
    let T : SmoothCcTensor g 0 2 :=
      ccTensor02Symm (I := I) (M := M) g
        (Galerkin.galerkinCoreRep (I := I) (M := M) g R F c)
    let hT := Galerkin.galerkinRepFib (I := I) (M := M) g hR hreal F c
    let hZ := Intrinsic.MetricRealization.Reconstruction.gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g hR hreal
    let A := DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g gBase T hδ hT hZ
    θ * (∑ i ∈ F, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) *
        (c i * (Forcing.galerkinActionVectorBackground (I := I) (M := M) g gBase
          hR hδ hreal F c).coeff i)) =
      Analysis.Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2
        (oneMinusConnLapSmoothIter (I := I) g 0 2 2 T).toFun
        (oneMinusConnLapSmoothIter (I := I) g 0 2 1
          (A.secondOrderAction (I := I) (M := M) T +
            A.firstOrderAction (I := I) (M := M) T)).toFun := by
  classical
  let θ : ℝ := min 1 (R / ‖Intrinsic.HeatSemigroup.Galerkin.galerkinLowView (I := I) (M := M) g 1
    (finiteEigenComboHs (I := I) (M := M) g F c (((1 : ℕ) : ℝ) + 2))‖)
  let T : SmoothCcTensor g 0 2 :=
    ccTensor02Symm (I := I) (M := M) g
      (Galerkin.galerkinCoreRep (I := I) (M := M) g R F c)
  let hT := Galerkin.galerkinRepFib (I := I) (M := M) g hR hreal F c
  let hZ := Intrinsic.MetricRealization.Reconstruction.gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g hR hreal
  let A := DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g gBase T hδ hT hZ
  have hTfix : ccTensor02Symm (I := I) (M := M) g T = T := by
    dsimp only [T]
    exact ccTensor02Symm_idem (I := I) (M := M) g _
  have hA : ccTensor02Symm (I := I) (M := M) g
      (A.secondOrderAction (I := I) (M := M) T + A.firstOrderAction (I := I) (M := M) T) =
        A.secondOrderAction (I := I) (M := M) T + A.firstOrderAction (I := I) (M := M) T := by
    exact lowTerm_symm (I := I) (M := M) g gBase T hTfix hδ hδ0 hδ3 hT hZ
  have hrep : T = θ • ccTensor02Symm (I := I) (M := M) g
      (finiteEigenCombo (I := I) (M := M) g F c) := by
    dsimp only [T, θ]
    rw [Galerkin.galerkinCoreRep]
    rw [ccTensor02Symm_smul]
  have hpair := finite_symm_scale (I := I) (M := M) g F c
    (A.secondOrderAction (I := I) (M := M) T + A.firstOrderAction (I := I) (M := M) T)
    1 2 θ hA
  rw [← hrep] at hpair
  have hgal :
      Forcing.galerkinActionVectorBackground (I := I) (M := M) g gBase hR hδ hreal F c =
        smoothCcToTensorHs (I := I) (M := M) g ((1 : ℕ) : ℝ)
          (A.secondOrderAction (I := I) (M := M) T +
            A.firstOrderAction (I := I) (M := M) T) := by
    dsimp only [Forcing.galerkinActionVectorBackground, A, T, hT, hZ]
  rw [hgal]
  have hcoeff (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
      (smoothCcToTensorHs (I := I) (M := M) g ((1 : ℕ) : ℝ)
        (A.secondOrderAction (I := I) (M := M) T +
          A.firstOrderAction (I := I) (M := M) T)).coeff i =
        Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
          (SmoothCcTensor.toL2
            (A.secondOrderAction (I := I) (M := M) T +
              A.firstOrderAction (I := I) (M := M) T)) i :=
    smoothCcToTensorHs_coeff (I := I) (M := M) g _ _ i
  simp_rw [hcoeff]
  have hthree : (((1 + 2 : ℕ) : ℝ)) = (3 : ℝ) := by norm_num
  rw [hthree] at hpair
  have hTfold : ccTensor02Symm (I := I) (M := M) g
      (Galerkin.galerkinCoreRep (I := I) (M := M) g R F c) = T := rfl
  simp only [hTfold]
  have hAfold : DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M)
      g gBase T hδ hT hZ = A := rfl
  rw [hAfold]
  exact hpair

theorem galerkinTermPair4_diag
    (g gBase : SmoothRiemannianMetric I M) {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : δ < 1) (hδ0 : 0 ≤ δ) (hδ3 : δ ≤ 1 / 3)
    (hreal : ∀ T : SmoothCcTensor g 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g
        (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) δ)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ) :
    let θ : ℝ := min 1 (R / ‖Intrinsic.HeatSemigroup.Galerkin.galerkinLowView (I := I) (M := M) g 1
      (finiteEigenComboHs (I := I) (M := M) g F c (((1 : ℕ) : ℝ) + 2))‖)
    let T : SmoothCcTensor g 0 2 :=
      ccTensor02Symm (I := I) (M := M) g
        (Galerkin.galerkinCoreRep (I := I) (M := M) g R F c)
    let hT := Galerkin.galerkinRepFib (I := I) (M := M) g hR hreal F c
    let hZ := Intrinsic.MetricRealization.Reconstruction.gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g hR hreal
    let A := DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g gBase T hδ hT hZ
    θ * (∑ i ∈ F, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) *
        (c i * (Forcing.galerkinActionVectorBackground (I := I) (M := M) g gBase
          hR hδ hreal F c).coeff i)) =
      Analysis.Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2
        (oneMinusConnLapSmoothIter (I := I) g 0 2 3 T).toFun
        (oneMinusConnLapSmoothIter (I := I) g 0 2 1
          (A.secondOrderAction (I := I) (M := M) T +
            A.firstOrderAction (I := I) (M := M) T)).toFun := by
  classical
  let θ : ℝ := min 1 (R / ‖Intrinsic.HeatSemigroup.Galerkin.galerkinLowView (I := I) (M := M) g 1
    (finiteEigenComboHs (I := I) (M := M) g F c (((1 : ℕ) : ℝ) + 2))‖)
  let T : SmoothCcTensor g 0 2 :=
    ccTensor02Symm (I := I) (M := M) g
      (Galerkin.galerkinCoreRep (I := I) (M := M) g R F c)
  let hT := Galerkin.galerkinRepFib (I := I) (M := M) g hR hreal F c
  let hZ := Intrinsic.MetricRealization.Reconstruction.gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g hR hreal
  let A := DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g gBase T hδ hT hZ
  have hTfix : ccTensor02Symm (I := I) (M := M) g T = T := by
    dsimp only [T]
    exact ccTensor02Symm_idem (I := I) (M := M) g _
  have hA : ccTensor02Symm (I := I) (M := M) g
      (A.secondOrderAction (I := I) (M := M) T + A.firstOrderAction (I := I) (M := M) T) =
        A.secondOrderAction (I := I) (M := M) T + A.firstOrderAction (I := I) (M := M) T := by
    exact lowTerm_symm (I := I) (M := M) g gBase T hTfix hδ hδ0 hδ3 hT hZ
  have hrep : T = θ • ccTensor02Symm (I := I) (M := M) g
      (finiteEigenCombo (I := I) (M := M) g F c) := by
    dsimp only [T, θ]
    rw [Galerkin.galerkinCoreRep]
    rw [ccTensor02Symm_smul]
  have hpair := finite_symm_scale (I := I) (M := M) g F c
    (A.secondOrderAction (I := I) (M := M) T + A.firstOrderAction (I := I) (M := M) T)
    1 3 θ hA
  rw [← hrep] at hpair
  have hgal :
      Forcing.galerkinActionVectorBackground (I := I) (M := M) g gBase hR hδ hreal F c =
        smoothCcToTensorHs (I := I) (M := M) g ((1 : ℕ) : ℝ)
          (A.secondOrderAction (I := I) (M := M) T +
            A.firstOrderAction (I := I) (M := M) T) := by
    dsimp only [Forcing.galerkinActionVectorBackground, A, T, hT, hZ]
  rw [hgal]
  have hcoeff (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
      (smoothCcToTensorHs (I := I) (M := M) g ((1 : ℕ) : ℝ)
        (A.secondOrderAction (I := I) (M := M) T +
          A.firstOrderAction (I := I) (M := M) T)).coeff i =
        Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
          (SmoothCcTensor.toL2
            (A.secondOrderAction (I := I) (M := M) T +
              A.firstOrderAction (I := I) (M := M) T)) i :=
    smoothCcToTensorHs_coeff (I := I) (M := M) g _ _ i
  simp_rw [hcoeff]
  have hfour : (((1 + 3 : ℕ) : ℝ)) = (4 : ℝ) := by norm_num
  rw [hfour] at hpair
  have hTfold : ccTensor02Symm (I := I) (M := M) g
      (Galerkin.galerkinCoreRep (I := I) (M := M) g R F c) = T := rfl
  simp only [hTfold]
  have hAfold : DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M)
      g gBase T hδ hT hZ = A := rfl
  rw [hAfold]
  exact hpair

theorem galerkinFirstOrderActionFixedPairing_h3_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∀ {η : ℝ}, 0 < η →
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∃ G : ℝ, 0 ≤ G ∧
          ∀ {R δ : ℝ}, (hR : 0 ≤ R) → (hRcap : R ≤ 1) →
          (hδ_le : δ ≤ δ₀) → 0 ≤ δ →
          (hreal : ∀ T : SmoothCcTensor g 0 2,
            ‖smoothCcToTensorHs (I := I) (M := M) g
              (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
              gFibreOpBound (I := I) (M := M) g
                (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) δ) →
          ∀ (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
            (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ),
            2 * |galerkinFirstOrderActionFixedPairingBackground (I := I) (M := M) g gBase
              hR (lt_of_le_of_lt hδ_le hδ₀) hreal F c 3| ≤
              η * (∑ i ∈ F,
                Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) *
                  (c i) ^ 2) +
              G * (∑ i ∈ F,
                Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) *
                  (c i) ^ 2) := by
  obtain ⟨Bc, hBc, hcorr⟩ :=
    RicciDeTurckPairing.exists_lowerScaleFirstOrderCoefficient_backgroundDifference_covariantJetNormSq_two_uniform_bound (I := I) (M := M) hDim gBase hΛ hδ₀
  intro η hη g hEq hjet
  obtain ⟨Capp, hCapp, happ⟩ :=
    operatorFieldApplication_h2_h3_h2 (I := I) (M := M) hDim g 2 2
  let K : ℝ := Capp * Bc 1
  let G : ℝ := η⁻¹ * K ^ 2
  have hK : 0 ≤ K := mul_nonneg hCapp (hBc 1 zero_le_one)
  have hG : 0 ≤ G := mul_nonneg (inv_nonneg.mpr hη.le) (sq_nonneg K)
  refine ⟨G, hG, ?_⟩
  intro R δ hR hRcap hδ_le hδ_nonneg hreal F c
  have hδ_lt : δ < 1 := lt_of_le_of_lt hδ_le hδ₀
  let T : SmoothCcTensor g 0 2 :=
    ccTensor02Symm (I := I) (M := M) g
      (Galerkin.galerkinCoreRep (I := I) (M := M) g R F c)
  let hT := Galerkin.galerkinRepFib (I := I) (M := M) g hR hreal F c
  let hZ := Intrinsic.MetricRealization.Reconstruction.gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g hR hreal
  let Correction : SmoothCcTensor g 3 2 :=
    RicciDeTurckPairing.lowerScaleFirstOrderCoefficientBackgroundDifference (I := I) (M := M) g gBase T hδ_lt hT hZ
  let Y : SmoothCcTensor g 0 2 :=
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 2 Correction
      (CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 T)
  have hT2smooth :
      ‖smoothCcToTensorHs (I := I) (M := M) g (2 : ℝ) T‖ ≤ R := by
    have hraw := symm_h2_of_state (I := I) (M := M) g
        (Galerkin.galerkinCoreRep (I := I) (M := M) g R F c)
        (Galerkin.galerkinCoreRep_ball (I := I) (M := M) g hR F c)
    rw [show (2 : ℝ) = (((1 : ℕ) : ℝ) + 1) by norm_num]
    simpa only [T] using hraw
  have hT2 :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ 1 := by
    rw [norm_ccHs_eq_smoothHs]
    exact hT2smooth.trans hRcap
  have hCorrection : covariantJetNormSq (I := I) (M := M) g 2 Correction ≤ (Bc 1) ^ 2 := by
    simpa only [Correction] using
      hcorr g hEq hjet T hδ_le hδ_nonneg hT hZ 1 zero_le_one hT2
  let E3 : ℝ := ∑ i ∈ F,
    Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) * (c i) ^ 2
  have hE3 : 0 ≤ E3 := by
    dsimp only [E3]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg
        (Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) i (3 : ℝ))
        (sq_nonneg (c i))
  have hT3 :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ≤ Real.sqrt E3 := by
    rw [norm_ccHs_eq_smoothHs]
    simpa only [T, E3] using
      Galerkin.galerkinRepHs_le (I := I) (M := M) g (3 : ℝ) hR F c
  have hY :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
        K * Real.sqrt E3 := by
    have hact := happ Correction T (Bc 1) (hBc 1 zero_le_one)
      (by simpa only [covariantJetNormSq, Nat.reduceAdd] using hCorrection)
    have hmul := mul_le_mul_of_nonneg_left hT3
      (mul_nonneg hCapp (hBc 1 zero_le_one))
    exact hact.trans (by simpa only [K] using hmul)
  have hvec :
      galerkinFirstOrderActionFixedVectorBackground (I := I) (M := M) g gBase hR hδ_lt hreal F c =
        smoothCcToTensorHs (I := I) (M := M) g ((1 : ℕ) : ℝ) Y := by
    rfl
  have hmass :
      (∑ i ∈ F, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (2 : ℝ) *
          ((galerkinFirstOrderActionFixedVectorBackground (I := I) (M := M) g gBase
            hR hδ_lt hreal F c).coeff i) ^ 2) ≤
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ^ 2 := by
    simpa only [hvec, smoothCcToTensorHs_coeff] using
      TensorHilbert.CovariantJet.cc_partial_le_norm (I := I) (M := M) g 2 (2 : ℝ) Y F
  have hmassK :
      (∑ i ∈ F, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (2 : ℝ) *
          ((galerkinFirstOrderActionFixedVectorBackground (I := I) (M := M) g gBase
            hR hδ_lt hreal F c).coeff i) ^ 2) ≤ K ^ 2 * E3 := by
    calc
      _ ≤ ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ^ 2 := hmass
      _ ≤ (K * Real.sqrt E3) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hY 2
      _ = K ^ 2 * (Real.sqrt E3) ^ 2 := by ring
      _ = K ^ 2 * E3 := by rw [Real.sq_sqrt hE3]
  have hcross := Tensor.SobolevScale.Pairing.CrossScaleCauchySchwarz.TensorHeatEquation.two_abs_cross_le_eps (I := I) (M := M)
    F (3 : ℝ) c
      (fun i => (galerkinFirstOrderActionFixedVectorBackground (I := I) (M := M) g gBase
        hR hδ_lt hreal F c).coeff i) hη
  norm_num at hcross
  calc
    2 * |galerkinFirstOrderActionFixedPairingBackground (I := I) (M := M) g gBase
        hR hδ_lt hreal F c 3| ≤
        η * (∑ i ∈ F,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) * (c i) ^ 2) +
        η⁻¹ * (∑ i ∈ F,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (2 : ℝ) *
            ((galerkinFirstOrderActionFixedVectorBackground (I := I) (M := M) g gBase
              hR hδ_lt hreal F c).coeff i) ^ 2) := by
          simpa only [galerkinFirstOrderActionFixedPairingBackground] using hcross
    _ ≤ η * (∑ i ∈ F,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) * (c i) ^ 2) +
        η⁻¹ * (K ^ 2 * E3) := by
          exact add_le_add (le_refl _)
            (mul_le_mul_of_nonneg_left hmassK (inv_nonneg.mpr hη.le))
    _ = η * (∑ i ∈ F,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) * (c i) ^ 2) +
        G * (∑ i ∈ F,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) * (c i) ^ 2) := by
          simp only [G, E3]
          ring

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Background.FirstOrder
