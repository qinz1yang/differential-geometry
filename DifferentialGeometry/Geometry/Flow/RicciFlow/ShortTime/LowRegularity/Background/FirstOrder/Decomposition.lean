module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.Time.FirstOrderCoefficientRegularity
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertRealizationBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.Lifting.LowerScaleCoefficientBounds

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Background.FirstOrder

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Analysis.Sobolev (covariantJetNormSq covariantJetNormSq_sub_le exists_covariantJetNormSq_le_spectralSobolevNorm_sq)
open DifferentialGeometry.Geometry.Connection.CovariantGradient (iteratedCovGrad iteratedCovGrad_zero)
open DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral (operatorFieldApply)
open DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral (operatorFieldApplication_add_left)
open DifferentialGeometry.Geometry.Connection.OperatorField (operatorFieldComposition_add_left operatorFieldComposition_zero_eq_operatorFieldApply operatorFieldComposition_zero_left)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet (ccTensorToHs ccTensorToHs_add)
open DifferentialGeometry.Analysis.Spectral (ccToHsLin ccToHsLin_apply ccToHsLin_dense deTurckSmoothRemainder iteratedCovGrad_smul)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

noncomputable def firstOrderCoreActionCoefficientsBackground
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) : LowRegularity.Action.Remainder.LowerScaleActionCoefficients g where
  zeroOrderCoefficient := 0
  firstOrderCoefficient := (Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
    g gB hρ hδ0 hδ_le hreal T).firstOrderCoefficient
  secondOrderCoefficient := 0

noncomputable def firstOrderCoreActionCoefficients
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) : LowRegularity.Action.Remainder.LowerScaleActionCoefficients g :=
  firstOrderCoreActionCoefficientsBackground (I := I) (M := M) g g hρ hδ0 hδ_le hreal T

noncomputable def combinedLowerScaleActionCoefficients
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) : LowRegularity.Action.Remainder.LowerScaleActionCoefficients g where
  zeroOrderCoefficient := (radialLowerScaleActionCoefficients (I := I) (M := M)
    g hρ hδ0 hδ_le hreal T).zeroOrderCoefficient
  firstOrderCoefficient := (radialLowerScaleActionCoefficients (I := I) (M := M)
      g hρ hδ0 hδ_le hreal T).firstOrderCoefficient +
    (Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
      g g hρ hδ0 hδ_le hreal T).firstOrderCoefficient
  secondOrderCoefficient := (Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
    g g hρ hδ0 hδ_le hreal T).secondOrderCoefficient

private theorem combinedLowerScaleActionCoefficients_C0
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) :
    (combinedLowerScaleActionCoefficients (I := I) (M := M)
        g hρ hδ0 hδ_le hreal T).zeroOrderCoefficient =
      (radialLowerScaleActionCoefficients (I := I) (M := M)
        g hρ hδ0 hδ_le hreal T).zeroOrderCoefficient := by
  rfl

private theorem combinedLowerScaleActionCoefficients_C1
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) :
    (combinedLowerScaleActionCoefficients (I := I) (M := M)
        g hρ hδ0 hδ_le hreal T).firstOrderCoefficient =
      (radialLowerScaleActionCoefficients (I := I) (M := M)
          g hρ hδ0 hδ_le hreal T).firstOrderCoefficient +
        (Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
          g g hρ hδ0 hδ_le hreal T).firstOrderCoefficient := by
  rfl

private theorem combinedLowerScaleActionCoefficients_C2
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) :
    (combinedLowerScaleActionCoefficients (I := I) (M := M)
        g hρ hδ0 hδ_le hreal T).secondOrderCoefficient =
      (Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
        g g hρ hδ0 hδ_le hreal T).secondOrderCoefficient := by
  rfl

theorem combinedLowerScaleActionCoefficients_firstOrderActionSecondToFirstOrder
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T W : SmoothCcTensor g 0 2) :
    ((radialLowerScaleActionCoefficients (I := I) (M := M)
          g hρ hδ0 hδ_le hreal T).firstOrderActionSecondToFirstOrder (I := I) (M := M) +
        (firstOrderCoreActionCoefficients (I := I) (M := M)
          g hρ hδ0 hδ_le hreal T).firstOrderActionSecondToFirstOrder (I := I) (M := M))
        (ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) W) =
      ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
        ((combinedLowerScaleActionCoefficients (I := I) (M := M)
          g hρ hδ0 hδ_le hreal T).firstOrderAction (I := I) (M := M) W) := by
  let C := radialLowerScaleActionCoefficients (I := I) (M := M)
    g hρ hδ0 hδ_le hreal T
  let O := firstOrderCoreActionCoefficients (I := I) (M := M)
    g hρ hδ0 hδ_le hreal T
  let F := combinedLowerScaleActionCoefficients (I := I) (M := M)
    g hρ hδ0 hδ_le hreal T
  change (C.firstOrderActionSecondToFirstOrder (I := I) (M := M) + O.firstOrderActionSecondToFirstOrder (I := I) (M := M))
      (ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) W) =
    ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
      (F.firstOrderAction (I := I) (M := M) W)
  have hcore :
      C.firstOrderAction (I := I) (M := M) W + O.firstOrderAction (I := I) (M := M) W =
        F.firstOrderAction (I := I) (M := M) W := by
    simp only [C, O, F, combinedLowerScaleActionCoefficients, firstOrderCoreActionCoefficients, firstOrderCoreActionCoefficientsBackground, LowRegularity.Action.Remainder.LowerScaleActionCoefficients.firstOrderAction,
      ← operatorFieldComposition_zero_eq_operatorFieldApply, operatorFieldComposition_zero_left, operatorFieldComposition_add_left,
      zero_add, add_assoc]
  rw [add_apply,
    LowRegularity.Action.firstOrderActionSecondToFirstOrder_apply_ccTensorToHs (I := I) (M := M) hDim g C W,
    LowRegularity.Action.firstOrderActionSecondToFirstOrder_apply_ccTensorToHs (I := I) (M := M) hDim g O W,
    ← ccTensorToHs_add, hcore]

private theorem combinedLowerScaleActionCoefficients_zero
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
          g g hρ hδ0 hδ_le hreal T).zeroOrderCoefficient
        (iteratedCovGrad (I := I) g 0 2 0
          (LowRegularity.Time.lowRadial (I := I) (M := M) g ρ T)) =
      (radialLowerScaleActionCoefficients (I := I) (M := M)
          g hρ hδ0 hδ_le hreal T).firstOrderAction (I := I) (M := M)
        (LowRegularity.Time.lowRadial (I := I) (M := M) g ρ T) := by
  simpa only [Background.Time.lowCoreActionCoefficientsBackground, iteratedCovGrad_zero] using
    radialLowerScaleActionCoefficients_apply_self (I := I) (M := M)
      g hρ hδ0 hδ_le hreal T

private theorem combinedLowerScaleActionCoefficients_first
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) :
    let S := LowRegularity.Time.lowRadial (I := I) (M := M) g ρ T
    let A := Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
      g g hρ hδ0 hδ_le hreal T
    let F := combinedLowerScaleActionCoefficients (I := I) (M := M)
      g hρ hδ0 hδ_le hreal T
    A.firstOrderAction (I := I) (M := M) S = F.firstOrderAction (I := I) (M := M) S := by
  dsimp only
  let S := LowRegularity.Time.lowRadial (I := I) (M := M) g ρ T
  let A := Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
    g g hρ hδ0 hδ_le hreal T
  let C := radialLowerScaleActionCoefficients (I := I) (M := M)
    g hρ hδ0 hδ_le hreal T
  let F := combinedLowerScaleActionCoefficients (I := I) (M := M)
    g hρ hδ0 hδ_le hreal T
  change A.firstOrderAction (I := I) (M := M) S = F.firstOrderAction (I := I) (M := M) S
  have hzero := combinedLowerScaleActionCoefficients_zero (I := I) (M := M)
    g hρ hδ0 hδ_le hreal T
  have hF0 : F.zeroOrderCoefficient = C.zeroOrderCoefficient :=
    combinedLowerScaleActionCoefficients_C0 (I := I) (M := M) g hρ hδ0 hδ_le hreal T
  have hF1 : F.firstOrderCoefficient = C.firstOrderCoefficient + A.firstOrderCoefficient :=
    combinedLowerScaleActionCoefficients_C1 (I := I) (M := M) g hρ hδ0 hδ_le hreal T
  simp only [iteratedCovGrad_zero, LowRegularity.Action.Remainder.LowerScaleActionCoefficients.firstOrderAction] at hzero
  rw [LowRegularity.Action.Remainder.LowerScaleActionCoefficients.firstOrderAction, LowRegularity.Action.Remainder.LowerScaleActionCoefficients.firstOrderAction]
  rw [hF0, hF1]
  rw [operatorFieldApplication_add_left, hzero]
  abel

private theorem combinedLowerScaleActionCoefficients_second
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) :
    let S := LowRegularity.Time.lowRadial (I := I) (M := M) g ρ T
    let A := Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
      g g hρ hδ0 hδ_le hreal T
    let F := combinedLowerScaleActionCoefficients (I := I) (M := M)
      g hρ hδ0 hδ_le hreal T
    A.secondOrderAction (I := I) (M := M) S = F.secondOrderAction (I := I) (M := M) S := by
  dsimp only
  let S := LowRegularity.Time.lowRadial (I := I) (M := M) g ρ T
  let A := Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
    g g hρ hδ0 hδ_le hreal T
  let F := combinedLowerScaleActionCoefficients (I := I) (M := M)
    g hρ hδ0 hδ_le hreal T
  change A.secondOrderAction (I := I) (M := M) S = F.secondOrderAction (I := I) (M := M) S
  have hF2 : F.secondOrderCoefficient = A.secondOrderCoefficient :=
    combinedLowerScaleActionCoefficients_C2 (I := I) (M := M) g hρ hδ0 hδ_le hreal T
  rw [LowRegularity.Action.Remainder.LowerScaleActionCoefficients.secondOrderAction, LowRegularity.Action.Remainder.LowerScaleActionCoefficients.secondOrderAction, hF2]

private theorem combinedLowerScaleActionCoefficients_action
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) :
    let S := LowRegularity.Time.lowRadial (I := I) (M := M) g ρ T
    let A := Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
      g g hρ hδ0 hδ_le hreal T
    let F := combinedLowerScaleActionCoefficients (I := I) (M := M)
      g hρ hδ0 hδ_le hreal T
    A.secondOrderAction (I := I) (M := M) S + A.firstOrderAction (I := I) (M := M) S =
      F.secondOrderAction (I := I) (M := M) S + F.firstOrderAction (I := I) (M := M) S := by
  exact congrArg₂ (· + ·)
    (combinedLowerScaleActionCoefficients_second (I := I) (M := M)
      g hρ hδ0 hδ_le hreal T)
    (combinedLowerScaleActionCoefficients_first (I := I) (M := M)
      g hρ hδ0 hδ_le hreal T)

theorem deTurckSmoothRemainder_sub_eq_combined_actions
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) :
    let S := LowRegularity.Time.lowRadial (I := I) (M := M) g ρ T
    let F := combinedLowerScaleActionCoefficients (I := I) (M := M)
      g hρ hδ0 hδ_le hreal T
    deTurckSmoothRemainder (I := I) g g S
          (lt_of_le_of_lt hδ_le (by norm_num))
          (hreal S (LowRegularity.Time.lowRadial_norm (I := I) (M := M) g hρ T)) -
        deTurckSmoothRemainder (I := I) g g
          (0 : SmoothCcTensor g 0 2)
          (lt_of_le_of_lt hδ_le (by norm_num))
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.gFibreOpBound_ccTensorBilinSymm_zero_of_nonneg (I := I) (M := M) g hδ0) =
      F.secondOrderAction (I := I) (M := M) S + F.firstOrderAction (I := I) (M := M) S := by
  exact (Background.Time.lowCoreBackground_split (I := I) (M := M)
    g g hρ hδ0 hδ_le hreal T).trans
      (combinedLowerScaleActionCoefficients_action (I := I) (M := M)
        g hρ hδ0 hδ_le hreal T)

noncomputable def combinedLowerScaleActionCoefficientsBackground
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) : LowRegularity.Action.Remainder.LowerScaleActionCoefficients g where
  zeroOrderCoefficient := (radialLowerScaleActionCoefficients (I := I) (M := M)
      g hρ hδ0 hδ_le hreal T).zeroOrderCoefficient +
    ((Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
        g gB hρ hδ0 hδ_le hreal T).zeroOrderCoefficient -
      (Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
        g g hρ hδ0 hδ_le hreal T).zeroOrderCoefficient)
  firstOrderCoefficient := (radialLowerScaleActionCoefficients (I := I) (M := M)
      g hρ hδ0 hδ_le hreal T).firstOrderCoefficient +
    (Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal T).firstOrderCoefficient
  secondOrderCoefficient := (Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
    g gB hρ hδ0 hδ_le hreal T).secondOrderCoefficient

private theorem combinedLowerScaleActionCoefficientsBackground_C0
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) :
    (combinedLowerScaleActionCoefficientsBackground (I := I) (M := M)
        g gB hρ hδ0 hδ_le hreal T).zeroOrderCoefficient =
      (radialLowerScaleActionCoefficients (I := I) (M := M)
          g hρ hδ0 hδ_le hreal T).zeroOrderCoefficient +
        ((Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
            g gB hρ hδ0 hδ_le hreal T).zeroOrderCoefficient -
          (Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
            g g hρ hδ0 hδ_le hreal T).zeroOrderCoefficient) := by
  rfl

private theorem combinedLowerScaleActionCoefficientsBackground_C1
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) :
    (combinedLowerScaleActionCoefficientsBackground (I := I) (M := M)
        g gB hρ hδ0 hδ_le hreal T).firstOrderCoefficient =
      (radialLowerScaleActionCoefficients (I := I) (M := M)
          g hρ hδ0 hδ_le hreal T).firstOrderCoefficient +
        (Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hρ hδ0 hδ_le hreal T).firstOrderCoefficient := by
  rfl

private theorem combinedLowerScaleActionCoefficientsBackground_C2
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) :
    (combinedLowerScaleActionCoefficientsBackground (I := I) (M := M)
        g gB hρ hδ0 hδ_le hreal T).secondOrderCoefficient =
      (Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
        g gB hρ hδ0 hδ_le hreal T).secondOrderCoefficient := by
  rfl

theorem combinedLowerScaleActionCoefficientsBackground_self
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) :
    combinedLowerScaleActionCoefficientsBackground (I := I) (M := M)
        g g hρ hδ0 hδ_le hreal T =
      combinedLowerScaleActionCoefficients (I := I) (M := M)
        g hρ hδ0 hδ_le hreal T := by
  simp only [combinedLowerScaleActionCoefficientsBackground, combinedLowerScaleActionCoefficients, sub_self, add_zero]

private theorem combinedLowerScaleActionCoefficientsBackground_first
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) :
    let S := LowRegularity.Time.lowRadial (I := I) (M := M) g ρ T
    let A := Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal T
    let F := combinedLowerScaleActionCoefficientsBackground (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal T
    A.firstOrderAction (I := I) (M := M) S = F.firstOrderAction (I := I) (M := M) S := by
  dsimp only
  let S := LowRegularity.Time.lowRadial (I := I) (M := M) g ρ T
  let A := Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
    g gB hρ hδ0 hδ_le hreal T
  let D := Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
    g g hρ hδ0 hδ_le hreal T
  let C := radialLowerScaleActionCoefficients (I := I) (M := M)
    g hρ hδ0 hδ_le hreal T
  let F := combinedLowerScaleActionCoefficientsBackground (I := I) (M := M)
    g gB hρ hδ0 hδ_le hreal T
  change A.firstOrderAction (I := I) (M := M) S = F.firstOrderAction (I := I) (M := M) S
  have hzero := combinedLowerScaleActionCoefficients_zero (I := I) (M := M)
    g hρ hδ0 hδ_le hreal T
  have hF0 : F.zeroOrderCoefficient = C.zeroOrderCoefficient + (A.zeroOrderCoefficient - D.zeroOrderCoefficient) :=
    combinedLowerScaleActionCoefficientsBackground_C0 (I := I) (M := M) g gB hρ hδ0 hδ_le hreal T
  have hF1 : F.firstOrderCoefficient = C.firstOrderCoefficient + A.firstOrderCoefficient :=
    combinedLowerScaleActionCoefficientsBackground_C1 (I := I) (M := M) g gB hρ hδ0 hδ_le hreal T
  have hkey : operatorFieldApply (I := I) (M := M) g 2 2 A.zeroOrderCoefficient S =
      operatorFieldApply (I := I) (M := M) g 2 2 (A.zeroOrderCoefficient - D.zeroOrderCoefficient) S +
        operatorFieldApply (I := I) (M := M) g 2 2 D.zeroOrderCoefficient S := by
    rw [← operatorFieldApplication_add_left, sub_add_cancel]
  simp only [iteratedCovGrad_zero, LowRegularity.Action.Remainder.LowerScaleActionCoefficients.firstOrderAction] at hzero
  rw [LowRegularity.Action.Remainder.LowerScaleActionCoefficients.firstOrderAction, LowRegularity.Action.Remainder.LowerScaleActionCoefficients.firstOrderAction]
  rw [hF0, hF1]
  rw [operatorFieldApplication_add_left, operatorFieldApplication_add_left, hkey, hzero]
  abel

private theorem combinedLowerScaleActionCoefficientsBackground_second
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) :
    let S := LowRegularity.Time.lowRadial (I := I) (M := M) g ρ T
    let A := Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal T
    let F := combinedLowerScaleActionCoefficientsBackground (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal T
    A.secondOrderAction (I := I) (M := M) S = F.secondOrderAction (I := I) (M := M) S := by
  dsimp only
  let S := LowRegularity.Time.lowRadial (I := I) (M := M) g ρ T
  let A := Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
    g gB hρ hδ0 hδ_le hreal T
  let F := combinedLowerScaleActionCoefficientsBackground (I := I) (M := M)
    g gB hρ hδ0 hδ_le hreal T
  change A.secondOrderAction (I := I) (M := M) S = F.secondOrderAction (I := I) (M := M) S
  have hF2 : F.secondOrderCoefficient = A.secondOrderCoefficient :=
    combinedLowerScaleActionCoefficientsBackground_C2 (I := I) (M := M) g gB hρ hδ0 hδ_le hreal T
  rw [LowRegularity.Action.Remainder.LowerScaleActionCoefficients.secondOrderAction, LowRegularity.Action.Remainder.LowerScaleActionCoefficients.secondOrderAction, hF2]

private theorem combinedLowerScaleActionCoefficientsBackground_action
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) :
    let S := LowRegularity.Time.lowRadial (I := I) (M := M) g ρ T
    let A := Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal T
    let F := combinedLowerScaleActionCoefficientsBackground (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal T
    A.secondOrderAction (I := I) (M := M) S + A.firstOrderAction (I := I) (M := M) S =
      F.secondOrderAction (I := I) (M := M) S + F.firstOrderAction (I := I) (M := M) S := by
  exact congrArg₂ (· + ·)
    (combinedLowerScaleActionCoefficientsBackground_second (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal T)
    (combinedLowerScaleActionCoefficientsBackground_first (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal T)

theorem deTurckSmoothRemainder_background_sub_eq_combined_actions
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) :
    let S := LowRegularity.Time.lowRadial (I := I) (M := M) g ρ T
    let F := combinedLowerScaleActionCoefficientsBackground (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal T
    deTurckSmoothRemainder (I := I) g gB S
          (lt_of_le_of_lt hδ_le (by norm_num))
          (hreal S (LowRegularity.Time.lowRadial_norm (I := I) (M := M) g hρ T)) -
        deTurckSmoothRemainder (I := I) g gB
          (0 : SmoothCcTensor g 0 2)
          (lt_of_le_of_lt hδ_le (by norm_num))
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.gFibreOpBound_ccTensorBilinSymm_zero_of_nonneg (I := I) (M := M) g hδ0) =
      F.secondOrderAction (I := I) (M := M) S + F.firstOrderAction (I := I) (M := M) S := by
  exact (Background.Time.lowCoreBackground_split (I := I) (M := M)
    g gB hρ hδ0 hδ_le hreal T).trans
      (combinedLowerScaleActionCoefficientsBackground_action (I := I) (M := M)
        g gB hρ hδ0 hδ_le hreal T)

noncomputable def backgroundDifferenceLowerScaleActionCoefficients
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) : LowRegularity.Action.Remainder.LowerScaleActionCoefficients g where
  zeroOrderCoefficient := (Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal T).zeroOrderCoefficient -
    (Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
      g g hρ hδ0 hδ_le hreal T).zeroOrderCoefficient
  firstOrderCoefficient := 0
  secondOrderCoefficient := 0

private noncomputable def radialFirstOrderActionCoefficientsBackground
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) : LowRegularity.Action.Remainder.LowerScaleActionCoefficients g where
  zeroOrderCoefficient := (radialLowerScaleActionCoefficients (I := I) (M := M)
      g hρ hδ0 hδ_le hreal T).zeroOrderCoefficient +
    (firstOrderCoreActionCoefficientsBackground (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal T).zeroOrderCoefficient
  firstOrderCoefficient := (radialLowerScaleActionCoefficients (I := I) (M := M)
      g hρ hδ0 hδ_le hreal T).firstOrderCoefficient +
    (firstOrderCoreActionCoefficientsBackground (I := I) (M := M)
      g gB hρ hδ0 hδ_le hreal T).firstOrderCoefficient
  secondOrderCoefficient := 0

private theorem combinedBackgroundCoefficient_zero_decomposition
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) :
    (combinedLowerScaleActionCoefficientsBackground (I := I) (M := M)
        g gB hρ hδ0 hδ_le hreal T).zeroOrderCoefficient =
      (radialFirstOrderActionCoefficientsBackground (I := I) (M := M)
          g gB hρ hδ0 hδ_le hreal T).zeroOrderCoefficient +
        (backgroundDifferenceLowerScaleActionCoefficients (I := I) (M := M)
          g gB hρ hδ0 hδ_le hreal T).zeroOrderCoefficient := by
  simp only [combinedLowerScaleActionCoefficientsBackground, radialFirstOrderActionCoefficientsBackground, backgroundDifferenceLowerScaleActionCoefficients, firstOrderCoreActionCoefficientsBackground, add_zero]

private theorem combinedBackgroundCoefficient_one_decomposition
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) :
    (combinedLowerScaleActionCoefficientsBackground (I := I) (M := M)
        g gB hρ hδ0 hδ_le hreal T).firstOrderCoefficient =
      (radialFirstOrderActionCoefficientsBackground (I := I) (M := M)
          g gB hρ hδ0 hδ_le hreal T).firstOrderCoefficient +
        (backgroundDifferenceLowerScaleActionCoefficients (I := I) (M := M)
          g gB hρ hδ0 hδ_le hreal T).firstOrderCoefficient := by
  simp only [combinedLowerScaleActionCoefficientsBackground, radialFirstOrderActionCoefficientsBackground, backgroundDifferenceLowerScaleActionCoefficients, firstOrderCoreActionCoefficientsBackground, add_zero]

theorem combinedLowerScaleActionCoefficientsBackground_firstOrderActionThirdToSecondOrder_decomposition
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) :
    (combinedLowerScaleActionCoefficientsBackground (I := I) (M := M)
        g gB hρ hδ0 hδ_le hreal T).firstOrderActionThirdToSecondOrder (I := I) (M := M) =
      ((radialLowerScaleActionCoefficients (I := I) (M := M)
          g hρ hδ0 hδ_le hreal T).firstOrderActionThirdToSecondOrder (I := I) (M := M) +
        (firstOrderCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hρ hδ0 hδ_le hreal T).firstOrderActionThirdToSecondOrder (I := I) (M := M)) +
      (backgroundDifferenceLowerScaleActionCoefficients (I := I) (M := M)
        g gB hρ hδ0 hδ_le hreal T).firstOrderActionThirdToSecondOrder (I := I) (M := M) := by
  rw [LowRegularity.Action.firstOrderActionThirdToSecondOrder_add (I := I) (M := M) hDim g
      (radialFirstOrderActionCoefficientsBackground (I := I) (M := M) g gB hρ hδ0 hδ_le hreal T)
      (backgroundDifferenceLowerScaleActionCoefficients (I := I) (M := M) g gB hρ hδ0 hδ_le hreal T)
      (combinedLowerScaleActionCoefficientsBackground (I := I) (M := M) g gB hρ hδ0 hδ_le hreal T)
      (combinedBackgroundCoefficient_zero_decomposition (I := I) (M := M) g gB hρ hδ0 hδ_le hreal T)
      (combinedBackgroundCoefficient_one_decomposition (I := I) (M := M) g gB hρ hδ0 hδ_le hreal T),
    LowRegularity.Action.firstOrderActionThirdToSecondOrder_add (I := I) (M := M) hDim g
      (radialLowerScaleActionCoefficients (I := I) (M := M) g hρ hδ0 hδ_le hreal T)
      (firstOrderCoreActionCoefficientsBackground (I := I) (M := M) g gB hρ hδ0 hδ_le hreal T)
      (radialFirstOrderActionCoefficientsBackground (I := I) (M := M) g gB hρ hδ0 hδ_le hreal T)
      rfl rfl]

theorem combinedLowerScaleActionCoefficientsBackground_firstOrderActionSecondToFirstOrder_decomposition
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (T : SmoothCcTensor g 0 2) :
    (combinedLowerScaleActionCoefficientsBackground (I := I) (M := M)
        g gB hρ hδ0 hδ_le hreal T).firstOrderActionSecondToFirstOrder (I := I) (M := M) =
      ((radialLowerScaleActionCoefficients (I := I) (M := M)
          g hρ hδ0 hδ_le hreal T).firstOrderActionSecondToFirstOrder (I := I) (M := M) +
        (firstOrderCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hρ hδ0 hδ_le hreal T).firstOrderActionSecondToFirstOrder (I := I) (M := M)) +
      (backgroundDifferenceLowerScaleActionCoefficients (I := I) (M := M)
        g gB hρ hδ0 hδ_le hreal T).firstOrderActionSecondToFirstOrder (I := I) (M := M) := by
  rw [LowRegularity.Action.firstOrderActionSecondToFirstOrder_add (I := I) (M := M) hDim g
      (radialFirstOrderActionCoefficientsBackground (I := I) (M := M) g gB hρ hδ0 hδ_le hreal T)
      (backgroundDifferenceLowerScaleActionCoefficients (I := I) (M := M) g gB hρ hδ0 hδ_le hreal T)
      (combinedLowerScaleActionCoefficientsBackground (I := I) (M := M) g gB hρ hδ0 hδ_le hreal T)
      (combinedBackgroundCoefficient_zero_decomposition (I := I) (M := M) g gB hρ hδ0 hδ_le hreal T)
      (combinedBackgroundCoefficient_one_decomposition (I := I) (M := M) g gB hρ hδ0 hδ_le hreal T),
    LowRegularity.Action.firstOrderActionSecondToFirstOrder_add (I := I) (M := M) hDim g
      (radialLowerScaleActionCoefficients (I := I) (M := M) g hρ hδ0 hδ_le hreal T)
      (firstOrderCoreActionCoefficientsBackground (I := I) (M := M) g gB hρ hδ0 hδ_le hreal T)
      (radialFirstOrderActionCoefficientsBackground (I := I) (M := M) g gB hρ hδ0 hδ_le hreal T)
      rfl rfl]

noncomputable abbrev metricThirdOrderSobolevToMetricH2
    (g : SmoothRiemannianMetric I M) :
    DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →L[ℝ]
      DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g :=
  Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g)
    (r := 0) (s := 2) (by norm_num)

noncomputable abbrev metricH2ToMetricH1
    (g : SmoothRiemannianMetric I M) :
    DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g →L[ℝ]
      DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g :=
  Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g)
    (r := 0) (s := 2) (by norm_num)

theorem exists_background_first_order_continuous_operator_extensions
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧
      ∀ {ρ δ : ℝ} (hρ : 0 < ρ) (_ : ρ ≤ ρ0)
        (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
        (hreal : ∀ S : SmoothCcTensor g 0 2,
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
            gFibreOpBound (I := I) (M := M) g
              (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ),
      ∃ Z L : ℝ, 0 ≤ Z ∧ 0 ≤ L ∧
        ∃ FHi : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →
              (DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →L[ℝ]
                DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g),
          ∃ FLo : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →
              (DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g →L[ℝ]
                DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g),
            Continuous FHi ∧ Continuous FLo ∧
            (∀ S : SmoothCcTensor g 0 2,
              FHi (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S) =
                (radialLowerScaleActionCoefficients (I := I) (M := M)
                  g hρ.le hδ0 hδ_le hreal S).firstOrderActionThirdToSecondOrder
                    (I := I) (M := M) +
                (firstOrderCoreActionCoefficientsBackground (I := I) (M := M)
                  g gB hρ.le hδ0 hδ_le hreal S).firstOrderActionThirdToSecondOrder
                    (I := I) (M := M)) ∧
            (∀ S : SmoothCcTensor g 0 2,
              FLo (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S) =
                (radialLowerScaleActionCoefficients (I := I) (M := M)
                  g hρ.le hδ0 hδ_le hreal S).firstOrderActionSecondToFirstOrder
                    (I := I) (M := M) +
                (firstOrderCoreActionCoefficientsBackground (I := I) (M := M)
                  g gB hρ.le hδ0 hδ_le hreal S).firstOrderActionSecondToFirstOrder
                    (I := I) (M := M)) ∧
            (∀ x : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g,
              ‖FHi x‖ ≤ Z + L * ‖x‖) ∧
            (∀ x : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g,
              ‖FLo x‖ ≤ Z + L * ‖x‖) ∧
            (∀ x : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g,
              (FirstOrder.metricH2ToMetricH1 (I := I) (M := M) g).comp (FHi x) =
                (FLo x).comp (FirstOrder.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g)) := by
  obtain ⟨ρc, hρc, hc⟩ := Background.Time.exists_radialLowerScaleActionCoefficients_continuous_operator_extensions (I := I) (M := M) hDim g
  obtain ⟨ρo, hρo, ho⟩ := Background.Time.exists_backgroundFirstOrderCoefficient_continuous_operator_extensions (I := I) (M := M) hDim g gB
  let ρ0 : ℝ := min ρc ρo
  have hρ0 : 0 < ρ0 := lt_min hρc hρo
  refine ⟨ρ0, hρ0, ?_⟩
  intro ρ δ hρ hρρ0 hδ0 hδ_le hreal
  have hρc' : ρ ≤ ρc := hρρ0.trans (min_le_left _ _)
  have hρo' : ρ ≤ ρo := hρρ0.trans (min_le_right _ _)
  obtain ⟨Zc, Lc, hZc, hLc, FcHi, FcLo, hFcHi, hFcLo,
      hcHiCore, hcLoCore, hcHiBd, hcLoBd, hcComm⟩ :=
    hc hρ hρc' hδ0 hδ_le hreal
  obtain ⟨Zo, Lo, hZo, hLo, FoHi, FoLo, hFoHi, hFoLo,
      hoHiCore, hoLoCore, hoHiBd, hoLoBd, hoComm⟩ :=
    ho hρ hρo' hδ0 hδ_le hreal
  let Z : ℝ := Zc + Zo
  let L : ℝ := Lc + Lo
  let FHi : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →
      (DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →L[ℝ]
        DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g) := fun x => FcHi x + FoHi x
  let FLo : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →
      (DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g →L[ℝ]
        DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) := fun x => FcLo x + FoLo x
  have hZ : 0 ≤ Z := add_nonneg hZc hZo
  have hL : 0 ≤ L := add_nonneg hLc hLo
  have hFHi : Continuous FHi := hFcHi.add hFoHi
  have hFLo : Continuous FLo := hFcLo.add hFoLo
  have hFHiBd : ∀ x : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g,
      ‖FHi x‖ ≤ Z + L * ‖x‖ := by
    intro x
    calc
      ‖FHi x‖ ≤ ‖FcHi x‖ + ‖FoHi x‖ := by
        simpa only [FHi] using norm_add_le (FcHi x) (FoHi x)
      _ ≤ (Zc + Lc * ‖x‖) + (Zo + Lo * ‖x‖) :=
        add_le_add (hcHiBd x) (hoHiBd x)
      _ = Z + L * ‖x‖ := by
        simp only [Z, L]
        ring
  have hFLoBd : ∀ x : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g,
      ‖FLo x‖ ≤ Z + L * ‖x‖ := by
    intro x
    calc
      ‖FLo x‖ ≤ ‖FcLo x‖ + ‖FoLo x‖ := by
        simpa only [FLo] using norm_add_le (FcLo x) (FoLo x)
      _ ≤ (Zc + Lc * ‖x‖) + (Zo + Lo * ‖x‖) :=
        add_le_add (hcLoBd x) (hoLoBd x)
      _ = Z + L * ‖x‖ := by
        simp only [Z, L]
        ring
  have hHiCore : ∀ S : SmoothCcTensor g 0 2,
      FHi (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S) =
        (radialLowerScaleActionCoefficients (I := I) (M := M)
          g hρ.le hδ0 hδ_le hreal S).firstOrderActionThirdToSecondOrder (I := I) (M := M) +
        (firstOrderCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hρ.le hδ0 hδ_le hreal S).firstOrderActionThirdToSecondOrder (I := I) (M := M) := by
    intro S
    rw [show FHi (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S) =
        FcHi (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S) +
          FoHi (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S) by rfl,
      hcHiCore S, hoHiCore S]
    rfl
  have hLoCore : ∀ S : SmoothCcTensor g 0 2,
      FLo (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S) =
        (radialLowerScaleActionCoefficients (I := I) (M := M)
          g hρ.le hδ0 hδ_le hreal S).firstOrderActionSecondToFirstOrder (I := I) (M := M) +
        (firstOrderCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hρ.le hδ0 hδ_le hreal S).firstOrderActionSecondToFirstOrder (I := I) (M := M) := by
    intro S
    rw [show FLo (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S) =
        FcLo (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S) +
          FoLo (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S) by rfl,
      hcLoCore S, hoLoCore S]
    rfl
  have hcomm : ∀ x : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g,
      (FirstOrder.metricH2ToMetricH1 (I := I) (M := M) g).comp (FHi x) =
        (FLo x).comp (FirstOrder.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g) := by
    intro x
    apply ContinuousLinearMap.ext
    intro v
    have h1 := DFunLike.congr_fun (hcComm x) v
    have h2 := DFunLike.congr_fun (hoComm x) v
    simp only [ContinuousLinearMap.comp_apply] at h1 h2
    have hv : FHi x v = FcHi x v + FoHi x v := rfl
    have hw : FLo x (FirstOrder.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g v) =
        FcLo x (FirstOrder.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g v) +
          FoLo x (FirstOrder.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g v) := rfl
    simp only [ContinuousLinearMap.comp_apply, hv, hw, map_add, h1, h2]
  exact ⟨Z, L, hZ, hL, FHi, FLo, hFHi, hFLo,
    hHiCore, hLoCore, hFHiBd, hFLoBd, hcomm⟩

theorem exists_first_order_continuous_operator_extensions
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧
      ∀ {ρ δ : ℝ} (hρ : 0 < ρ) (_ : ρ ≤ ρ0)
        (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
        (hreal : ∀ S : SmoothCcTensor g 0 2,
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
            gFibreOpBound (I := I) (M := M) g
              (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ),
      ∃ Z L : ℝ, 0 ≤ Z ∧ 0 ≤ L ∧
        ∃ FHi : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →
              (DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →L[ℝ]
                DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g),
          ∃ FLo : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →
              (DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g →L[ℝ]
                DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g),
            Continuous FHi ∧ Continuous FLo ∧
            (∀ S : SmoothCcTensor g 0 2,
              FHi (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S) =
                (radialLowerScaleActionCoefficients (I := I) (M := M)
                  g hρ.le hδ0 hδ_le hreal S).firstOrderActionThirdToSecondOrder
                    (I := I) (M := M) +
                (firstOrderCoreActionCoefficients (I := I) (M := M)
                  g hρ.le hδ0 hδ_le hreal S).firstOrderActionThirdToSecondOrder
                    (I := I) (M := M)) ∧
            (∀ S : SmoothCcTensor g 0 2,
              FLo (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S) =
                (radialLowerScaleActionCoefficients (I := I) (M := M)
                  g hρ.le hδ0 hδ_le hreal S).firstOrderActionSecondToFirstOrder
                    (I := I) (M := M) +
                (firstOrderCoreActionCoefficients (I := I) (M := M)
                  g hρ.le hδ0 hδ_le hreal S).firstOrderActionSecondToFirstOrder
                    (I := I) (M := M)) ∧
            (∀ x : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g,
              ‖FHi x‖ ≤ Z + L * ‖x‖) ∧
            (∀ x : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g,
              ‖FLo x‖ ≤ Z + L * ‖x‖) ∧
            (∀ x : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g,
              (FirstOrder.metricH2ToMetricH1 (I := I) (M := M) g).comp (FHi x) =
                (FLo x).comp (FirstOrder.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g)) :=
  exists_background_first_order_continuous_operator_extensions (I := I) (M := M) hDim g g

def HasBackgroundDifferenceContinuousOperatorExtensions (g gB : SmoothRiemannianMetric I M) : Prop :=
  ∃ ρ0 : ℝ, 0 < ρ0 ∧
    ∀ {ρ δ : ℝ} (hρ : 0 < ρ) (_ : ρ ≤ ρ0)
      (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
      (hreal : ∀ S : SmoothCcTensor g 0 2,
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
          gFibreOpBound (I := I) (M := M) g
            (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ),
    ∃ Z L : ℝ, 0 ≤ Z ∧ 0 ≤ L ∧
      ∃ GHi : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →
            (DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →L[ℝ]
              DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g),
        ∃ GLo : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →
            (DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g →L[ℝ]
              DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g),
          Continuous GHi ∧ Continuous GLo ∧
          (∀ S : SmoothCcTensor g 0 2,
            GHi (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S) =
              (backgroundDifferenceLowerScaleActionCoefficients (I := I) (M := M)
                g gB hρ.le hδ0 hδ_le hreal S).firstOrderActionThirdToSecondOrder
                  (I := I) (M := M)) ∧
          (∀ S : SmoothCcTensor g 0 2,
            GLo (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S) =
              (backgroundDifferenceLowerScaleActionCoefficients (I := I) (M := M)
                g gB hρ.le hδ0 hδ_le hreal S).firstOrderActionSecondToFirstOrder
                  (I := I) (M := M)) ∧
          (∀ x : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g,
            ‖GHi x‖ ≤ Z + L * ‖x‖) ∧
          (∀ x : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g,
            ‖GLo x‖ ≤ Z + L * ‖x‖) ∧
          (∀ x : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g,
            (FirstOrder.metricH2ToMetricH1 (I := I) (M := M) g).comp (GHi x) =
              (GLo x).comp (FirstOrder.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g))

private noncomputable def zeroBundle
    (g : SmoothRiemannianMetric I M) : LowRegularity.Action.Remainder.LowerScaleActionCoefficients g where
  zeroOrderCoefficient := 0
  firstOrderCoefficient := 0
  secondOrderCoefficient := 0

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [I.Boundaryless] in
private theorem zeroBundle_a1
    (g : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2) :
    (zeroBundle (I := I) (M := M) g).firstOrderAction (I := I) (M := M) W = 0 := by
  simp only [zeroBundle, LowRegularity.Action.Remainder.LowerScaleActionCoefficients.firstOrderAction, ← operatorFieldComposition_zero_eq_operatorFieldApply,
    operatorFieldComposition_zero_left, zero_add]

private theorem zeroBundle_pair
    (g : SmoothRiemannianMetric I M) :
    (zeroBundle (I := I) (M := M) g).firstOrderActionThirdToSecondOrder (I := I) (M := M) = 0 ∧
      (zeroBundle (I := I) (M := M) g).firstOrderActionSecondToFirstOrder (I := I) (M := M) = 0 := by
  obtain ⟨C, _, hpair⟩ := LowRegularity.Action.exists_firstOrderAction_spectralSobolev_extensions (I := I) (M := M) g
  have hHi : ∀ W : SmoothCcTensor g 0 2,
      covariantJetNormSq (I := I) (M := M) g 2
          ((zeroBundle (I := I) (M := M) g).firstOrderAction (I := I) (M := M) W) ≤
        (0 : ℝ) * covariantJetNormSq (I := I) (M := M) g 3 W := by
    intro W
    rw [zeroBundle_a1 (I := I) (M := M),
      DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_zero (I := I) (M := M)]
    simp only [zero_mul]
    exact le_rfl
  have hLo : ∀ W : SmoothCcTensor g 0 2,
      covariantJetNormSq (I := I) (M := M) g 1
          ((zeroBundle (I := I) (M := M) g).firstOrderAction (I := I) (M := M) W) ≤
        (0 : ℝ) * covariantJetNormSq (I := I) (M := M) g 2 W := by
    intro W
    rw [zeroBundle_a1 (I := I) (M := M),
      DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_zero (I := I) (M := M)]
    simp only [zero_mul]
    exact le_rfl
  obtain ⟨hHiNorm, hLoNorm, _⟩ := hpair
    (zeroBundle (I := I) (M := M) g) 0 le_rfl hHi hLo
  constructor
  · refine (ContinuousLinearMap.opNorm_zero_iff _).mp
      (le_antisymm ?_ (norm_nonneg _))
    simpa only [Real.sqrt_zero, mul_zero] using hHiNorm
  · refine (ContinuousLinearMap.opNorm_zero_iff _).mp
      (le_antisymm ?_ (norm_nonneg _))
    simpa only [Real.sqrt_zero, mul_zero] using hLoNorm

private theorem c0bg_aff
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧
      ∀ {ρ δ : ℝ} (hρ : 0 < ρ) (_ : ρ ≤ ρ0)
        (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
        (hreal : ∀ S : SmoothCcTensor g 0 2,
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
            gFibreOpBound (I := I) (M := M) g
              (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ),
      ∃ Z L : ℝ, 0 ≤ Z ∧ 0 ≤ L ∧
        ∀ T : SmoothCcTensor g 0 2,
          ‖(backgroundDifferenceLowerScaleActionCoefficients (I := I) (M := M)
                g gB hρ.le hδ0 hδ_le hreal T).firstOrderActionThirdToSecondOrder (I := I) (M := M)‖ ≤
              Z + L * ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T‖ ∧
            ‖(backgroundDifferenceLowerScaleActionCoefficients (I := I) (M := M)
                g gB hρ.le hδ0 hδ_le hreal T).firstOrderActionSecondToFirstOrder (I := I) (M := M)‖ ≤
              Z + L * ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T‖ := by
  obtain ⟨B0, B1, hB0, hB1, htame⟩ :=
    Background.Lifting.exists_lowerScaleZeroCoefficient_backgroundDifference_covariantJetNormSq_two_tame_bound (I := I) (M := M) hDim g gB
  obtain ⟨C2, hC2, hjet2⟩ := exists_covariantJetNormSq_le_spectralSobolevNorm_sq (I := I) (M := M) g 2 2
  obtain ⟨C3, hC3, hjet3⟩ := exists_covariantJetNormSq_le_spectralSobolevNorm_sq (I := I) (M := M) g 2 3
  obtain ⟨Ca, hCa, hact⟩ := LowRegularity.Action.exists_firstOrderAction_spectralSobolev_difference_bounds (I := I) (M := M) hDim g
  refine ⟨1, one_pos, ?_⟩
  intro ρ δ hρ _ hδ0 hδ_le hreal
  let R2 : ℝ := C2 * ρ
  let Z : ℝ := Ca * B0 R2
  let L : ℝ := Ca * B1 R2 * C3
  have hR2 : 0 ≤ R2 := mul_nonneg hC2 hρ.le
  have hZ : 0 ≤ Z := mul_nonneg hCa (hB0 R2 hR2)
  have hL : 0 ≤ L :=
    mul_nonneg (mul_nonneg hCa (hB1 R2 hR2)) hC3
  refine ⟨Z, L, hZ, hL, ?_⟩
  intro T
  let S : SmoothCcTensor g 0 2 :=
    LowRegularity.Time.lowRadial (I := I) (M := M) g ρ T
  let A : LowRegularity.Action.Remainder.LowerScaleActionCoefficients g := backgroundDifferenceLowerScaleActionCoefficients (I := I) (M := M)
    g gB hρ.le hδ0 hδ_le hreal T
  let A3 : ℝ := C3 *
    ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T‖
  let Q : ℝ := B0 R2 + B1 R2 * A3
  have hA3 : 0 ≤ A3 := mul_nonneg hC3 (norm_nonneg _)
  have hQ : 0 ≤ Q := add_nonneg (hB0 R2 hR2)
    (mul_nonneg (hB1 R2 hR2) hA3)
  have hSρ :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ :=
    LowRegularity.Time.lowRadial_norm (I := I) (M := M) g hρ.le T
  have hSδ : gFibreOpBound (I := I) (M := M) g
      (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ := hreal S hSρ
  have hZδ : gFibreOpBound (I := I) (M := M) g
      (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ :=
    Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.gFibreOpBound_ccTensorBilinSymm_zero_of_nonneg (I := I) (M := M) g hδ0
  have hS2 : covariantJetNormSq (I := I) (M := M) g 2 S ≤ R2 ^ 2 := by
    refine (hjet2 S).trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hC2 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hSρ hC2) 2
  have hS3n :
      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) S‖ ≤
        ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T‖ := by
    have hrad := LowRegularity.Time.lowRadialH3_le (I := I) (M := M) g hρ
      (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T)
    rw [LowRegularity.Time.lowRadialH3_apply_ccToHsLin (I := I) (M := M) g hρ T] at hrad
    simpa only [S, ccToHsLin_apply] using hrad
  have hS3 : covariantJetNormSq (I := I) (M := M) g 3 S ≤ A3 ^ 2 := by
    refine (hjet3 S).trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hC3 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hS3n hC3) 2
  have hraw := htame S hδ_le hδ0 hSδ hZδ R2 A3 hR2 hA3 hS2 hS3
  have hcoeffAct :
      covariantJetNormSq (I := I) (M := M) g 2
          (A.zeroOrderCoefficient - (zeroBundle (I := I) (M := M) g).zeroOrderCoefficient) +
        covariantJetNormSq (I := I) (M := M) g 2
          (A.firstOrderCoefficient - (zeroBundle (I := I) (M := M) g).firstOrderCoefficient) ≤ Q ^ 2 := by
    have hC1 :
        covariantJetNormSq (I := I) (M := M) g 2
            (A.firstOrderCoefficient - (zeroBundle (I := I) (M := M) g).firstOrderCoefficient) = 0 := by
      simp only [A, backgroundDifferenceLowerScaleActionCoefficients, zeroBundle, sub_zero]
      exact DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_zero (I := I) (M := M) g (r := 3) (s := 2) (m := 2)
    have hcoreB :
        Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
            g gB hρ.le hδ0 hδ_le hreal T =
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g gB S
            (lt_of_le_of_lt hδ_le (by norm_num)) hSδ hZδ := by
      unfold Background.Time.lowCoreActionCoefficientsBackground
      dsimp only [S]
    have hcoreSelf :
        Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
            g g hρ.le hδ0 hδ_le hreal T =
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g g S
            (lt_of_le_of_lt hδ_le (by norm_num)) hSδ hZδ := by
      unfold Background.Time.lowCoreActionCoefficientsBackground
      dsimp only [S]
    have hA0 :
        A.zeroOrderCoefficient -
            (zeroBundle (I := I) (M := M) g).zeroOrderCoefficient =
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g gB S
              (lt_of_le_of_lt hδ_le (by norm_num)) hSδ hZδ).zeroOrderCoefficient -
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g g S
              (lt_of_le_of_lt hδ_le (by norm_num)) hSδ hZδ).zeroOrderCoefficient := by
      change
        ((Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
              g gB hρ.le hδ0 hδ_le hreal T).zeroOrderCoefficient -
            (Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
              g g hρ.le hδ0 hδ_le hreal T).zeroOrderCoefficient) - 0 = _
      rw [sub_zero, hcoreB, hcoreSelf]
    rw [hC1, add_zero]
    rw [hA0]
    exact hraw
  have hop := hact A (zeroBundle (I := I) (M := M) g) Q hQ hcoeffAct
  obtain ⟨hzHi, hzLo⟩ := zeroBundle_pair (I := I) (M := M) g
  constructor
  · calc
      ‖A.firstOrderActionThirdToSecondOrder (I := I) (M := M)‖ ≤ Ca * Q := by
        simpa only [hzHi, sub_zero] using hop.1
      _ = Z + L * ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T‖ := by
        simp only [Q, A3, Z, L]
        ring
  · calc
      ‖A.firstOrderActionSecondToFirstOrder (I := I) (M := M)‖ ≤ Ca * Q := by
        simpa only [hzLo, sub_zero] using hop.2
      _ = Z + L * ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T‖ := by
        simp only [Q, A3, Z, L]
        ring

private theorem c0bg_pair_factor
    (bs b0 b1 a c2 c3 lr d : ℝ) :
    (bs * (1 + a ^ 2) * (c3 * lr * d + c2 * d + d)) ^ 2 +
        (b0 * (c3 * lr * d) + b1 * (c2 * d) +
          b1 * a * (c2 * d) + b1 * d + b1 * a * d) ^ 2 =
      ((bs * (1 + a ^ 2) * (c3 * lr + c2 + 1)) ^ 2 +
        (b0 * (c3 * lr) + b1 * c2 + b1 * a * c2 + b1 + b1 * a) ^ 2) * d ^ 2 := by
  have hp : c3 * lr * d + c2 * d + d = (c3 * lr + c2 + 1) * d := by ring
  have hq : b0 * (c3 * lr * d) + b1 * (c2 * d) +
      b1 * a * (c2 * d) + b1 * d + b1 * a * d =
      (b0 * (c3 * lr) + b1 * c2 + b1 * a * c2 + b1 + b1 * a) * d := by ring
  rw [hp, hq, ← mul_assoc]
  conv_lhs =>
    rhs
    rw [mul_pow]
  conv_lhs =>
    lhs
    rw [mul_pow]
  rw [add_mul]

private theorem c0bg_pair
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ ρ0 : ℝ, 0 < ρ0 ∧
      ∀ {ρ δ : ℝ} (hρ : 0 < ρ) (_ : ρ ≤ ρ0)
        (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
        (hreal : ∀ S : SmoothCcTensor g 0 2,
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
            gFibreOpBound (I := I) (M := M) g
              (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
        (r : ℝ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ T U : SmoothCcTensor g 0 2,
        ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T‖ ≤ r →
        ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U‖ ≤ r →
        let AT := backgroundDifferenceLowerScaleActionCoefficients (I := I) (M := M)
          g gB hρ.le hδ0 hδ_le hreal T
        let AU := backgroundDifferenceLowerScaleActionCoefficients (I := I) (M := M)
          g gB hρ.le hδ0 hδ_le hreal U
        ‖AT.firstOrderActionThirdToSecondOrder (I := I) (M := M) - AU.firstOrderActionThirdToSecondOrder (I := I) (M := M)‖ ≤
            K * ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T -
              ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U‖ ∧
          ‖AT.firstOrderActionSecondToFirstOrder (I := I) (M := M) - AU.firstOrderActionSecondToFirstOrder (I := I) (M := M)‖ ≤
            K * ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T -
              ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U‖ := by
  obtain ⟨ρb, Bsb, B0b, B1b, hρb, hBsb, hB0b, hB1b, hb⟩ :=
    zeroOrderBackgroundCoefficient_pairing_h2_bound (I := I) (M := M) hDim g gB
  obtain ⟨ρs, Bss, B0s, B1s, hρs, hBss, hB0s, hB1s, hs⟩ :=
    zeroOrderBackgroundCoefficient_pairing_h2_bound (I := I) (M := M) hDim g g
  obtain ⟨C2, hC2, hjet2⟩ := exists_covariantJetNormSq_le_spectralSobolevNorm_sq (I := I) (M := M) g 2 2
  obtain ⟨C3, hC3, hjet3⟩ := exists_covariantJetNormSq_le_spectralSobolevNorm_sq (I := I) (M := M) g 2 3
  obtain ⟨Ca, hCa, hact⟩ := LowRegularity.Action.exists_firstOrderAction_spectralSobolev_difference_bounds (I := I) (M := M) hDim g
  refine ⟨min ρb ρs, lt_min hρb hρs, ?_⟩
  intro ρ δ hρ hρρ0 hδ0 hδ_le hreal r
  have hρb' : ρ ≤ ρb := hρρ0.trans (min_le_left _ _)
  have hρs' : ρ ≤ ρs := hρρ0.trans (min_le_right _ _)
  let r0 : ℝ := max r 0
  let R2 : ℝ := C2 * ρ
  let A3 : ℝ := C3 * r0
  let Lr : ℝ := 1 + (1 / ρ) * r0
  let W : ℝ := C3 * Lr + C2 + 1
  let Pb : ℝ := Bsb R2 * (1 + A3 ^ 2) * W
  let Qb : ℝ := B0b R2 * (C3 * Lr) + B1b R2 * C2 +
    B1b R2 * A3 * C2 + B1b R2 + B1b R2 * A3
  let Ps : ℝ := Bss R2 * (1 + A3 ^ 2) * W
  let Qs : ℝ := B0s R2 * (C3 * Lr) + B1s R2 * C2 +
    B1s R2 * A3 * C2 + B1s R2 + B1s R2 * A3
  let Ebg : ℝ := 4 * (Pb ^ 2 + Qb ^ 2 + Ps ^ 2 + Qs ^ 2)
  let Kc : ℝ := Real.sqrt Ebg
  have hr0 : 0 ≤ r0 := le_max_right r 0
  have hR2 : 0 ≤ R2 := mul_nonneg hC2 hρ.le
  have hA3 : 0 ≤ A3 := mul_nonneg hC3 hr0
  have hLr : 0 ≤ Lr := by
    simp only [Lr]
    positivity
  have hEbg : 0 ≤ Ebg := by
    simp only [Ebg]
    positivity
  have hKc : 0 ≤ Kc := Real.sqrt_nonneg _
  have hKcsq : Kc ^ 2 = Ebg := Real.sq_sqrt hEbg
  refine ⟨Ca * Kc, mul_nonneg hCa hKc, ?_⟩
  intro T U hTr hUr
  let D : ℝ :=
    ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T -
      ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U‖
  let D2 : ℝ := C2 * D
  let D3 : ℝ := C3 * Lr * D
  let S : SmoothCcTensor g 0 2 := LowRegularity.Time.lowRadial (I := I) (M := M) g ρ T
  let V : SmoothCcTensor g 0 2 := LowRegularity.Time.lowRadial (I := I) (M := M) g ρ U
  have hD : 0 ≤ D := norm_nonneg _
  have hD2 : 0 ≤ D2 := mul_nonneg hC2 hD
  have hD3 : 0 ≤ D3 := mul_nonneg (mul_nonneg hC3 hLr) hD
  have hTr0 : ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T‖ ≤ r0 :=
    hTr.trans (le_max_left r 0)
  have hUr0 : ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U‖ ≤ r0 :=
    hUr.trans (le_max_left r 0)
  have hSρ : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ :=
    LowRegularity.Time.lowRadial_norm (I := I) (M := M) g hρ.le T
  have hVρ : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) V‖ ≤ ρ :=
    LowRegularity.Time.lowRadial_norm (I := I) (M := M) g hρ.le U
  have hSδ : gFibreOpBound (I := I) (M := M) g
      (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ := hreal S hSρ
  have hVδ : gFibreOpBound (I := I) (M := M) g
      (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g V) δ := hreal V hVρ
  have hZδ : gFibreOpBound (I := I) (M := M) g
      (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ :=
    Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.gFibreOpBound_ccTensorBilinSymm_zero_of_nonneg (I := I) (M := M) g hδ0
  have hS2 : covariantJetNormSq (I := I) (M := M) g 2 S ≤ R2 ^ 2 := by
    refine (hjet2 S).trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hC2 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hSρ hC2) 2
  have hV2 : covariantJetNormSq (I := I) (M := M) g 2 V ≤ R2 ^ 2 := by
    refine (hjet2 V).trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hC2 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hVρ hC2) 2
  have hStop : ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) S‖ ≤ r0 := by
    have hrad := LowRegularity.Time.lowRadialH3_le (I := I) (M := M) g hρ
      (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T)
    rw [LowRegularity.Time.lowRadialH3_apply_ccToHsLin (I := I) (M := M) g hρ T] at hrad
    simpa only [S, ccToHsLin_apply] using hrad.trans hTr0
  have hVtop : ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) V‖ ≤ r0 := by
    have hrad := LowRegularity.Time.lowRadialH3_le (I := I) (M := M) g hρ
      (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U)
    rw [LowRegularity.Time.lowRadialH3_apply_ccToHsLin (I := I) (M := M) g hρ U] at hrad
    simpa only [V, ccToHsLin_apply] using hrad.trans hUr0
  have hS3 : covariantJetNormSq (I := I) (M := M) g 3 S ≤ A3 ^ 2 := by
    refine (hjet3 S).trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hC3 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hStop hC3) 2
  have hV3 : covariantJetNormSq (I := I) (M := M) g 3 V ≤ A3 ^ 2 := by
    refine (hjet3 V).trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hC3 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hVtop hC3) 2
  have hincl :
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
          ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ D := by
    have h := Analysis.Spectral.Tensor.SobolevScale.Embedding.tensorHsInclusion_norm_le (I := I) (M := M)
      (g := g) (r := 0) (s := 2)
      (show (2 : ℝ) ≤ 3 by norm_num)
      (ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T -
        ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U)
    rw [map_sub, RicciDeTurckPairing.tensorHsInclusion_ccTensorToHs_two_three (I := I) (M := M) g T,
      RicciDeTurckPairing.tensorHsInclusion_ccTensorToHs_two_three (I := I) (M := M) g U] at h
    simpa only [D, ccToHsLin_apply] using h
  have hSV2 : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (S - V)‖ ≤ D := by
    rw [show ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (S - V) =
        ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S -
          ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) V by
      simpa only [ccToHsLin_apply] using
        map_sub (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ)) S V]
    exact (LowRegularity.Time.lowRadial_lip (I := I) (M := M) g hρ.le T U).trans hincl
  have hSV2j : covariantJetNormSq (I := I) (M := M) g 2 (S - V) ≤ D2 ^ 2 := by
    refine (hjet2 (S - V)).trans ?_
    exact pow_le_pow_left₀
      (mul_nonneg hC2 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hSV2 hC2) 2
  have hmax :
      max ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ ≤ r0 := by
    simpa only [ccToHsLin_apply] using max_le hTr0 hUr0
  have hprod :
      max ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
          ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ *
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
          ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ r0 * D :=
    mul_le_mul hmax hincl (norm_nonneg _) hr0
  have hSV3 : ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) (S - V)‖ ≤
      Lr * D := by
    rw [show ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) (S - V) =
        ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) S -
          ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) V by
      simpa only [ccToHsLin_apply] using
        map_sub (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ)) S V]
    refine (LowRegularity.Time.lowRadial_h3_sub (I := I) (M := M) g hρ T U).trans ?_
    have hscaled := mul_le_mul_of_nonneg_left hprod
      ((one_div_pos.mpr hρ).le)
    have hscaled' :
        (1 / ρ) *
            max ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
                ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ *
            ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
              ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤
          (1 / ρ) * (r0 * D) := by
      calc
        _ = (1 / ρ) *
            (max ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
                ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ *
              ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
                ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖) := mul_assoc _ _ _
        _ ≤ (1 / ρ) * (r0 * D) := hscaled
    calc
      ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T -
          ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ +
          (1 / ρ) *
            max ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
                ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ *
            ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T -
              ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤
        D + (1 / ρ) * (r0 * D) := by
          change D + _ ≤ D + _
          exact add_le_add_right hscaled' D
      _ = Lr * D := by
        simp only [Lr, add_mul, one_mul, mul_assoc]
  have hSV3j : covariantJetNormSq (I := I) (M := M) g 3 (S - V) ≤ D3 ^ 2 := by
    refine (hjet3 (S - V)).trans ?_
    have hSV3' :
        ‖ccTensorToHs (I := I) (M := M) g 2 ((3 : ℕ) : ℝ) (S - V)‖ ≤
          Lr * D := by
      simpa only [Nat.cast_ofNat] using hSV3
    simpa only [D3, mul_assoc] using pow_le_pow_left₀
      (mul_nonneg hC3 (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hSV3' hC3) 2
  have hbg := hb S V
    (LowRegularity.Time.lowRadial_symm (I := I) (M := M) g ρ T)
    (LowRegularity.Time.lowRadial_symm (I := I) (M := M) g ρ U)
    hδ_le hδ0 hSδ hVδ hZδ
    R2 A3 D2 D3 D hR2 hA3 hD2 hD3 hD
    hS2 hV2 hS3 hV3 hSV2j hSV3j
    (hSρ.trans hρb') (hVρ.trans hρb') hSV2
  have hself := hs S V
    (LowRegularity.Time.lowRadial_symm (I := I) (M := M) g ρ T)
    (LowRegularity.Time.lowRadial_symm (I := I) (M := M) g ρ U)
    hδ_le hδ0 hSδ hVδ hZδ
    R2 A3 D2 D3 D hR2 hA3 hD2 hD3 hD
    hS2 hV2 hS3 hV3 hSV2j hSV3j
    (hSρ.trans hρs') (hVρ.trans hρs') hSV2
  have hbg' : covariantJetNormSq (I := I) (M := M) g 2
      ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g gB S
          (lt_of_le_of_lt hδ_le (by norm_num)) hSδ hZδ).zeroOrderCoefficient -
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g gB V
          (lt_of_le_of_lt hδ_le (by norm_num)) hVδ hZδ).zeroOrderCoefficient) ≤
      2 * (Pb ^ 2 + Qb ^ 2) * D ^ 2 := by
    refine hbg.trans (le_of_eq ?_)
    simpa only [Pb, Qb, D2, D3, W, mul_add, add_mul, mul_assoc] using
      congrArg (fun z : ℝ => 2 * z)
        (c0bg_pair_factor (Bsb R2) (B0b R2) (B1b R2) A3 C2 C3 Lr D)
  have hself' : covariantJetNormSq (I := I) (M := M) g 2
      ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g g S
          (lt_of_le_of_lt hδ_le (by norm_num)) hSδ hZδ).zeroOrderCoefficient -
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g g V
          (lt_of_le_of_lt hδ_le (by norm_num)) hVδ hZδ).zeroOrderCoefficient) ≤
      2 * (Ps ^ 2 + Qs ^ 2) * D ^ 2 := by
    refine hself.trans (le_of_eq ?_)
    simpa only [Ps, Qs, D2, D3, W, mul_add, add_mul, mul_assoc] using
      congrArg (fun z : ℝ => 2 * z)
        (c0bg_pair_factor (Bss R2) (B0s R2) (B1s R2) A3 C2 C3 Lr D)
  let AT : LowRegularity.Action.Remainder.LowerScaleActionCoefficients g := backgroundDifferenceLowerScaleActionCoefficients (I := I) (M := M)
    g gB hρ.le hδ0 hδ_le hreal T
  let AU : LowRegularity.Action.Remainder.LowerScaleActionCoefficients g := backgroundDifferenceLowerScaleActionCoefficients (I := I) (M := M)
    g gB hρ.le hδ0 hδ_le hreal U
  have hsplit : AT.zeroOrderCoefficient - AU.zeroOrderCoefficient =
      ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g gB S
          (lt_of_le_of_lt hδ_le (by norm_num)) hSδ hZδ).zeroOrderCoefficient -
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g gB V
          (lt_of_le_of_lt hδ_le (by norm_num)) hVδ hZδ).zeroOrderCoefficient) -
      ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g g S
          (lt_of_le_of_lt hδ_le (by norm_num)) hSδ hZδ).zeroOrderCoefficient -
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g g V
          (lt_of_le_of_lt hδ_le (by norm_num)) hVδ hZδ).zeroOrderCoefficient) := by
    simp only [AT, AU, backgroundDifferenceLowerScaleActionCoefficients, Background.Time.lowCoreActionCoefficientsBackground, S, V]
    abel
  have hcoeff :
      covariantJetNormSq (I := I) (M := M) g 2 (AT.zeroOrderCoefficient - AU.zeroOrderCoefficient) +
        covariantJetNormSq (I := I) (M := M) g 2 (AT.firstOrderCoefficient - AU.firstOrderCoefficient) ≤ (Kc * D) ^ 2 := by
    have hC1 : covariantJetNormSq (I := I) (M := M) g 2 (AT.firstOrderCoefficient - AU.firstOrderCoefficient) = 0 := by
      simp only [AT, AU, backgroundDifferenceLowerScaleActionCoefficients, sub_self]
      exact DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_zero (I := I) (M := M) g (r := 3) (s := 2) (m := 2)
    rw [hC1, add_zero, hsplit]
    refine (covariantJetNormSq_sub_le (I := I) (M := M) g 2 _ _).trans ?_
    have hsum := add_le_add hbg' hself'
    calc
      2 * (covariantJetNormSq (I := I) (M := M) g 2 _ +
          covariantJetNormSq (I := I) (M := M) g 2 _) ≤
          2 * (2 * (Pb ^ 2 + Qb ^ 2) * D ^ 2 +
            2 * (Ps ^ 2 + Qs ^ 2) * D ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = Ebg * D ^ 2 := by ring
      _ = (Kc * D) ^ 2 := by
        rw [mul_pow, hKcsq]
  have hout := hact AT AU (Kc * D) (mul_nonneg hKc hD) hcoeff
  refine ⟨?_, ?_⟩
  · calc
      ‖AT.firstOrderActionThirdToSecondOrder (I := I) (M := M) - AU.firstOrderActionThirdToSecondOrder (I := I) (M := M)‖ ≤
          Ca * (Kc * D) := hout.1
      _ = Ca * Kc * D := (mul_assoc Ca Kc D).symm
  · calc
      ‖AT.firstOrderActionSecondToFirstOrder (I := I) (M := M) - AU.firstOrderActionSecondToFirstOrder (I := I) (M := M)‖ ≤
          Ca * (Kc * D) := hout.2
      _ = Ca * Kc * D := (mul_assoc Ca Kc D).symm

theorem hasBackgroundDifferenceContinuousOperatorExtensions
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    HasBackgroundDifferenceContinuousOperatorExtensions (I := I) (M := M) g gB := by
  obtain ⟨ρp, hρp, hpair⟩ := c0bg_pair (I := I) (M := M) hDim g gB
  obtain ⟨ρa, hρa, haff⟩ := c0bg_aff (I := I) (M := M) hDim g gB
  let ρ0 : ℝ := min ρp ρa
  have hρ0 : 0 < ρ0 := lt_min hρp hρa
  refine ⟨ρ0, hρ0, ?_⟩
  intro ρ δ hρ hρρ0 hδ0 hδ_le hreal
  have hρp' : ρ ≤ ρp := hρρ0.trans (min_le_left _ _)
  have hρa' : ρ ≤ ρa := hρρ0.trans (min_le_right _ _)
  obtain ⟨Z, L, hZ, hL, hbd⟩ :=
    haff hρ hρa' hδ0 hδ_le hreal
  let fHi : SmoothCcTensor g 0 2 →
      (DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →L[ℝ]
        DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g) := fun T =>
    (backgroundDifferenceLowerScaleActionCoefficients (I := I) (M := M)
      g gB hρ.le hδ0 hδ_le hreal T).firstOrderActionThirdToSecondOrder (I := I) (M := M)
  let fLo : SmoothCcTensor g 0 2 →
      (DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g →L[ℝ]
        DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) := fun T =>
    (backgroundDifferenceLowerScaleActionCoefficients (I := I) (M := M)
      g gB hρ.le hδ0 hδ_le hreal T).firstOrderActionSecondToFirstOrder (I := I) (M := M)
  have hpairHi : ∀ r : ℝ, ∃ K : ℝ,
      ∀ T U : SmoothCcTensor g 0 2,
        ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T‖ ≤ r →
        ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U‖ ≤ r →
        ‖fHi T - fHi U‖ ≤ K *
          ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T -
            ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U‖ := by
    intro r
    obtain ⟨K, _, hK⟩ := hpair hρ hρp' hδ0 hδ_le hreal r
    refine ⟨K, ?_⟩
    intro T U hT hU
    simpa only [fHi] using (hK T U hT hU).1
  have hpairLo : ∀ r : ℝ, ∃ K : ℝ,
      ∀ T U : SmoothCcTensor g 0 2,
        ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T‖ ≤ r →
        ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U‖ ≤ r →
        ‖fLo T - fLo U‖ ≤ K *
          ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T -
            ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U‖ := by
    intro r
    obtain ⟨K, _, hK⟩ := hpair hρ hρp' hδ0 hδ_le hreal r
    refine ⟨K, ?_⟩
    intro T U hT hU
    simpa only [fLo] using (hK T U hT hU).2
  have hbdHi : ∀ T : SmoothCcTensor g 0 2,
      ‖fHi T‖ ≤ Z + L *
        ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T‖ := by
    intro T
    simpa only [fHi] using (hbd T).1
  have hbdLo : ∀ T : SmoothCcTensor g 0 2,
      ‖fLo T‖ ≤ Z + L *
        ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T‖ := by
    intro T
    simpa only [fLo] using (hbd T).2
  have hΦ : Continuous (fun x : ℝ => Z + L * x) := by
    fun_prop
  have hdense : DenseRange
      (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)
  obtain ⟨GHi, hGHi, hGHiCore, hGHiBd⟩ :=
    DifferentialGeometry.Analysis.exists_extend_le
      (j := ccToHsLin (I := I) (M := M) g 2 (3 : ℝ))
      hdense fHi hΦ hpairHi hbdHi
  obtain ⟨GLo, hGLo, hGLoCore, hGLoBd⟩ :=
    DifferentialGeometry.Analysis.exists_extend_le
      (j := ccToHsLin (I := I) (M := M) g 2 (3 : ℝ))
      hdense fLo hΦ hpairLo hbdLo
  have hleft : Continuous (fun x : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g =>
      (FirstOrder.metricH2ToMetricH1 (I := I) (M := M) g).comp (GHi x)) :=
    (ContinuousLinearMap.compL ℝ
      (DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g)
      (DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g)
      (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g)).continuous₂.comp
        (continuous_const.prodMk hGHi)
  have hright : Continuous (fun x : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g =>
      (GLo x).comp (FirstOrder.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g)) :=
    (ContinuousLinearMap.compL ℝ
      (DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g)
      (DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g)
      (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g)).continuous₂.comp
        (hGLo.prodMk continuous_const)
  have hcomm : ∀ x : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g,
      (FirstOrder.metricH2ToMetricH1 (I := I) (M := M) g).comp (GHi x) =
        (GLo x).comp (FirstOrder.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g) := by
    intro x
    refine hdense.induction_on x (isClosed_eq hleft hright) ?_
    intro T
    rw [hGHiCore T, hGLoCore T]
    simpa only [FirstOrder.metricH2ToMetricH1, FirstOrder.metricThirdOrderSobolevToMetricH2] using
      LowRegularity.Action.first_order_action_sobolev_extensions_commute (I := I) (M := M) hDim g
        (backgroundDifferenceLowerScaleActionCoefficients (I := I) (M := M)
          g gB hρ.le hδ0 hδ_le hreal T)
  exact ⟨Z, L, hZ, hL, GHi, GLo, hGHi, hGLo,
    hGHiCore, hGLoCore, hGHiBd, hGLoBd, hcomm⟩

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Background.FirstOrder

end
