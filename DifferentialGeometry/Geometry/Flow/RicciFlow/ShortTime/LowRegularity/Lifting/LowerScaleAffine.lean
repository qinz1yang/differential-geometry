module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nonautonomous.L2.Basic
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nonautonomous.L2.CrossEstimate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.Affine
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.StaticForcing
public import DifferentialGeometry.Analysis.Integration.Lp.Isometry
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.H2
import all DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Time.LowOrderOperators

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Lifting

open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Analysis.Parabolic
  (lowerState norm_maximalRegularityDuhamelSolutionField_zero_le zero_mem_lowerState)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet (ccTensorToHs)
open DifferentialGeometry.Analysis.Spectral (ccToHsLin smoothCcToTensorHs tensorResolventL2_isCompactOperator)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

noncomputable abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (g : SmoothRiemannianMetric I M) :
    DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →L[ℝ] DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g :=
  Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g)
    (r := 0) (s := 2) (by norm_num)

def affState
    (g : SmoothRiemannianMetric I M) {T : ℝ}
    (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) (t : ℝ) :
    DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g :=
  Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
    (show (1 : ℝ) + 2 = 3 by norm_num)
    (maximalRegularityDuhamelSolutionField (I := I) (M := M)
      (1 : ℝ) hT 0 f t)

def stateField
    (g : SmoothRiemannianMetric I M) {T : ℝ}
    (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) :
    timeL2
      (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (((1 : ℕ) : ℝ) + 2)) T :=
  (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
    (show (1 : ℝ) + 2 = ((1 : ℕ) : ℝ) + 2 by norm_num)).compLpL
      2 (timeMeasure T)
      (maximalRegularityDuhamelSolutionField (I := I) (M := M)
        (1 : ℝ) hT 0 f)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem stateField_ae
    (g : SmoothRiemannianMetric I M) {T : ℝ}
    (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) :
    stateField (I := I) (M := M) g hT f =ᵐ[timeMeasure T]
      fun t => Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
        (show (1 : ℝ) + 2 = ((1 : ℕ) : ℝ) + 2 by norm_num)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (1 : ℝ) hT 0 f t) := by
  exact (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
    (show (1 : ℝ) + 2 = ((1 : ℕ) : ℝ) + 2 by norm_num)).coeFn_compLpL
      (p := 2) (μ := timeMeasure T)
      (maximalRegularityDuhamelSolutionField (I := I) (M := M)
        (1 : ℝ) hT 0 f)

def duhamelH3
    (g : SmoothRiemannianMetric I M) {T : ℝ}
    (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) :
    timeL2 (DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g) T :=
  (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
    (show (1 : ℝ) + 2 = (3 : ℝ) by norm_num)).compLpL
      2 (timeMeasure T)
      (maximalRegularityDuhamelSolutionField (I := I) (M := M)
        (1 : ℝ) hT
        (0 : Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2)) f)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem duhamelH3_ae
    (g : SmoothRiemannianMetric I M) {T : ℝ}
    (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) :
    duhamelH3 (I := I) (M := M) g hT f =ᵐ[timeMeasure T]
      affState (I := I) (M := M) g hT f :=
  (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
    (show (1 : ℝ) + 2 = (3 : ℝ) by norm_num)).coeFn_compLpL
      (p := 2) (μ := timeMeasure T)
      (maximalRegularityDuhamelSolutionField (I := I) (M := M)
        (1 : ℝ) hT
        (0 : Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2)) f)

omit [BoundarylessManifold I M] in
theorem norm_duhamelH3_le
    (g : SmoothRiemannianMetric I M) {T : ℝ}
    (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) :
    ‖duhamelH3 (I := I) (M := M) g hT f‖ ≤ (1 + T) * ‖f‖ :=
  le_trans
    (le_of_eq (ContinuousLinearMap.norm_compLpL_of_norm_map
      (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2 _)
      (fun x => by rw [Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL_apply, Analysis.Spectral.Tensor.SobolevScale.Basic.norm_tensorHsCongr]) _))
    (norm_maximalRegularityDuhamelSolutionField_zero_le (I := I) (M := M) (g₀ := g) hT f)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem affState_aemeas
    (g : SmoothRiemannianMetric I M) {T : ℝ}
    (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) :
    AEStronglyMeasurable
      (affState (I := I) (M := M) g hT f) (timeMeasure T) := by
  have hfield : AEStronglyMeasurable
      (fun t => maximalRegularityDuhamelSolutionField (I := I) (M := M)
        (1 : ℝ) hT
        (0 : Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2)) f t)
      (timeMeasure T) :=
    Lp.aestronglyMeasurable _
  have hraw :=
    (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
      (show (1 : ℝ) + 2 = 3 by norm_num)).continuous
      |>.comp_aestronglyMeasurable hfield
  with_unfolding_all
    refine hraw.congr (Filter.Eventually.of_forall fun t => ?_)
    rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem hsCongr_trans
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {a b c : ℝ} (hab : a = b) (hbc : b = c) (hac : a = c)
    (u : Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) :
    Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g r s hbc
        (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g r s hab u) =
      Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g r s hac u := by
  cases hab
  cases hbc
  rfl

def lowAffineSecondOrderAction
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) :
    ℝ → Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2) →L[ℝ]
      DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g :=
  fun t =>
    (LowRegularity.Time.lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
          (affState (I := I) (M := M) g hT f t))).comp
      ((LowRegularity.Time.radialCLM (I := I) (M := M) g
          (show (0 : ℝ) ≤ 3 by norm_num) ρ
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
            (affState (I := I) (M := M) g hT f t))).comp
        (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
          (show (1 : ℝ) + 2 = 3 by norm_num)))

theorem lowAffineSecondOrderAction_norm_le
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) (t : ℝ) :
    ‖lowAffineSecondOrderAction (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f t‖ ≤
      ‖LowRegularity.Time.lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
          (affState (I := I) (M := M) g hT f t))‖ := by
  let A2 :=
    LowRegularity.Time.lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
        (affState (I := I) (M := M) g hT f t))
  let R3 :=
    LowRegularity.Time.radialCLM (I := I) (M := M) g
      (show (0 : ℝ) ≤ 3 by norm_num) ρ
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
        (affState (I := I) (M := M) g hT f t))
  let Q :=
    Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
      (show (1 : ℝ) + 2 = 3 by norm_num)
  have hR3 : ‖R3‖ ≤ 1 :=
    LowRegularity.Time.radialCLM_norm (I := I) (M := M) g (by norm_num) hρ _
  have hR3Q : ‖R3.comp Q‖ ≤ 1 := by
    exact (Analysis.Spectral.Tensor.SobolevScale.Basic.opNorm_comp_congr_le (I := I) (M := M) (g := g) (r := 0) (s := 2)
      (show (1 : ℝ) + 2 = 3 by norm_num) R3).trans hR3
  change ‖A2.comp (R3.comp Q)‖ ≤ ‖A2‖
  calc
    ‖A2.comp (R3.comp Q)‖ ≤ ‖A2‖ * ‖R3.comp Q‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖A2‖ * 1 :=
      mul_le_mul_of_nonneg_left hR3Q (norm_nonneg A2)
    _ = ‖A2‖ := mul_one _

theorem lowAffineSecondOrderAction_measurable_and_bounded
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (hcont : Continuous
      (LowRegularity.Time.lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal))
    {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ v : DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g,
      ‖LowRegularity.Time.lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal v‖ ≤ C)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) :
    ∃ C2 : NNReal, (C2 : ℝ) = C ∧
      AEStronglyMeasurable
          (lowAffineSecondOrderAction (I := I) (M := M)
            g hρ hδ0 hδ_le hreal hT f) (timeMeasure T) ∧
        (∀ᵐ t ∂timeMeasure T,
          ‖lowAffineSecondOrderAction (I := I) (M := M)
            g hρ hδ0 hδ_le hreal hT f t‖ ≤ (C2 : ℝ)) := by
  let u : ℝ → DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g :=
    affState (I := I) (M := M) g hT f
  have hfield : AEStronglyMeasurable
      (fun t => maximalRegularityDuhamelSolutionField (I := I) (M := M)
        (1 : ℝ) hT
        (0 : Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2)) f t)
      (timeMeasure T) :=
    Lp.aestronglyMeasurable _
  have hu : AEStronglyMeasurable u (timeMeasure T) := by
    have hraw :=
      (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
        (show (1 : ℝ) + 2 = 3 by norm_num)).continuous
        |>.comp_aestronglyMeasurable hfield
    with_unfolding_all
      refine hraw.congr (Filter.Eventually.of_forall fun t => ?_)
      rfl
  have hju : AEStronglyMeasurable
      (fun t => DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g (u t)) (timeMeasure T) :=
    (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g).continuous.comp_aestronglyMeasurable hu
  have hA2 : AEStronglyMeasurable
      (fun t => LowRegularity.Time.lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g (u t))) (timeMeasure T) :=
    hcont.comp_aestronglyMeasurable hju
  have hR3 : AEStronglyMeasurable
      (fun t => LowRegularity.Time.radialCLM (I := I) (M := M) g
        (show (0 : ℝ) ≤ 3 by norm_num) ρ
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g (u t))) (timeMeasure T) :=
    LowRegularity.Time.radialCLM_aemeas (I := I) (M := M) g (by norm_num) hju
  have hQ : AEStronglyMeasurable
      (fun _ : ℝ => Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
        (show (1 : ℝ) + 2 = 3 by norm_num)) (timeMeasure T) :=
    aestronglyMeasurable_const
  have hR3Q : AEStronglyMeasurable
      (fun t =>
        (LowRegularity.Time.radialCLM (I := I) (M := M) g
          (show (0 : ℝ) ≤ 3 by norm_num) ρ
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g (u t))).comp
          (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
            (show (1 : ℝ) + 2 = 3 by norm_num))) (timeMeasure T) :=
    (ContinuousLinearMap.compL ℝ
      (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2))
      (DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g)
      (DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g)).continuous₂
        |>.comp_aestronglyMeasurable₂ hR3 hQ
  have hmeas : AEStronglyMeasurable
      (lowAffineSecondOrderAction (I := I) (M := M)
        g hρ hδ0 hδ_le hreal hT f) (timeMeasure T) := by
    have hraw :=
      (ContinuousLinearMap.compL ℝ
        (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2))
        (DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g)
        (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g)).continuous₂
          |>.comp_aestronglyMeasurable₂ hA2 hR3Q
    with_unfolding_all
      change @AEStronglyMeasurable ℝ
        (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2) →L[ℝ]
          DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g)
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace
        Real.measurableSpace Real.measurableSpace
        (lowAffineSecondOrderAction (I := I) (M := M)
          g hρ hδ0 hδ_le hreal hT f) (timeMeasure T)
      refine hraw.congr (Filter.Eventually.of_forall fun t => ?_)
      rfl
  let C2 : NNReal := ⟨C, hC⟩
  have hbound : ∀ᵐ t ∂timeMeasure T,
      ‖lowAffineSecondOrderAction (I := I) (M := M)
        g hρ hδ0 hδ_le hreal hT f t‖ ≤ (C2 : ℝ) := by
    refine Filter.Eventually.of_forall fun t => ?_
    exact (lowAffineSecondOrderAction_norm_le (I := I) (M := M)
      g hρ hδ0 hδ_le hreal hT f t).trans
        (hbd (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g (u t)))
  exact ⟨C2, rfl, hmeas, hbound⟩

def lowAffineSecondOrderActionHigh
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) :
    ℝ → Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((2 : ℝ) + 2) →L[ℝ]
      DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g :=
  fun t =>
    (LowRegularity.Time.lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
          (affState (I := I) (M := M) g hT f t))).comp
      ((LowRegularity.Time.radialCLM (I := I) (M := M) g
          (show (0 : ℝ) ≤ 4 by norm_num) ρ
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
            (affState (I := I) (M := M) g hT f t))).comp
        (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
          (show (2 : ℝ) + 2 = 4 by norm_num)))

theorem lowAffineSecondOrderActionHigh_norm_le
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) (t : ℝ) :
    ‖lowAffineSecondOrderActionHigh (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f t‖ ≤
      ‖LowRegularity.Time.lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
          (affState (I := I) (M := M) g hT f t))‖ := by
  let A2 :=
    LowRegularity.Time.lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
        (affState (I := I) (M := M) g hT f t))
  let R4 :=
    LowRegularity.Time.radialCLM (I := I) (M := M) g
      (show (0 : ℝ) ≤ 4 by norm_num) ρ
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
        (affState (I := I) (M := M) g hT f t))
  let Q :=
    Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
      (show (2 : ℝ) + 2 = 4 by norm_num)
  have hR4 : ‖R4‖ ≤ 1 :=
    LowRegularity.Time.radialCLM_norm (I := I) (M := M) g (by norm_num) hρ _
  have hR4Q : ‖R4.comp Q‖ ≤ 1 := by
    exact (Analysis.Spectral.Tensor.SobolevScale.Basic.opNorm_comp_congr_le (I := I) (M := M) (g := g) (r := 0) (s := 2)
      (show (2 : ℝ) + 2 = 4 by norm_num) R4).trans hR4
  change ‖A2.comp (R4.comp Q)‖ ≤ ‖A2‖
  calc
    ‖A2.comp (R4.comp Q)‖ ≤ ‖A2‖ * ‖R4.comp Q‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖A2‖ * 1 :=
      mul_le_mul_of_nonneg_left hR4Q (norm_nonneg A2)
    _ = ‖A2‖ := mul_one _

theorem lowAffineSecondOrderActionHigh_measurable_and_bounded
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (hcont : Continuous
      (LowRegularity.Time.lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal))
    {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ v : DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g,
      ‖LowRegularity.Time.lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal v‖ ≤ C)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) :
    ∃ C2 : NNReal, (C2 : ℝ) = C ∧
      AEStronglyMeasurable
          (lowAffineSecondOrderActionHigh (I := I) (M := M)
            g hρ hδ0 hδ_le hreal hT f) (timeMeasure T) ∧
        (∀ᵐ t ∂timeMeasure T,
          ‖lowAffineSecondOrderActionHigh (I := I) (M := M)
            g hρ hδ0 hδ_le hreal hT f t‖ ≤ (C2 : ℝ)) := by
  have hu := affState_aemeas (I := I) (M := M) g hT f
  have hju : AEStronglyMeasurable
      (fun t => DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
        (affState (I := I) (M := M) g hT f t)) (timeMeasure T) :=
    (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g).continuous.comp_aestronglyMeasurable hu
  have hA2 : AEStronglyMeasurable
      (fun t => LowRegularity.Time.lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
          (affState (I := I) (M := M) g hT f t))) (timeMeasure T) :=
    hcont.comp_aestronglyMeasurable hju
  have hR4 : AEStronglyMeasurable
      (fun t => LowRegularity.Time.radialCLM (I := I) (M := M) g
        (show (0 : ℝ) ≤ 4 by norm_num) ρ
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
            (affState (I := I) (M := M) g hT f t))) (timeMeasure T) :=
    LowRegularity.Time.radialCLM_aemeas (I := I) (M := M) g (by norm_num) hju
  have hQ : AEStronglyMeasurable
      (fun _ : ℝ => Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
        (show (2 : ℝ) + 2 = 4 by norm_num)) (timeMeasure T) :=
    aestronglyMeasurable_const
  have hR4Q : AEStronglyMeasurable
      (fun t =>
        (LowRegularity.Time.radialCLM (I := I) (M := M) g
          (show (0 : ℝ) ≤ 4 by norm_num) ρ
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
              (affState (I := I) (M := M) g hT f t))).comp
          (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
            (show (2 : ℝ) + 2 = 4 by norm_num))) (timeMeasure T) :=
    (ContinuousLinearMap.compL ℝ
      (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((2 : ℝ) + 2))
      (Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.rank2H4 (I := I) (M := M) g)
      (Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.rank2H4 (I := I) (M := M) g)).continuous₂
        |>.comp_aestronglyMeasurable₂ hR4 hQ
  have hmeas : AEStronglyMeasurable
      (lowAffineSecondOrderActionHigh (I := I) (M := M)
        g hρ hδ0 hδ_le hreal hT f) (timeMeasure T) := by
    have hraw :=
      (ContinuousLinearMap.compL ℝ
        (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((2 : ℝ) + 2))
        (Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.rank2H4 (I := I) (M := M) g)
        (DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g)).continuous₂
          |>.comp_aestronglyMeasurable₂ hA2 hR4Q
    with_unfolding_all
      change @AEStronglyMeasurable ℝ
        (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((2 : ℝ) + 2) →L[ℝ]
          DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g)
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace
        Real.measurableSpace Real.measurableSpace
        (lowAffineSecondOrderActionHigh (I := I) (M := M)
          g hρ hδ0 hδ_le hreal hT f) (timeMeasure T)
      refine hraw.congr (Filter.Eventually.of_forall fun t => ?_)
      rfl
  refine ⟨⟨C, hC⟩, rfl, hmeas, Filter.Eventually.of_forall fun t => ?_⟩
  exact (lowAffineSecondOrderActionHigh_norm_le (I := I) (M := M)
    g hρ hδ0 hδ_le hreal hT f t).trans (hbd _)

theorem lowAffineSecondOrderAction_compatible
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (hsq : ∀ v : DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g,
      (Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)).comp
          (LowRegularity.Time.lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal v) =
        (LowRegularity.Time.lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal v).comp
          (Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (3 : ℝ) ≤ 4 by norm_num)))
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) (t : ℝ) :
    (Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)).comp
        (lowAffineSecondOrderActionHigh (I := I) (M := M)
          g hρ hδ0 hδ_le hreal hT f t) =
      (lowAffineSecondOrderAction (I := I) (M := M)
          g hρ hδ0 hδ_le hreal hT f t).comp
        (Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) + 2 ≤ (2 : ℝ) + 2 by norm_num)) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have hpt := DFunLike.congr_fun
    (hsq (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
      (affState (I := I) (M := M) g hT f t)))
    ((LowRegularity.Time.radialCLM (I := I) (M := M) g
        (show (0 : ℝ) ≤ 4 by norm_num) ρ
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
          (affState (I := I) (M := M) g hT f t)))
      (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
        (show (2 : ℝ) + 2 = 4 by norm_num) x))
  have hrad := DFunLike.congr_fun
    (LowRegularity.Time.radialCLM_incl (I := I) (M := M) g
      (show (0 : ℝ) ≤ 3 by norm_num) (show (0 : ℝ) ≤ 4 by norm_num)
      (show (3 : ℝ) ≤ 4 by norm_num) ρ
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
        (affState (I := I) (M := M) g hT f t)))
    (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
      (show (2 : ℝ) + 2 = 4 by norm_num) x)
  have hincl := Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr_incl (I := I) (M := M) (g := g) (r := 0) (s := 2)
    (show (1 : ℝ) + 2 = 3 by norm_num)
    (show (2 : ℝ) + 2 = 4 by norm_num)
    (show (1 : ℝ) + 2 ≤ (2 : ℝ) + 2 by norm_num)
    (show (3 : ℝ) ≤ 4 by norm_num) x
  simp only [ContinuousLinearMap.comp_apply] at hpt hrad
  rw [hrad] at hpt
  simp only [lowAffineSecondOrderActionHigh, lowAffineSecondOrderAction, ContinuousLinearMap.comp_apply,
    Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL_apply, hincl]
  exact hpt

def lowFirstOrderAffineOperator
    (g : SmoothRiemannianMetric I M) (ρ : ℝ)
    (FLo : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →
      (DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g →L[ℝ] DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g))
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) :
    ℝ → Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 1) →L[ℝ]
      DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g :=
  fun t =>
    (FLo (affState (I := I) (M := M) g hT f t)).comp
      ((LowRegularity.Time.radialCLM (I := I) (M := M) g
          (show (0 : ℝ) ≤ 2 by norm_num) ρ
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
            (affState (I := I) (M := M) g hT f t))).comp
        (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
          (show (1 : ℝ) + 1 = 2 by norm_num)))

theorem lowFirstOrderAffineOperator_norm_le
    (g : SmoothRiemannianMetric I M) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (FLo : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →
      (DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g →L[ℝ] DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g))
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) (t : ℝ) :
    ‖lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f t‖ ≤
      ‖FLo (affState (I := I) (M := M) g hT f t)‖ := by
  let A1 := FLo (affState (I := I) (M := M) g hT f t)
  let R2 :=
    LowRegularity.Time.radialCLM (I := I) (M := M) g
      (show (0 : ℝ) ≤ 2 by norm_num) ρ
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
        (affState (I := I) (M := M) g hT f t))
  let Q :=
    Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
      (show (1 : ℝ) + 1 = 2 by norm_num)
  have hR2 : ‖R2‖ ≤ 1 :=
    LowRegularity.Time.radialCLM_norm (I := I) (M := M) g (by norm_num) hρ _
  have hR2Q : ‖R2.comp Q‖ ≤ 1 := by
    exact (Analysis.Spectral.Tensor.SobolevScale.Basic.opNorm_comp_congr_le (I := I) (M := M) (g := g) (r := 0) (s := 2)
      (show (1 : ℝ) + 1 = 2 by norm_num) R2).trans hR2
  change ‖A1.comp (R2.comp Q)‖ ≤ ‖A1‖
  calc
    ‖A1.comp (R2.comp Q)‖ ≤ ‖A1‖ * ‖R2.comp Q‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖A1‖ * 1 :=
      mul_le_mul_of_nonneg_left hR2Q (norm_nonneg A1)
    _ = ‖A1‖ := mul_one _

theorem lowFirstOrderAffineOperator_aestronglyMeasurable
    (g : SmoothRiemannianMetric I M) (ρ : ℝ)
    (FLo : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →
      (DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g →L[ℝ] DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g))
    (hFLo : Continuous FLo)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) :
    AEStronglyMeasurable
      (lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f) (timeMeasure T) := by
  have hu := affState_aemeas (I := I) (M := M) g hT f
  have hju : AEStronglyMeasurable
      (fun t => DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
        (affState (I := I) (M := M) g hT f t)) (timeMeasure T) :=
    (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g).continuous.comp_aestronglyMeasurable hu
  have hA1 : AEStronglyMeasurable
      (fun t => FLo (affState (I := I) (M := M) g hT f t))
      (timeMeasure T) :=
    hFLo.comp_aestronglyMeasurable hu
  have hR2 : AEStronglyMeasurable
      (fun t => LowRegularity.Time.radialCLM (I := I) (M := M) g
        (show (0 : ℝ) ≤ 2 by norm_num) ρ
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
            (affState (I := I) (M := M) g hT f t))) (timeMeasure T) :=
    LowRegularity.Time.radialCLM_aemeas (I := I) (M := M) g (by norm_num) hju
  have hQ : AEStronglyMeasurable
      (fun _ : ℝ => Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
        (show (1 : ℝ) + 1 = 2 by norm_num)) (timeMeasure T) :=
    aestronglyMeasurable_const
  have hR2Q : AEStronglyMeasurable
      (fun t =>
        (LowRegularity.Time.radialCLM (I := I) (M := M) g
          (show (0 : ℝ) ≤ 2 by norm_num) ρ
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
              (affState (I := I) (M := M) g hT f t))).comp
          (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
            (show (1 : ℝ) + 1 = 2 by norm_num))) (timeMeasure T) :=
    (ContinuousLinearMap.compL ℝ
      (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 1))
      (DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g)
      (DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g)).continuous₂
        |>.comp_aestronglyMeasurable₂ hR2 hQ
  have hraw :=
    (ContinuousLinearMap.compL ℝ
      (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 1))
      (DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g)
      (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g)).continuous₂
        |>.comp_aestronglyMeasurable₂ hA1 hR2Q
  with_unfolding_all
    change @AEStronglyMeasurable ℝ
      (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 1) →L[ℝ]
        DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      Real.measurableSpace Real.measurableSpace
      (lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f)
      (timeMeasure T)
    refine hraw.congr (Filter.Eventually.of_forall fun t => ?_)
    rfl

theorem lowFirstOrderAffineOperator_memLp
    (g : SmoothRiemannianMetric I M) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (FLo : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →
      (DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g →L[ℝ] DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g))
    (hFLo : Continuous FLo)
    {Z L : ℝ} (hZ : 0 ≤ Z) (hL : 0 ≤ L)
    (hFbd : ∀ x : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g, ‖FLo x‖ ≤ Z + L * ‖x‖)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) :
    ∃ hmem : MemLp
        (lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f) 2 (timeMeasure T),
      ‖hmem.toLp (lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f)‖ ≤
        L * ‖duhamelH3 (I := I) (M := M) g hT f‖ + Real.sqrt T * Z := by
  refine memLp_clm_affine (duhamelH3 (I := I) (M := M) g hT f) _
    (lowFirstOrderAffineOperator_aestronglyMeasurable (I := I) (M := M) g ρ FLo hFLo hT f) hL hZ ?_
  filter_upwards [duhamelH3_ae (I := I) (M := M) g hT f] with t hd
  rw [hd]
  exact (lowFirstOrderAffineOperator_norm_le (I := I) (M := M) g hρ FLo hT f t).trans (hFbd _)

def highFirstOrderAffineOperator
    (g : SmoothRiemannianMetric I M) (ρ : ℝ)
    (FHi : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →
      (DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →L[ℝ] DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g))
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) :
    ℝ → Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((2 : ℝ) + 1) →L[ℝ]
      DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g :=
  fun t =>
    (FHi (affState (I := I) (M := M) g hT f t)).comp
      ((LowRegularity.Time.radialCLM (I := I) (M := M) g
          (show (0 : ℝ) ≤ 3 by norm_num) ρ
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
            (affState (I := I) (M := M) g hT f t))).comp
        (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
          (show (2 : ℝ) + 1 = 3 by norm_num)))

theorem highFirstOrderAffineOperator_norm_le
    (g : SmoothRiemannianMetric I M) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (FHi : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →
      (DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →L[ℝ] DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g))
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) (t : ℝ) :
    ‖highFirstOrderAffineOperator (I := I) (M := M) g ρ FHi hT f t‖ ≤
      ‖FHi (affState (I := I) (M := M) g hT f t)‖ := by
  let A1 := FHi (affState (I := I) (M := M) g hT f t)
  let R3 :=
    LowRegularity.Time.radialCLM (I := I) (M := M) g
      (show (0 : ℝ) ≤ 3 by norm_num) ρ
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
        (affState (I := I) (M := M) g hT f t))
  let Q :=
    Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
      (show (2 : ℝ) + 1 = 3 by norm_num)
  have hR3 : ‖R3‖ ≤ 1 :=
    LowRegularity.Time.radialCLM_norm (I := I) (M := M) g (by norm_num) hρ _
  have hR3Q : ‖R3.comp Q‖ ≤ 1 := by
    exact (Analysis.Spectral.Tensor.SobolevScale.Basic.opNorm_comp_congr_le (I := I) (M := M) (g := g) (r := 0) (s := 2)
      (show (2 : ℝ) + 1 = 3 by norm_num) R3).trans hR3
  change ‖A1.comp (R3.comp Q)‖ ≤ ‖A1‖
  calc
    ‖A1.comp (R3.comp Q)‖ ≤ ‖A1‖ * ‖R3.comp Q‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖A1‖ * 1 :=
      mul_le_mul_of_nonneg_left hR3Q (norm_nonneg A1)
    _ = ‖A1‖ := mul_one _

theorem highFirstOrderAffineOperator_aestronglyMeasurable
    (g : SmoothRiemannianMetric I M) (ρ : ℝ)
    (FHi : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →
      (DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →L[ℝ] DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g))
    (hFHi : Continuous FHi)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) :
    AEStronglyMeasurable
      (highFirstOrderAffineOperator (I := I) (M := M) g ρ FHi hT f) (timeMeasure T) := by
  have hu := affState_aemeas (I := I) (M := M) g hT f
  have hju : AEStronglyMeasurable
      (fun t => DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
        (affState (I := I) (M := M) g hT f t)) (timeMeasure T) :=
    (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g).continuous.comp_aestronglyMeasurable hu
  have hA1 : AEStronglyMeasurable
      (fun t => FHi (affState (I := I) (M := M) g hT f t))
      (timeMeasure T) :=
    hFHi.comp_aestronglyMeasurable hu
  have hR3 : AEStronglyMeasurable
      (fun t => LowRegularity.Time.radialCLM (I := I) (M := M) g
        (show (0 : ℝ) ≤ 3 by norm_num) ρ
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
            (affState (I := I) (M := M) g hT f t))) (timeMeasure T) :=
    LowRegularity.Time.radialCLM_aemeas (I := I) (M := M) g (by norm_num) hju
  have hQ : AEStronglyMeasurable
      (fun _ : ℝ => Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
        (show (2 : ℝ) + 1 = 3 by norm_num)) (timeMeasure T) :=
    aestronglyMeasurable_const
  have hR3Q : AEStronglyMeasurable
      (fun t =>
        (LowRegularity.Time.radialCLM (I := I) (M := M) g
          (show (0 : ℝ) ≤ 3 by norm_num) ρ
            (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
              (affState (I := I) (M := M) g hT f t))).comp
          (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
            (show (2 : ℝ) + 1 = 3 by norm_num))) (timeMeasure T) :=
    (ContinuousLinearMap.compL ℝ
      (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((2 : ℝ) + 1))
      (DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g)
      (DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g)).continuous₂
        |>.comp_aestronglyMeasurable₂ hR3 hQ
  have hraw :=
    (ContinuousLinearMap.compL ℝ
      (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((2 : ℝ) + 1))
      (DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g)
      (DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g)).continuous₂
        |>.comp_aestronglyMeasurable₂ hA1 hR3Q
  with_unfolding_all
    change @AEStronglyMeasurable ℝ
      (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((2 : ℝ) + 1) →L[ℝ]
        DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      Real.measurableSpace Real.measurableSpace
      (highFirstOrderAffineOperator (I := I) (M := M) g ρ FHi hT f)
      (timeMeasure T)
    refine hraw.congr (Filter.Eventually.of_forall fun t => ?_)
    rfl

theorem highFirstOrderAffineOperator_memLp
    (g : SmoothRiemannianMetric I M) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (FHi : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →
      (DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →L[ℝ] DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g))
    (hFHi : Continuous FHi)
    {Z L : ℝ} (hZ : 0 ≤ Z) (hL : 0 ≤ L)
    (hFbd : ∀ x : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g, ‖FHi x‖ ≤ Z + L * ‖x‖)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) :
    ∃ hmem : MemLp
        (highFirstOrderAffineOperator (I := I) (M := M) g ρ FHi hT f) 2 (timeMeasure T),
      ‖hmem.toLp (highFirstOrderAffineOperator (I := I) (M := M) g ρ FHi hT f)‖ ≤
        L * ‖duhamelH3 (I := I) (M := M) g hT f‖ + Real.sqrt T * Z := by
  refine memLp_clm_affine (duhamelH3 (I := I) (M := M) g hT f) _
    (highFirstOrderAffineOperator_aestronglyMeasurable (I := I) (M := M) g ρ FHi hFHi hT f) hL hZ ?_
  filter_upwards [duhamelH3_ae (I := I) (M := M) g hT f] with t hd
  rw [hd]
  exact (highFirstOrderAffineOperator_norm_le (I := I) (M := M) g hρ FHi hT f t).trans (hFbd _)

theorem firstOrderAffineOperators_compatible
    (g : SmoothRiemannianMetric I M) (ρ : ℝ)
    (FHi : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →
      (DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →L[ℝ] DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g))
    (FLo : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →
      (DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g →L[ℝ] DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g))
    (hFComm : ∀ x : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g,
      (Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)).comp (FHi x) =
        (FLo x).comp (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g))
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) :
    ∀ᵐ t ∂timeMeasure T,
      (Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)).comp
          (highFirstOrderAffineOperator (I := I) (M := M) g ρ FHi hT f t) =
        (lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f t).comp
          (Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (1 : ℝ) + 1 ≤ (2 : ℝ) + 1 by norm_num)) := by
  have hsq : ∀ t : ℝ,
      (Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)).comp
          ((FHi (duhamelH3 (I := I) (M := M) g hT f t)).comp
            (LowRegularity.Time.radialCLM (I := I) (M := M) g
              (show (0 : ℝ) ≤ 3 by norm_num) ρ
              (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
                (duhamelH3 (I := I) (M := M) g hT f t)))) =
        ((FLo (duhamelH3 (I := I) (M := M) g hT f t)).comp
            (LowRegularity.Time.radialCLM (I := I) (M := M) g
              (show (0 : ℝ) ≤ 2 by norm_num) ρ
              (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
                (duhamelH3 (I := I) (M := M) g hT f t)))).comp
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g) := by
    intro t
    refine ContinuousLinearMap.ext fun x => ?_
    have hcoef := DFunLike.congr_fun
      (hFComm (duhamelH3 (I := I) (M := M) g hT f t))
      (LowRegularity.Time.radialCLM (I := I) (M := M) g
        (show (0 : ℝ) ≤ 3 by norm_num) ρ
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
          (duhamelH3 (I := I) (M := M) g hT f t)) x)
    have hrad := DFunLike.congr_fun
      (LowRegularity.Time.radialCLM_incl (I := I) (M := M) g
        (show (0 : ℝ) ≤ 2 by norm_num) (show (0 : ℝ) ≤ 3 by norm_num)
        (show (2 : ℝ) ≤ 3 by norm_num) ρ
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
          (duhamelH3 (I := I) (M := M) g hT f t))) x
    simp only [ContinuousLinearMap.comp_apply] at hcoef hrad ⊢
    rw [hcoef, hrad]
  filter_upwards [duhamelH3_ae (I := I) (M := M) g hT f] with t hd
  refine ContinuousLinearMap.ext fun x => ?_
  have hpt := DFunLike.congr_fun (hsq t)
    (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
      (show (2 : ℝ) + 1 = 3 by norm_num) x)
  rw [hd] at hpt
  simp only [ContinuousLinearMap.comp_apply] at hpt
  have hincl := Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr_incl (I := I) (M := M) (g := g) (r := 0) (s := 2)
    (show (1 : ℝ) + 1 = 2 by norm_num)
    (show (2 : ℝ) + 1 = 3 by norm_num)
    (show (1 : ℝ) + 1 ≤ (2 : ℝ) + 1 by norm_num)
    (show (2 : ℝ) ≤ 3 by norm_num) x
  simp only [highFirstOrderAffineOperator, lowFirstOrderAffineOperator, ContinuousLinearMap.comp_apply,
    Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL_apply, hincl]
  exact hpt

private theorem firstOrderAffineOperator_self
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (FLo : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →
      (DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g →L[ℝ] DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g))
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) (t : ℝ)
    (v : Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 1))
    (hv : Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
        (show (1 : ℝ) + 1 = 2 by norm_num) v =
      DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
        (affState (I := I) (M := M) g hT f t)) :
    LowRegularity.Solution.lowerScaleForce (I := I) (M := M) g +
        (lowAffineSecondOrderAction (I := I) (M := M) g hρ.le hδ0 hδ_le hreal hT f t
            (maximalRegularityDuhamelSolutionField (I := I) (M := M)
              (1 : ℝ) hT 0 f t) +
          lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f t v) =
      lowerScaleNonlinearityWithFirstOrderOperator (I := I) (M := M) g hρ.le hδ0 hδ_le hreal FLo
        (affState (I := I) (M := M) g hT f t) := by
  have h3 : LowRegularity.Time.radialCLM (I := I) (M := M) g
        (show (0 : ℝ) ≤ 3 by norm_num) ρ
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
          (affState (I := I) (M := M) g hT f t))
        (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
          (show (1 : ℝ) + 2 = 3 by norm_num)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M)
            (1 : ℝ) hT 0 f t)) =
      LowRegularity.Time.lowRadialH3 (I := I) (M := M) g ρ
        (affState (I := I) (M := M) g hT f t) :=
    LowRegularity.Time.radialCLM_h3 (I := I) (M := M) g hρ
      (affState (I := I) (M := M) g hT f t)
  have h2 : LowRegularity.Time.radialCLM (I := I) (M := M) g
        (show (0 : ℝ) ≤ 2 by norm_num) ρ
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
          (affState (I := I) (M := M) g hT f t))
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
          (affState (I := I) (M := M) g hT f t)) =
      LowRegularity.Time.lowRadialHs (I := I) (M := M) g ρ
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
          (affState (I := I) (M := M) g hT f t)) :=
    LowRegularity.Time.radialCLM_h2 (I := I) (M := M) g hρ.le
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
        (affState (I := I) (M := M) g hT f t))
  simp only [lowAffineSecondOrderAction, lowFirstOrderAffineOperator, lowerScaleNonlinearityWithFirstOrderOperator,
    ContinuousLinearMap.comp_apply, Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongrL_apply]
  rw [hv, h3, h2]
  abel

theorem low_order_forcing_eq_affine_fixed_point
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {R ρ δ T : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (hRρ : R ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3) (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g
          (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (hreal' : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (hNcont : Continuous (deTurckRemainderOnLowerState (I := I) (M := M) g g hR hδ hreal))
    (hcore : Continuous (Analysis.Spectral.deTurckRemainderOnSmoothCore (I := I) (M := M) g g hδ hreal))
    (hA2cont : Continuous
      (LowRegularity.Time.lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal'))
    (hA2core : ∀ S : SmoothCcTensor g 0 2,
      LowRegularity.Time.lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal'
          (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) S) =
        (Background.FirstOrder.combinedLowerScaleActionCoefficients (I := I) (M := M) g
          hρ.le hδ0 hδ_le hreal' S).secondOrderActionThirdToFirstOrder (I := I) (M := M))
    (FLo : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →
      (DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g →L[ℝ] DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g))
    (hFLo : Continuous FLo)
    (hFcore : ∀ S : SmoothCcTensor g 0 2,
      FLo (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S) =
        (radialLowerScaleActionCoefficients (I := I) (M := M)
            g hρ.le hδ0 hδ_le hreal' S).firstOrderActionSecondToFirstOrder (I := I) (M := M) +
          (Background.FirstOrder.firstOrderCoreActionCoefficients (I := I) (M := M)
            g hρ.le hδ0 hδ_le hreal' S).firstOrderActionSecondToFirstOrder (I := I) (M := M))
    (hT : 0 < T) (hT1 : T ≤ 1)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T)
    (hball : ∀ᵐ t ∂timeMeasure T,
      stateField (I := I) (M := M) g hT f t ∈
        lowerState (I := I) (M := M) g 1 R)
    (hforce : f =ᵐ[timeMeasure T] fun t =>
      Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
        (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)
        (deTurckRemainderOnLowerState (I := I) (M := M) g g hR hδ hreal
          (aeSetLift
            (zero_mem_lowerState (I := I) (M := M) g 1 hR.le)
            (stateField (I := I) (M := M) g hT f) t)))
    (hA2 : AEStronglyMeasurable
      (lowAffineSecondOrderAction (I := I) (M := M) g hρ.le hδ0 hδ_le hreal'
        hT f) (timeMeasure T))
    (C2 : NNReal)
    (hC2 : ∀ᵐ t ∂timeMeasure T,
      ‖lowAffineSecondOrderAction (I := I) (M := M) g hρ.le hδ0 hδ_le hreal'
        hT f t‖ ≤ (C2 : ℝ))
    (hA1 : MemLp
      (lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f) 2 (timeMeasure T)) :
    f =
      nonautL2Map (I := I) (M := M) hT hT1
          (tensorResolventL2_isCompactOperator
            (I := I) (M := M) g 0 2)
          (lowAffineSecondOrderAction (I := I) (M := M) g hρ.le hδ0 hδ_le hreal'
            hT f) hA2 C2 hC2
          (lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f) hA1 f +
        liftForceLo (I := I) (M := M) g g T := by
  let field :=
    maximalRegularityDuhamelSolutionField (I := I) (M := M)
      (1 : ℝ) hT
      (0 : Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2)) f
  let state := stateField (I := I) (M := M) g hT f
  let A2 :=
    lowAffineSecondOrderAction (I := I) (M := M) g hρ.le hδ0 hδ_le hreal' hT f
  let A1 := lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f
  have hlift := aeSetLift_coe_ae
    (zero_mem_lowerState (I := I) (M := M) g 1 hR.le) state hball
  have hstateCoe := stateField_ae (I := I) (M := M) g hT f
  have htop := timeOp_apply_ae A2 hA2 C2 hC2 field
  have hfirst := timeOpL2_apply_ae A1 hA1
    (fun t => (zeroDuhamelCross (I := I) (M := M)
      hT
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
      f).repr t)
    (zeroRepr_meas (I := I) (M := M) hT hT1
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) f)
    (zeroReprNN (I := I) (M := M) hT f)
    (zeroRepr_ae_le (I := I) (M := M) hT
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) f)
  have hduh := duhamel_incl (I := I) (M := M) hT hT1
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
    (0 : Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2)) f
  have hzero := zeroRepr_ae (I := I) (M := M) hT hT1
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2) f
  rw [← hduh] at hzero
  have hincl :=
    (Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
      (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)).coeFn_compLpL
        (p := 2) (μ := timeMeasure T) field
  have hrepr :
      (fun t => (zeroDuhamelCross (I := I) (M := M)
          hT
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
          f).repr t) =ᵐ[timeMeasure T]
        fun t => Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
          (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith) (field t) := by
    filter_upwards [hzero, hincl] with t hz hi
    exact hz.trans hi
  have hconst :
      liftForceLo (I := I) (M := M) g g T =ᵐ[timeMeasure T]
        fun _ => LowRegularity.Solution.lowerScaleForce (I := I) (M := M) g := by
    rw [liftForceLo_lowerScale (I := I) (M := M)]
    exact MemLp.coeFn_toLp _
  refine Lp.ext ?_
  filter_upwards [hforce, hlift, hstateCoe, htop, hfirst, hrepr, hconst,
    Lp.coeFn_add
      (nonautL2Map (I := I) (M := M) hT hT1
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
        A2 hA2 C2 hC2 A1 hA1 f)
      (liftForceLo (I := I) (M := M) g g T),
    Lp.coeFn_add
      (timeOp A2 hA2 C2 hC2 field)
      (a1L2Term (I := I) (M := M) hT hT1
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
        A1 hA1 f)] with t hft hlt hst h2 h1 hr hc houter hinner
  have hstate := deTurckRemainderOnLowerState_affine (I := I) (M := M) hDim g
    hR hρ hRρ hδ0 hδ_le hδ hreal hreal' hNcont hcore hA2cont
    hA2core FLo hFLo hFcore
    (aeSetLift
      (zero_mem_lowerState (I := I) (M := M) g 1 hR.le) state t)
  have hstate' :
      Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
          (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)
          (deTurckRemainderOnLowerState (I := I) (M := M) g g hR hδ hreal
            (aeSetLift
              (zero_mem_lowerState (I := I) (M := M) g 1 hR.le) state t)) =
        lowerScaleNonlinearityWithFirstOrderOperator (I := I) (M := M) g hρ.le hδ0 hδ_le hreal' FLo
          (affState (I := I) (M := M) g hT f t) := by
    rw [hstate]
    congr 1
    rw [hlt, hst]
    simpa only [affState, field] using
      hsCongr_trans (I := I) (M := M) g 0 2
        (show (1 : ℝ) + 2 = ((1 : ℕ) : ℝ) + 2 by norm_num)
        (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num)
        (show (1 : ℝ) + 2 = (3 : ℝ) by norm_num) (field t)
  have hv :
      Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
          (show (1 : ℝ) + 1 = 2 by norm_num)
          ((zeroDuhamelCross (I := I) (M := M)
            hT
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
            f).repr t) =
        DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
          (affState (I := I) (M := M) g hT f t) := by
    rw [hr]
    simpa only [affState, field] using
      Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr_incl (I := I) (M := M) (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) + 1 = 2 by norm_num)
        (show (1 : ℝ) + 2 = 3 by norm_num)
        (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
        (show (2 : ℝ) ≤ 3 by norm_num) (field t)
  have hself := firstOrderAffineOperator_self (I := I) (M := M) g
    hρ hδ0 hδ_le hreal' FLo hT f t
    ((zeroDuhamelCross (I := I) (M := M)
      hT
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
      f).repr t) hv
  change (timeOp A2 hA2 C2 hC2 field) t = A2 t (field t) at h2
  change
    (a1L2Term (I := I) (M := M) hT hT1
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
      A1 hA1 f) t =
        A1 t ((zeroDuhamelCross (I := I) (M := M)
          hT
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
          f).repr t) at h1
  change (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) t =
    (nonautL2Map (I := I) (M := M) hT hT1
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
      A2 hA2 C2 hC2 A1 hA1 f +
        liftForceLo (I := I) (M := M) g g T) t
  rw [houter, Pi.add_apply]
  change (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) t =
    (timeOp A2 hA2 C2 hC2 field +
      a1L2Term (I := I) (M := M) hT hT1
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
        A1 hA1 f) t +
      (liftForceLo (I := I) (M := M) g g T) t
  rw [hinner, Pi.add_apply, h2, h1, hc]
  rw [hft, hstate', ← hself]
  abel

theorem exists_affine_forcing_operator_with_bounds
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    {R ρ δ T B2 Z L : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hRρ : R ≤ ρ)
    (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3) (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g
          (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (hreal' : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (hNcont : Continuous (deTurckRemainderOnLowerState (I := I) (M := M) g g hR hδ hreal))
    (hcore : Continuous (Analysis.Spectral.deTurckRemainderOnSmoothCore (I := I) (M := M) g g hδ hreal))
    (hA2cont : Continuous
      (LowRegularity.Time.lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal'))
    (hA2core : ∀ S : SmoothCcTensor g 0 2,
      LowRegularity.Time.lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal'
          (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) S) =
        (Background.FirstOrder.combinedLowerScaleActionCoefficients (I := I) (M := M) g
          hρ.le hδ0 hδ_le hreal' S).secondOrderActionThirdToFirstOrder (I := I) (M := M))
    (hB2 : 0 ≤ B2)
    (hA2bd : ∀ v : DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g,
      ‖LowRegularity.Time.lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal' v‖ ≤ B2)
    (hZ : 0 ≤ Z) (hL : 0 ≤ L)
    (FHi : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →
      (DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →L[ℝ] DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g))
    (FLo : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →
      (DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g →L[ℝ] DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g))
    (hFHi : Continuous FHi) (hFLo : Continuous FLo)
    (hFLoCore : ∀ S : SmoothCcTensor g 0 2,
      FLo (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S) =
        (radialLowerScaleActionCoefficients (I := I) (M := M)
            g hρ.le hδ0 hδ_le hreal' S).firstOrderActionSecondToFirstOrder (I := I) (M := M) +
          (Background.FirstOrder.firstOrderCoreActionCoefficients (I := I) (M := M)
            g hρ.le hδ0 hδ_le hreal' S).firstOrderActionSecondToFirstOrder (I := I) (M := M))
    (hFHiBd : ∀ x : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g, ‖FHi x‖ ≤ Z + L * ‖x‖)
    (hFLoBd : ∀ x : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g, ‖FLo x‖ ≤ Z + L * ‖x‖)
    (hFComm : ∀ x : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g,
      (Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)).comp (FHi x) =
        (FLo x).comp (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.LowerScaleAffine.metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g))
    (hT : 0 < T) (hT1 : T ≤ 1)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T)
    (hball : ∀ᵐ t ∂timeMeasure T,
      stateField (I := I) (M := M) g hT f t ∈
        lowerState (I := I) (M := M) g 1 R)
    (hforce : f =ᵐ[timeMeasure T] fun t =>
      Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
        (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)
        (deTurckRemainderOnLowerState (I := I) (M := M) g g hR hδ hreal
          (aeSetLift
            (zero_mem_lowerState (I := I) (M := M) g 1 hR.le)
            (stateField (I := I) (M := M) g hT f) t))) :
    ∃ (C2 : NNReal)
      (hA2 : AEStronglyMeasurable
        (lowAffineSecondOrderAction (I := I) (M := M) g
          hρ.le hδ0 hδ_le hreal' hT f) (timeMeasure T))
      (hC2 : ∀ᵐ t ∂timeMeasure T,
        ‖lowAffineSecondOrderAction (I := I) (M := M) g
          hρ.le hδ0 hδ_le hreal' hT f t‖ ≤ (C2 : ℝ))
      (hA1 : MemLp
        (lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f) 2
          (timeMeasure T))
      (hA1Hi : MemLp
        (highFirstOrderAffineOperator (I := I) (M := M) g ρ FHi hT f) 2
          (timeMeasure T)),
      (C2 : ℝ) = B2 ∧
      ‖hA1.toLp (lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f)‖ ≤
          L * ‖duhamelH3 (I := I) (M := M) g hT f‖ + Real.sqrt T * Z ∧
        ‖hA1Hi.toLp
            (highFirstOrderAffineOperator (I := I) (M := M) g ρ FHi hT f)‖ ≤
          L * ‖duhamelH3 (I := I) (M := M) g hT f‖ + Real.sqrt T * Z ∧
        (∀ᵐ t ∂timeMeasure T,
          (Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
              (g := g) (r := 0) (s := 2)
              (show (1 : ℝ) ≤ (2 : ℝ) by norm_num)).comp
              (highFirstOrderAffineOperator (I := I) (M := M) g ρ FHi hT f t) =
            (lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f t).comp
              (Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
                (g := g) (r := 0) (s := 2)
                (show (1 : ℝ) + 1 ≤ (2 : ℝ) + 1 by norm_num))) ∧
        f =
          nonautL2Map (I := I) (M := M) hT hT1
              (tensorResolventL2_isCompactOperator
                (I := I) (M := M) g 0 2)
              (lowAffineSecondOrderAction (I := I) (M := M) g
                hρ.le hδ0 hδ_le hreal' hT f) hA2 C2 hC2
              (lowFirstOrderAffineOperator (I := I) (M := M) g ρ FLo hT f) hA1 f +
            liftForceLo (I := I) (M := M) g g T := by
  obtain ⟨C2, hC2eq, hA2, hC2⟩ :=
    lowAffineSecondOrderAction_measurable_and_bounded (I := I) (M := M) g
      hρ.le hδ0 hδ_le hreal' hA2cont hB2 hA2bd hT f
  obtain ⟨hA1, hA1norm⟩ :=
    lowFirstOrderAffineOperator_memLp (I := I) (M := M) g hρ.le FLo hFLo hZ hL hFLoBd hT f
  obtain ⟨hA1Hi, hA1HiNorm⟩ :=
    highFirstOrderAffineOperator_memLp (I := I) (M := M) g hρ.le FHi hFHi hZ hL hFHiBd
      hT f
  have hsq :=
    firstOrderAffineOperators_compatible (I := I) (M := M) g ρ FHi FLo hFComm hT f
  have heq := low_order_forcing_eq_affine_fixed_point (I := I) (M := M) hDim g
    hR hρ hRρ hδ0 hδ_le hδ hreal hreal'
    hNcont hcore hA2cont hA2core FLo hFLo hFLoCore
    hT hT1 f hball hforce hA2 C2 hC2 hA1
  exact ⟨C2, hA2, hC2, hA1, hA1Hi, hC2eq, hA1norm, hA1HiNorm, hsq, heq⟩

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Lifting

end
