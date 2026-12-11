module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nonautonomous.L2.CrossEstimate
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.Pairing
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Basic.ExponentCongruence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Time.FirstOrder
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.PrincipalAction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Time.SecondOrder
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.H2
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.Pairing
import all DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Time.LowOrderOperators
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.PrincipalAction

open DifferentialGeometry.Analysis.FunctionalAnalysis

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Time

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Metric.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev pLoOp (g : SmoothRiemannianMetric I M) :=
  Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →L[ℝ]
    Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ)

abbrev solutionToOpH3 (g : SmoothRiemannianMetric I M) :
    Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g ≃ₗᵢ[ℝ] DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g :=
  Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
    (show (1 : ℝ) + 2 = (3 : ℝ) by norm_num)

def lowRegularityFirstOrderActionTime
    (g : SmoothRiemannianMetric I M) {ρ δ : ℝ}
    (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) :
    ℝ → (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (2 : ℝ)) :=
  fun t => lowerScaleFirstOrderActionThirdToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
    (solutionToOpH3 (I := I) (M := M) g
      (maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
        (0 : Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g) f t))

theorem lowRegularityFirstOrderActionTime_memLp
    (g : SmoothRiemannianMetric I M) {ρ δ : ℝ}
    (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (hcont : Continuous
      (lowerScaleFirstOrderActionThirdToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal))
    {Φ : ℝ} (hΦ : 0 ≤ Φ)
    (hlin : ∀ v : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g,
      ‖show lowerScaleFirstOrderActionThirdToSecondOrderSpace (I := I) (M := M) g from
        lowerScaleFirstOrderActionThirdToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal v‖ ≤ Φ * (1 + ‖v‖))
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) :
    AEStronglyMeasurable
        (lowRegularityFirstOrderActionTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f)
        (timeMeasure T) ∧
      (∀ᵐ t ∂timeMeasure T,
        ‖lowRegularityFirstOrderActionTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f t‖ ≤
          Φ * (1 + ‖maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
            (0 : Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g) f t‖)) ∧
      MemLp (lowRegularityFirstOrderActionTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f) 2
        (timeMeasure T) := by
  have hufield : AEStronglyMeasurable
      (fun t => maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
        (0 : Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g) f t) (timeMeasure T) :=
    Lp.aestronglyMeasurable _
  have hiso : AEStronglyMeasurable
      (fun t => solutionToOpH3 (I := I) (M := M) g
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
          (0 : Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g) f t)) (timeMeasure T) :=
    (LinearIsometry.toContinuousLinearMap
      (solutionToOpH3 (I := I) (M := M) g).toLinearIsometry).continuous
        |>.comp_aestronglyMeasurable hufield
  have hmeas : AEStronglyMeasurable
      (lowRegularityFirstOrderActionTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f)
      (timeMeasure T) :=
    hcont.comp_aestronglyMeasurable hiso
  have hbound : ∀ᵐ t ∂timeMeasure T,
      ‖lowRegularityFirstOrderActionTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f t‖ ≤
        Φ * (1 + ‖maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
          (0 : Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g) f t‖) := by
    refine Eventually.of_forall fun t => ?_
    have h := hlin (solutionToOpH3 (I := I) (M := M) g
      (maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
        (0 : Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g) f t))
    rwa [LinearIsometryEquiv.norm_map] at h
  have haffine : ∀ᵐ t ∂timeMeasure T,
      ‖lowRegularityFirstOrderActionTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f t‖ ≤
        Φ + Φ * ‖maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
          (0 : Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g) f t‖ := by
    filter_upwards [hbound] with t ht
    calc
      _ ≤ Φ * (1 + ‖maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
            (0 : Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g) f t‖) := ht
      _ = Φ + Φ * ‖maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
            (0 : Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g) f t‖ := by ring
  obtain ⟨hmem, -⟩ :=
    memLp_clm_affine (T := T)
      (maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
        (0 : Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g) f)
      (lowRegularityFirstOrderActionTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f)
      hmeas hΦ hΦ haffine
  exact ⟨hmeas, hbound, hmem⟩

omit [BoundarylessManifold I M] in
private theorem highCorePair {Y : Type*} [SeminormedAddCommGroup Y]
    (g : SmoothRiemannianMetric I M) {C : ℝ}
    (F : LowRegularity.Time.ThirdOrderDenseCore (I := I) (M := M) g → Y)
    (c : SmoothCcTensor g 0 2 → Y)
    (hval : ∀ T : SmoothCcTensor g 0 2,
      F ⟨ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T, ⟨T, rfl⟩⟩ = c T)
    (hpair : ∀ T U : SmoothCcTensor g 0 2,
      ‖c T - c U‖ ≤
        C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) (T - U)‖)
    (x y : LowRegularity.Time.ThirdOrderDenseCore (I := I) (M := M) g) :
    ‖F x - F y‖ ≤
      C * ‖(x : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (3 : ℝ)) -
        (y : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (3 : ℝ))‖ := by
  obtain ⟨T, hT⟩ := x.property
  obtain ⟨U, hU⟩ := y.property
  have hx : x = ⟨ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T, ⟨T, rfl⟩⟩ :=
    Subtype.ext hT.symm
  have hy : y = ⟨ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U, ⟨U, rfl⟩⟩ :=
    Subtype.ext hU.symm
  rw [hx, hy, hval, hval, ← map_sub]
  simpa only [ccToHsLin_apply] using hpair T U

theorem lowerScaleFirstOrderAction_lipschitz
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {ρ δ C : ℝ}
    (hρ : 0 < ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (hC : 0 ≤ C)
    (hHiPair : ∀ T U : SmoothCcTensor g 0 2,
      ‖(lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal T).firstOrderActionThirdToSecondOrder
            (I := I) (M := M) -
          (lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal U).firstOrderActionThirdToSecondOrder
            (I := I) (M := M)‖ ≤
        C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) (T - U)‖)
    (hLoPair : ∀ T U : SmoothCcTensor g 0 2,
      ‖(lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal T).firstOrderActionSecondToFirstOrder
            (I := I) (M := M) -
          (lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal U).firstOrderActionSecondToFirstOrder
            (I := I) (M := M)‖ ≤
        C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) (T - U)‖) :
    LipschitzWith ⟨C, hC⟩
        (lowerScaleFirstOrderActionThirdToSecondOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal) ∧
      LipschitzWith ⟨C, hC⟩
        (lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal) ∧
      (∀ T : SmoothCcTensor g 0 2,
        lowerScaleFirstOrderActionThirdToSecondOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal
            (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T) =
          (lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal T).firstOrderActionThirdToSecondOrder
            (I := I) (M := M)) ∧
      (∀ T : SmoothCcTensor g 0 2,
        lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal
            (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T) =
          (lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal T).firstOrderActionSecondToFirstOrder
            (I := I) (M := M)) ∧
      (∀ v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (3 : ℝ),
        (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (1 : ℝ) ≤ 2 by norm_num)).comp
              (lowerScaleFirstOrderActionThirdToSecondOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal v) =
          (lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal v).comp
            (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
              (show (2 : ℝ) ≤ 3 by norm_num))) := by
  have hdense : DenseRange (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)
  let FHi : LowRegularity.Time.ThirdOrderDenseCore (I := I) (M := M) g →
      lowerScaleFirstOrderActionThirdToSecondOrderSpace (I := I) (M := M) g :=
    LowRegularity.Time.firstOrderActionThirdToSecondOrderOnDenseCore (I := I) (M := M) g hρ.le hδ0 hδ_le hreal
  let FLo : LowRegularity.Time.ThirdOrderDenseCore (I := I) (M := M) g →
      lowerScaleFirstOrderActionSecondToFirstOrderSpace (I := I) (M := M) g :=
    LowRegularity.Time.firstOrderActionSecondToFirstOrderOnDenseCore (I := I) (M := M) g hρ.le hδ0 hδ_le hreal
  have hFHi : LipschitzWith ⟨C, hC⟩ FHi :=
    DifferentialGeometry.Analysis.Calculus.lipschitzWith_of_norm_sub_le hC FHi
      (highCorePair (I := I) (M := M) g FHi _
        (LowRegularity.Time.firstOrderActionThirdToSecondOrderOnDenseCore_apply (I := I) (M := M)
          g hρ.le hδ0 hδ_le hreal) hHiPair)
  have hFLo : LipschitzWith ⟨C, hC⟩ FLo :=
    DifferentialGeometry.Analysis.Calculus.lipschitzWith_of_norm_sub_le hC FLo
      (highCorePair (I := I) (M := M) g FLo _
        (LowRegularity.Time.firstOrderActionSecondToFirstOrderOnDenseCore_apply (I := I) (M := M)
          g hρ.le hδ0 hδ_le hreal) hLoPair)
  have hlipHi : LipschitzWith ⟨C, hC⟩
      (lowerScaleFirstOrderActionThirdToSecondOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal) :=
    dense_lipschitz (ccToHsLin_dense (I := I) (M := M) g 2 (by positivity))
      FHi hFHi
  have hlipLo : LipschitzWith ⟨C, hC⟩
      (lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal) :=
    dense_lipschitz (ccToHsLin_dense (I := I) (M := M) g 2 (by positivity))
      FLo hFLo
  have hcoreHi : ∀ T : SmoothCcTensor g 0 2,
      lowerScaleFirstOrderActionThirdToSecondOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal
          (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T) =
        (lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal T).firstOrderActionThirdToSecondOrder
          (I := I) (M := M) := by
    intro T
    have hext :=
      (ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)).extend_eq
        hFHi.continuous
        (⟨ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T, ⟨T, rfl⟩⟩ :
          LowRegularity.Time.ThirdOrderDenseCore (I := I) (M := M) g)
    exact hext.trans
      (LowRegularity.Time.firstOrderActionThirdToSecondOrderOnDenseCore_apply (I := I) (M := M)
        g hρ.le hδ0 hδ_le hreal T)
  have hcoreLo : ∀ T : SmoothCcTensor g 0 2,
      lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal
          (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T) =
        (lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal T).firstOrderActionSecondToFirstOrder
          (I := I) (M := M) := by
    intro T
    have hext :=
      (ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)).extend_eq
        hFLo.continuous
        (⟨ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) T, ⟨T, rfl⟩⟩ :
          LowRegularity.Time.ThirdOrderDenseCore (I := I) (M := M) g)
    exact hext.trans
      (LowRegularity.Time.firstOrderActionSecondToFirstOrderOnDenseCore_apply (I := I) (M := M)
        g hρ.le hδ0 hδ_le hreal T)
  refine ⟨hlipHi, hlipLo, hcoreHi, hcoreLo, ?_⟩
  obtain ⟨CP, K, hCP, hK, hpair⟩ :=
    radialFirstOrderAction_pairing_bound (I := I) (M := M) hDim g hρ hδ0 hδ_le hreal
  have hleft : Continuous fun v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) =>
      (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) ≤ 2 by norm_num)).comp
        (lowerScaleFirstOrderActionThirdToSecondOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal v) :=
    (ContinuousLinearMap.compL ℝ
      (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (3 : ℝ))
      (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (2 : ℝ))
      (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (1 : ℝ))).continuous₂.comp
        (continuous_const.prodMk hlipHi.continuous)
  have hright : Continuous fun v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) =>
      (lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal v).comp
        (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (2 : ℝ) ≤ 3 by norm_num)) :=
    (ContinuousLinearMap.compL ℝ
      (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (3 : ℝ))
      (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (2 : ℝ))
      (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (1 : ℝ))).continuous₂.comp
        (hlipLo.continuous.prodMk continuous_const)
  intro v
  refine hdense.induction_on v (isClosed_eq hleft hright) ?_
  intro T
  rw [hcoreHi T, hcoreLo T]
  exact (hpair T).2.2

theorem lowerScaleFirstOrderAction_extensions_commute
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {ρ δ C : ℝ}
    (hρ : 0 < ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (hC : 0 ≤ C)
    (hHiPair : ∀ T U : SmoothCcTensor g 0 2,
      ‖(lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal T).firstOrderActionThirdToSecondOrder
            (I := I) (M := M) -
          (lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal U).firstOrderActionThirdToSecondOrder
            (I := I) (M := M)‖ ≤
        C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) (T - U)‖)
    (hLoPair : ∀ T U : SmoothCcTensor g 0 2,
      ‖(lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal T).firstOrderActionSecondToFirstOrder
            (I := I) (M := M) -
          (lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal U).firstOrderActionSecondToFirstOrder
            (I := I) (M := M)‖ ≤
        C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) (T - U)‖)
    (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (3 : ℝ)) :
    (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) ≤ 2 by norm_num)).comp
          (lowerScaleFirstOrderActionThirdToSecondOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal v) =
      (lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal v).comp
        (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (2 : ℝ) ≤ 3 by norm_num)) :=
  (lowerScaleFirstOrderAction_lipschitz (I := I) (M := M) hDim g hρ hδ0 hδ_le hreal hC
    hHiPair hLoPair).2.2.2.2 v

def lowRegularityFirstOrderActionLowerScaleTime
    (g : SmoothRiemannianMetric I M) {ρ δ : ℝ}
    (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) :
    ℝ → (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (2 : ℝ) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)) :=
  fun t => lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
    (solutionToOpH3 (I := I) (M := M) g
      (maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
        (0 : Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g) f t))

theorem lowRegularityFirstOrderActionTime_extensions_commute
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {ρ δ C : ℝ}
    (hρ : 0 < ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (hC : 0 ≤ C)
    (hHiPair : ∀ T U : SmoothCcTensor g 0 2,
      ‖(lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal T).firstOrderActionThirdToSecondOrder
            (I := I) (M := M) -
          (lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal U).firstOrderActionThirdToSecondOrder
            (I := I) (M := M)‖ ≤
        C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) (T - U)‖)
    (hLoPair : ∀ T U : SmoothCcTensor g 0 2,
      ‖(lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal T).firstOrderActionSecondToFirstOrder
            (I := I) (M := M) -
          (lowCoreActionCoefficients (I := I) (M := M) g hρ.le hδ0 hδ_le hreal U).firstOrderActionSecondToFirstOrder
            (I := I) (M := M)‖ ≤
        C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) (T - U)‖)
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) :
    ∀ t : ℝ,
      (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) ≤ 2 by norm_num)).comp
            (lowRegularityFirstOrderActionTime (I := I) (M := M)
              g hρ.le hδ0 hδ_le hreal hT f t) =
        (lowRegularityFirstOrderActionLowerScaleTime (I := I) (M := M)
            g hρ.le hδ0 hδ_le hreal hT f t).comp
          (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (2 : ℝ) ≤ 3 by norm_num)) :=
  fun _ =>
    lowerScaleFirstOrderAction_extensions_commute (I := I) (M := M) hDim g hρ hδ0 hδ_le hreal hC
      hHiPair hLoPair _

theorem lowRegularityFirstOrderActionLowerScaleTime_memLp
    (g : SmoothRiemannianMetric I M) {ρ δ : ℝ}
    (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (hcont : Continuous
      (lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal))
    {Φ : ℝ} (hΦ : 0 ≤ Φ)
    (hlin : ∀ v : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g,
      ‖show lowerScaleFirstOrderActionSecondToFirstOrderSpace (I := I) (M := M) g from
        lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal v‖ ≤ Φ * (1 + ‖v‖))
    {T : ℝ} (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T) :
    AEStronglyMeasurable
        (lowRegularityFirstOrderActionLowerScaleTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f)
        (timeMeasure T) ∧
      MemLp (lowRegularityFirstOrderActionLowerScaleTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f) 2
        (timeMeasure T) := by
  have hufield : AEStronglyMeasurable
      (fun t => maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
        (0 : Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g) f t) (timeMeasure T) :=
    Lp.aestronglyMeasurable _
  have hiso : AEStronglyMeasurable
      (fun t => solutionToOpH3 (I := I) (M := M) g
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
          (0 : Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g) f t)) (timeMeasure T) :=
    (LinearIsometry.toContinuousLinearMap
      (solutionToOpH3 (I := I) (M := M) g).toLinearIsometry).continuous
        |>.comp_aestronglyMeasurable hufield
  have hmeas : AEStronglyMeasurable
      (lowRegularityFirstOrderActionLowerScaleTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f)
      (timeMeasure T) :=
    hcont.comp_aestronglyMeasurable hiso
  have haffine : ∀ᵐ t ∂timeMeasure T,
      ‖lowRegularityFirstOrderActionLowerScaleTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f t‖ ≤
        Φ + Φ * ‖maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
          (0 : Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g) f t‖ := by
    refine Filter.Eventually.of_forall fun t => ?_
    have h := hlin (solutionToOpH3 (I := I) (M := M) g
      (maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
        (0 : Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g) f t))
    rw [LinearIsometryEquiv.norm_map] at h
    calc
      _ ≤ Φ * (1 + ‖maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
            (0 : Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g) f t‖) := h
      _ = Φ + Φ * ‖maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
            (0 : Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g) f t‖ := by ring
  obtain ⟨hmem, -⟩ :=
    memLp_clm_affine (T := T)
      (maximalRegularityDuhamelSolutionField (I := I) (M := M) (1 : ℝ) hT
        (0 : Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g) f)
      (lowRegularityFirstOrderActionLowerScaleTime (I := I) (M := M) g hρ hδ0 hδ_le hreal hT f)
      hmeas hΦ hΦ haffine
  exact ⟨hmeas, hmem⟩

def lowRegularitySecondOrderActionTotal
    (g : SmoothRiemannianMetric I M) {ρ δ : ℝ}
    (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    {T R : ℝ} (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T)
    (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂timeMeasure T,
      ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
        (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (1 : ℝ) hT
          (0 : Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g) f t)‖ ≤ R) :
    ℝ → (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (4 : ℝ) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (2 : ℝ)) :=
  fun t =>
    Intrinsic.DeTurck.PrincipalOperator.lowRegularityPrincipalSecondOrderActionTime (I := I) (M := M) g hT f hR hball t +
      lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
        (Intrinsic.DeTurck.PrincipalOperator.lowRegularityStateL2 (I := I) (M := M) g hT f hR hball t)

private theorem a2Hi_total_le
    (g : SmoothRiemannianMetric I M) {ρ δ c : ℝ}
    (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (hcont : Continuous
      (lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal))
    (hcore : ∀ S : SmoothCcTensor g 0 2,
      lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
          (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) S) =
        (lowCoreActionCoefficients (I := I) (M := M) g hρ hδ0 hδ_le hreal S).secondOrderActionFourthToSecondOrder
          (I := I) (M := M))
    (hbd : ∀ S : SmoothCcTensor g 0 2,
      ‖(lowCoreActionCoefficients (I := I) (M := M) g hρ hδ0 hδ_le hreal S).secondOrderActionFourthToSecondOrder
        (I := I) (M := M)‖ ≤ c)
    (v : DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g) :
    ‖show lowerScaleSecondOrderActionFourthToSecondOrderSpace (I := I) (M := M) g from
      lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal v‖ ≤ c := by
  have hdense : DenseRange (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by norm_num)
  have hclosed : IsClosed {w : DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g |
      ‖show lowerScaleSecondOrderActionFourthToSecondOrderSpace (I := I) (M := M) g from
        lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal w‖ ≤ c} :=
    isClosed_le
      (Continuous.comp
        (continuous_norm (E := lowerScaleSecondOrderActionFourthToSecondOrderSpace (I := I) (M := M) g)) hcont)
      continuous_const
  refine hdense.induction_on v hclosed ?_
  intro S
  have h := hbd S
  rw [← hcore S] at h
  exact h

private theorem a2Lo_total_le
    (g : SmoothRiemannianMetric I M) {ρ δ c : ℝ}
    (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (hcont : Continuous
      (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal))
    (hcore : ∀ S : SmoothCcTensor g 0 2,
      lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
          (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) S) =
        (lowCoreActionCoefficients (I := I) (M := M) g hρ hδ0 hδ_le hreal S).secondOrderActionThirdToFirstOrder
          (I := I) (M := M))
    (hbd : ∀ S : SmoothCcTensor g 0 2,
      ‖(lowCoreActionCoefficients (I := I) (M := M) g hρ hδ0 hδ_le hreal S).secondOrderActionThirdToFirstOrder
        (I := I) (M := M)‖ ≤ c)
    (v : DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g) :
    ‖show lowerScaleSecondOrderActionThirdToFirstOrderSpace (I := I) (M := M) g from
      lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal v‖ ≤ c := by
  have hdense : DenseRange (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by norm_num)
  have hclosed : IsClosed {w : DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g |
      ‖show lowerScaleSecondOrderActionThirdToFirstOrderSpace (I := I) (M := M) g from
        lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal w‖ ≤ c} :=
    isClosed_le
      (Continuous.comp
        (continuous_norm (E := lowerScaleSecondOrderActionThirdToFirstOrderSpace (I := I) (M := M) g)) hcont)
      continuous_const
  refine hdense.induction_on v hclosed ?_
  intro S
  have h := hbd S
  rw [← hcore S] at h
  exact h

theorem lowerScaleSecondOrderAction_small
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {ρ₀ δ : ℝ}
    (hρ₀ : 0 < ρ₀) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ₀ →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ 0 ≤ C ∧
      ∀ (hρ0 : 0 ≤ ρ)
        (hreal' : ∀ S : SmoothCcTensor g 0 2,
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
            gFibreOpBound (I := I) (M := M) g
              (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ),
        Continuous (lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal') ∧
          Continuous (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal') ∧
          (∀ v : DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g,
            ‖show lowerScaleSecondOrderActionFourthToSecondOrderSpace (I := I) (M := M) g from
              lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal' v‖ ≤ C * ρ) ∧
          (∀ v : DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g,
            ‖show lowerScaleSecondOrderActionThirdToFirstOrderSpace (I := I) (M := M) g from
              lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal' v‖ ≤ C * ρ) ∧
          (∀ v : DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g,
            (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
                (show (1 : ℝ) ≤ 2 by norm_num)).comp
                  (lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal' v) =
              (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal' v).comp
                (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
                  (show (3 : ℝ) ≤ 4 by norm_num))) := by
  obtain ⟨ρL, CL, hρL, hρL_le, hlipdata⟩ :=
    radialSecondOrderAction_lipschitz (I := I) (M := M) hDim g hρ₀ hδ0 hδ_le hreal
  have hrealL : ∀ S : SmoothCcTensor g 0 2,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρL →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ :=
    fun S hS => hreal S (hS.trans hρL_le)
  obtain ⟨ρA, CA, hρA, hρA_le, hCA, hpairdata⟩ :=
    radialSecondOrderAction_pairing_bound (I := I) (M := M) hDim g hρL hδ0 hδ_le hrealL
  refine ⟨ρA, CA, hρA, hρA_le.trans hρL_le, hCA, ?_⟩
  intro hρ0 hreal'
  obtain ⟨hlip, hlipLo, hcore, hcoreLo, hsq⟩ := hlipdata (r := ρA) hρ0 hρA_le
  refine ⟨hlip.continuous, hlipLo.continuous, fun v => ?_, fun v => ?_, hsq⟩
  · exact a2Hi_total_le (I := I) (M := M) g hρ0 hδ0 hδ_le hreal'
      hlip.continuous hcore (fun S => (hpairdata S hρ0 hρA_le).1) v
  · exact a2Lo_total_le (I := I) (M := M) g hρ0 hδ0 hδ_le hreal'
      hlipLo.continuous hcoreLo (fun S => (hpairdata S hρ0 hρA_le).2.1) v

theorem lowerScaleSecondOrderAction_norm_lt_one
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {ρ₀ δ : ℝ}
    (hρ₀ : 0 < ρ₀) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ₀ →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ 0 ≤ C ∧ C * ρ < 1 ∧
      ∀ (hρ0 : 0 ≤ ρ)
        (hreal' : ∀ S : SmoothCcTensor g 0 2,
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
            gFibreOpBound (I := I) (M := M) g
              (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ),
        Continuous (lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal') ∧
          Continuous (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal') ∧
          (∀ v : DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g,
            ‖show lowerScaleSecondOrderActionFourthToSecondOrderSpace (I := I) (M := M) g from
              lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal' v‖ ≤ C * ρ) ∧
          (∀ v : DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g,
            ‖show lowerScaleSecondOrderActionThirdToFirstOrderSpace (I := I) (M := M) g from
              lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal' v‖ ≤ C * ρ) ∧
          (∀ v : DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g,
            (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
                (show (1 : ℝ) ≤ 2 by norm_num)).comp
                  (lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal' v) =
              (lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal' v).comp
                (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
                  (show (3 : ℝ) ≤ 4 by norm_num))) := by
  obtain ⟨ρL, CL, hρL, hρL_le, hlipdata⟩ :=
    radialSecondOrderAction_lipschitz (I := I) (M := M) hDim g hρ₀ hδ0 hδ_le hreal
  have hrealL : ∀ S : SmoothCcTensor g 0 2,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρL →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ :=
    fun S hS => hreal S (hS.trans hρL_le)
  obtain ⟨ρA, CA, hρA_le, hρA, hCA, hpairdata⟩ :=
    radialSecondOrderAction_pairing_bound_on_radius (I := I) (M := M) hDim g hρL hδ0 hδ_le hrealL
  let ρ : ℝ := min ρA (1 / (CA + 1))
  have hden : 0 < CA + 1 := by linarith only [hCA]
  have hρ : 0 < ρ := lt_min hρA (one_div_pos.mpr hden)
  have hρA' : ρ ≤ ρA := min_le_left _ _
  have hρL' : ρ ≤ ρL := hρA'.trans hρA_le
  have hρ₀' : ρ ≤ ρ₀ := hρL'.trans hρL_le
  have hρcap : ρ ≤ 1 / (CA + 1) := min_le_right _ _
  have hsmall : CA * ρ < 1 := by
    calc
      CA * ρ ≤ CA * (1 / (CA + 1)) := mul_le_mul_of_nonneg_left hρcap hCA
      _ = CA / (CA + 1) := by ring
      _ < 1 := (div_lt_one hden).2 (by linarith only [hCA])
  refine ⟨ρ, CA, hρ, hρ₀', hCA, hsmall, ?_⟩
  intro hρ0 hreal'
  obtain ⟨hlip, hlipLo, hcore, hcoreLo, hsq⟩ :=
    hlipdata (r := ρ) hρ0 hρL'
  refine ⟨hlip.continuous, hlipLo.continuous, fun v => ?_, fun v => ?_, hsq⟩
  · exact a2Hi_total_le (I := I) (M := M) g hρ0 hδ0 hδ_le hreal'
      hlip.continuous hcore (fun S => (hpairdata hρ0 hρA' S).1) v
  · exact a2Lo_total_le (I := I) (M := M) g hρ0 hδ0 hδ_le hreal'
      hlipLo.continuous hcoreLo (fun S => (hpairdata hρ0 hρA' S).2.1) v

theorem lowRegularitySecondOrderActionTotal_measurable_and_bounded
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {ρ₀ δ : ℝ}
    (hρ₀ : 0 < ρ₀) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ₀ →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ 0 ≤ C ∧
      ∀ (hρ0 : 0 ≤ ρ)
        (hreal' : ∀ S : SmoothCcTensor g 0 2,
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
            gFibreOpBound (I := I) (M := M) g
              (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
        {R : ℝ} (hR : 0 ≤ R), R ≤ ρ →
        ∀ {T : ℝ} (hT : 0 < T)
          (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T)
          (hball : ∀ᵐ t ∂timeMeasure T,
            ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
              (g := g) (r := 0) (s := 2)
              (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
              (maximalRegularityDuhamelSolutionField (I := I) (M := M)
                (1 : ℝ) hT
                (0 : Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g) f t)‖ ≤ R),
          AEStronglyMeasurable
              (lowRegularitySecondOrderActionTotal (I := I) (M := M)
                g hρ0 hδ0 hδ_le hreal' hT f hR hball)
              (timeMeasure T) ∧
            (∀ᵐ t ∂timeMeasure T,
              ‖lowRegularitySecondOrderActionTotal (I := I) (M := M)
                g hρ0 hδ0 hδ_le hreal' hT f hR hball t‖ ≤ C * ρ) := by
  obtain ⟨ρP, CP, hρP, hdataP⟩ :=
    Intrinsic.DeTurck.PrincipalOperator.lowRegularityPrincipalSecondOrderActionTime_measurable_bounded_and_ae_eq (I := I) (M := M) hDim g
  have hρ₁ : 0 < min ρ₀ ρP := lt_min hρ₀ hρP
  have hreal₁ : ∀ S : SmoothCcTensor g 0 2,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ min ρ₀ ρP →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ :=
    fun S hS => hreal S (hS.trans (min_le_left _ _))
  obtain ⟨ρ, CA, hρ, hρ_le₁, hCA, hA2⟩ :=
    lowerScaleSecondOrderAction_small (I := I) (M := M) hDim g hρ₁ hδ0 hδ_le hreal₁
  refine ⟨ρ, (CP : ℝ) + CA, hρ, hρ_le₁.trans (min_le_left _ _),
    add_nonneg CP.coe_nonneg hCA, ?_⟩
  intro hρ0 hreal' R hR hRρ T hT f hball
  obtain ⟨hcont, -, hsmall, -, -⟩ := hA2 hρ0 hreal'
  obtain ⟨hmeasP, hboundP, -⟩ :=
    hdataP hR (hRρ.trans (hρ_le₁.trans (min_le_right _ _))) hT f hball
  have hstate : AEStronglyMeasurable
      (fun t => lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal'
        (Intrinsic.DeTurck.PrincipalOperator.lowRegularityStateL2 (I := I) (M := M) g hT f hR hball t))
      (timeMeasure T) :=
    hcont.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable
        (Intrinsic.DeTurck.PrincipalOperator.lowRegularityStateL2 (I := I) (M := M) g hT f hR hball))
  refine ⟨hmeasP.add hstate, ?_⟩
  filter_upwards [hboundP] with t ht
  have ht' : ‖show lowerScaleSecondOrderActionFourthToSecondOrderSpace (I := I) (M := M) g from
      Intrinsic.DeTurck.PrincipalOperator.lowRegularityPrincipalSecondOrderActionTime (I := I) (M := M) g hT f hR hball t‖ ≤ (CP : ℝ) * R := ht
  calc
    ‖lowRegularitySecondOrderActionTotal (I := I) (M := M)
        g hρ0 hδ0 hδ_le hreal' hT f hR hball t‖ ≤
        ‖show lowerScaleSecondOrderActionFourthToSecondOrderSpace (I := I) (M := M) g from
            Intrinsic.DeTurck.PrincipalOperator.lowRegularityPrincipalSecondOrderActionTime (I := I) (M := M) g hT f hR hball t‖ +
          ‖show lowerScaleSecondOrderActionFourthToSecondOrderSpace (I := I) (M := M) g from
            lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal'
              (Intrinsic.DeTurck.PrincipalOperator.lowRegularityStateL2 (I := I) (M := M) g hT f hR hball t)‖ :=
      ContinuousLinearMap.opNorm_add_le _ _
    _ ≤ (CP : ℝ) * R + CA * ρ :=
      add_le_add ht'
        (hsmall (Intrinsic.DeTurck.PrincipalOperator.lowRegularityStateL2 (I := I) (M := M) g hT f hR hball t))
    _ ≤ (CP : ℝ) * ρ + CA * ρ :=
      add_le_add (mul_le_mul_of_nonneg_left hRρ CP.coe_nonneg) le_rfl
    _ = ((CP : ℝ) + CA) * ρ := by ring

def lowRegularitySecondOrderActionLowerScaleTime
    (g : SmoothRiemannianMetric I M) {T R : ℝ}
    (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T)
    (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂timeMeasure T,
      ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
        (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (1 : ℝ) hT
          (0 : Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g) f t)‖ ≤ R) :
    ℝ → (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)) :=
  fun t =>
    (Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
        (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)).comp
      (Intrinsic.DeTurck.PrincipalOperator.Pairing.lowRegularityPrincipalOperatorH1 (I := I) (M := M) g
        (aeSetLift (Intrinsic.DeTurck.PrincipalOperator.principalOperatorDomainBall_zero (I := I) (M := M) g hR)
          (Intrinsic.DeTurck.PrincipalOperator.lowRegularityStateL2 (I := I) (M := M) g hT f hR hball) t).1)

theorem lowRegularitySecondOrderActionLowerScaleTime_measurable_bounded_and_compatible
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ {R : ℝ} (hR : 0 ≤ R), R ≤ ρ →
        ∀ {T : ℝ} (hT : 0 < T)
          (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T)
    (hball : ∀ᵐ t ∂timeMeasure T,
      ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
        (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (1 : ℝ) hT
          (0 : Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g) f t)‖ ≤ R),
          AEStronglyMeasurable
              (lowRegularitySecondOrderActionLowerScaleTime (I := I) (M := M) g hT f hR hball)
              (timeMeasure T) ∧
            (∀ t : ℝ,
              ‖show lowerScaleSecondOrderActionThirdToFirstOrderSpace (I := I) (M := M) g from
                lowRegularitySecondOrderActionLowerScaleTime (I := I) (M := M) g hT f hR hball t‖ ≤
                  C * R) ∧
            (∀ t : ℝ,
              (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
                  (show (1 : ℝ) ≤ 2 by norm_num)).comp
                    (Intrinsic.DeTurck.PrincipalOperator.lowRegularityPrincipalSecondOrderActionTime (I := I) (M := M) g hT f hR hball t) =
                (lowRegularitySecondOrderActionLowerScaleTime (I := I) (M := M) g hT f hR hball t).comp
                  (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
                    (show (3 : ℝ) ≤ 4 by norm_num))) := by
  obtain ⟨ρc, hρc, hcomm⟩ := Intrinsic.DeTurck.PrincipalOperator.Pairing.lowRegularityPrincipalOperators_commute (I := I) (M := M) hDim g
  obtain ⟨ρn, C42, C31, hρn, hC42, hC31, hnorm⟩ :=
    Intrinsic.DeTurck.PrincipalOperator.Pairing.lowRegularityPrincipalOperators_pairing_bound (I := I) (M := M) hDim g
  obtain ⟨ρk, hρk, hcontOn⟩ := Intrinsic.DeTurck.PrincipalOperator.Pairing.lowRegularityPrincipalOperatorH1_continuousOn (I := I) (M := M) hDim g
  refine ⟨min ρc (min ρn ρk), C31, lt_min hρc (lt_min hρn hρk), hC31, ?_⟩
  intro R hR hRρ T hT f hball
  have hRc : R ≤ ρc := hRρ.trans (min_le_left _ _)
  have hRn : R ≤ ρn :=
    hRρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRk : R ≤ ρk :=
    hRρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmem : ∀ᵐ t ∂timeMeasure T,
      Intrinsic.DeTurck.PrincipalOperator.lowRegularityStateL2 (I := I) (M := M) g hT f hR hball t ∈
        Intrinsic.DeTurck.PrincipalOperator.principalOperatorDomainBall (I := I) (M := M) g R := by
    simpa only [Intrinsic.DeTurck.PrincipalOperator.principalOperatorDomainBall, Set.mem_ofPred_eq] using
      Intrinsic.DeTurck.PrincipalOperator.lowRegularityState_ae_le (I := I) (M := M) g hT f hR hball
  have hsub : Intrinsic.DeTurck.PrincipalOperator.principalOperatorDomainBall (I := I) (M := M) g R ⊆
      {S : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (2 : ℝ) | ‖S‖ ≤ ρk} :=
    fun _ hS => le_trans hS hRk
  have hres : Continuous
      (Set.domRestrict (Intrinsic.DeTurck.PrincipalOperator.principalOperatorDomainBall (I := I) (M := M) g R)
        (Intrinsic.DeTurck.PrincipalOperator.Pairing.lowRegularityPrincipalOperatorH1 (I := I) (M := M) g)) :=
    (hcontOn.mono hsub).domRestrict
  have hΦ : Continuous fun x : Intrinsic.DeTurck.PrincipalOperator.principalOperatorDomainBall (I := I) (M := M) g R =>
      (Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
          (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)).comp
        (Intrinsic.DeTurck.PrincipalOperator.Pairing.lowRegularityPrincipalOperatorH1 (I := I) (M := M) g x.1) :=
    (ContinuousLinearMap.compL ℝ
      (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (3 : ℝ))
      (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ))
      (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (1 : ℝ))).continuous₂.comp
        (continuous_const.prodMk hres)
  refine ⟨hΦ.comp_aestronglyMeasurable
      (aeSetLift_aesm (Intrinsic.DeTurck.PrincipalOperator.principalOperatorDomainBall_zero (I := I) (M := M) g hR)
        (Intrinsic.DeTurck.PrincipalOperator.lowRegularityStateL2 (I := I) (M := M) g hT f hR hball) hmem),
    ?_, ?_⟩
  · intro t
    have hxR : ‖(aeSetLift (Intrinsic.DeTurck.PrincipalOperator.principalOperatorDomainBall_zero (I := I) (M := M) g hR)
          (Intrinsic.DeTurck.PrincipalOperator.lowRegularityStateL2 (I := I) (M := M) g hT f hR hball) t).1‖ ≤ R :=
      (aeSetLift (Intrinsic.DeTurck.PrincipalOperator.principalOperatorDomainBall_zero (I := I) (M := M) g hR)
        (Intrinsic.DeTurck.PrincipalOperator.lowRegularityStateL2 (I := I) (M := M) g hT f hR hball) t).2
    have heq : ‖show lowerScaleSecondOrderActionThirdToFirstOrderSpace (I := I) (M := M) g from
          lowRegularitySecondOrderActionLowerScaleTime (I := I) (M := M) g hT f hR hball t‖ =
        ‖show pLoOp (I := I) (M := M) g from
          Intrinsic.DeTurck.PrincipalOperator.Pairing.lowRegularityPrincipalOperatorH1 (I := I) (M := M) g
            (aeSetLift (Intrinsic.DeTurck.PrincipalOperator.principalOperatorDomainBall_zero (I := I) (M := M) g hR)
              (Intrinsic.DeTurck.PrincipalOperator.lowRegularityStateL2 (I := I) (M := M) g hT f hR hball) t).1‖ :=
      Tensor.SobolevScale.Basic.norm_congr_comp (I := I) (M := M) _ _
    rw [heq]
    exact ((hnorm _ (hxR.trans hRn)).2).trans
      (mul_le_mul_of_nonneg_left hxR hC31)
  · intro t
    have hxR : ‖(aeSetLift (Intrinsic.DeTurck.PrincipalOperator.principalOperatorDomainBall_zero (I := I) (M := M) g hR)
          (Intrinsic.DeTurck.PrincipalOperator.lowRegularityStateL2 (I := I) (M := M) g hT f hR hball) t).1‖ ≤ R :=
      (aeSetLift (Intrinsic.DeTurck.PrincipalOperator.principalOperatorDomainBall_zero (I := I) (M := M) g hR)
        (Intrinsic.DeTurck.PrincipalOperator.lowRegularityStateL2 (I := I) (M := M) g hT f hR hball) t).2
    have hsq := hcomm _ (hxR.trans hRc)
    have hstep := congrArg
      (fun L : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (4 : ℝ) →L[ℝ]
          Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ) =>
        (Tensor.SobolevScale.Basic.tensorHsCongrL (I := I) (M := M) g 0 2
          (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)).comp L) hsq
    simp only [← ContinuousLinearMap.comp_assoc] at hstep
    rw [Tensor.SobolevScale.Basic.tensorHsCongrL_incl (I := I) (M := M) (g := g) (r := 0) (s := 2)
        (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num) (rfl : (2 : ℝ) = (2 : ℝ))
        (show ((1 : ℕ) : ℝ) ≤ (2 : ℝ) by norm_num)
        (show (1 : ℝ) ≤ (2 : ℝ) by norm_num),
      Tensor.SobolevScale.Basic.tensorHsCongrL_refl, ContinuousLinearMap.comp_id] at hstep
    exact hstep

def lowRegularitySecondOrderActionTotalLowerScale
    (g : SmoothRiemannianMetric I M) {ρ δ : ℝ}
    (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    {T R : ℝ} (hT : 0 < T)
    (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T)
    (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂timeMeasure T,
      ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
        (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (1 : ℝ) hT
          (0 : Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g) f t)‖ ≤ R) :
    ℝ → (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)) :=
  fun t =>
    lowRegularitySecondOrderActionLowerScaleTime (I := I) (M := M) g hT f hR hball t +
      lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
        (Intrinsic.DeTurck.PrincipalOperator.lowRegularityStateL2 (I := I) (M := M) g hT f hR hball t)

theorem lowRegularitySecondOrderActionTotalLowerScale_measurable_bounded_and_compatible
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {ρ₀ δ : ℝ}
    (hρ₀ : 0 < ρ₀) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ₀ →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ 0 ≤ C ∧
      ∀ (hρ0 : 0 ≤ ρ)
        (hreal' : ∀ S : SmoothCcTensor g 0 2,
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
            gFibreOpBound (I := I) (M := M) g
              (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
        {R : ℝ} (hR : 0 ≤ R), R ≤ ρ →
        ∀ {T : ℝ} (hT : 0 < T)
          (f : timeL2 (DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g) T)
    (hball : ∀ᵐ t ∂timeMeasure T,
      ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M)
        (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (1 : ℝ) hT
          (0 : Intrinsic.DeTurck.PrincipalOperator.metricThirdOrderSobolev (I := I) (M := M) g) f t)‖ ≤ R),
          AEStronglyMeasurable
              (lowRegularitySecondOrderActionTotalLowerScale (I := I) (M := M)
                g hρ0 hδ0 hδ_le hreal' hT f hR hball)
              (timeMeasure T) ∧
            (∀ᵐ t ∂timeMeasure T,
              ‖lowRegularitySecondOrderActionTotalLowerScale (I := I) (M := M)
                g hρ0 hδ0 hδ_le hreal' hT f hR hball t‖ ≤ C * ρ) ∧
            (∀ t : ℝ,
              (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
                  (show (1 : ℝ) ≤ 2 by norm_num)).comp
                    (lowRegularitySecondOrderActionTotal (I := I) (M := M)
                      g hρ0 hδ0 hδ_le hreal' hT f hR hball t) =
                (lowRegularitySecondOrderActionTotalLowerScale (I := I) (M := M)
                    g hρ0 hδ0 hδ_le hreal' hT f hR hball t).comp
                  (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
                    (show (3 : ℝ) ≤ 4 by norm_num))) := by
  obtain ⟨ρP, CP, hρP, hCP, hdataP⟩ :=
    lowRegularitySecondOrderActionLowerScaleTime_measurable_bounded_and_compatible (I := I) (M := M) hDim g
  have hρ₁ : 0 < min ρ₀ ρP := lt_min hρ₀ hρP
  have hreal₁ : ∀ S : SmoothCcTensor g 0 2,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ min ρ₀ ρP →
        gFibreOpBound (I := I) (M := M) g
          (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ :=
    fun S hS => hreal S (hS.trans (min_le_left _ _))
  obtain ⟨ρ, CA, hρ, hρ_le₁, hCA, hA2⟩ :=
    lowerScaleSecondOrderAction_small (I := I) (M := M) hDim g hρ₁ hδ0 hδ_le hreal₁
  refine ⟨ρ, CP + CA, hρ, hρ_le₁.trans (min_le_left _ _),
    add_nonneg hCP hCA, ?_⟩
  intro hρ0 hreal' R hR hRρ T hT f hball
  obtain ⟨-, hcontLo, -, hsmallLo, hsqA⟩ := hA2 hρ0 hreal'
  obtain ⟨hmeasP, hboundP, hsqP⟩ :=
    hdataP hR (hRρ.trans (hρ_le₁.trans (min_le_right _ _))) hT f hball
  have hstate : AEStronglyMeasurable
      (fun t => lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal'
        (Intrinsic.DeTurck.PrincipalOperator.lowRegularityStateL2 (I := I) (M := M) g hT f hR hball t))
      (timeMeasure T) :=
    hcontLo.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable
        (Intrinsic.DeTurck.PrincipalOperator.lowRegularityStateL2 (I := I) (M := M) g hT f hR hball))
  refine ⟨hmeasP.add hstate, ?_, ?_⟩
  · refine Filter.Eventually.of_forall fun t => ?_
    calc
      ‖lowRegularitySecondOrderActionTotalLowerScale (I := I) (M := M)
          g hρ0 hδ0 hδ_le hreal' hT f hR hball t‖ ≤
          ‖show lowerScaleSecondOrderActionThirdToFirstOrderSpace (I := I) (M := M) g from
              lowRegularitySecondOrderActionLowerScaleTime (I := I) (M := M) g hT f hR hball t‖ +
            ‖show lowerScaleSecondOrderActionThirdToFirstOrderSpace (I := I) (M := M) g from
              lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal'
                (Intrinsic.DeTurck.PrincipalOperator.lowRegularityStateL2 (I := I) (M := M) g hT f hR hball t)‖ :=
        ContinuousLinearMap.opNorm_add_le _ _
      _ ≤ CP * R + CA * ρ :=
        add_le_add (hboundP t)
          (hsmallLo (Intrinsic.DeTurck.PrincipalOperator.lowRegularityStateL2 (I := I) (M := M) g hT f hR hball t))
      _ ≤ CP * ρ + CA * ρ :=
        add_le_add (mul_le_mul_of_nonneg_left hRρ hCP) le_rfl
      _ = (CP + CA) * ρ := by ring
  · intro t
    have hHi : lowRegularitySecondOrderActionTotal (I := I) (M := M)
          g hρ0 hδ0 hδ_le hreal' hT f hR hball t =
        Intrinsic.DeTurck.PrincipalOperator.lowRegularityPrincipalSecondOrderActionTime (I := I) (M := M) g hT f hR hball t +
          lowerScaleSecondOrderActionFourthToSecondOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal'
            (Intrinsic.DeTurck.PrincipalOperator.lowRegularityStateL2 (I := I) (M := M) g hT f hR hball t) := rfl
    have hLo : lowRegularitySecondOrderActionTotalLowerScale (I := I) (M := M)
          g hρ0 hδ0 hδ_le hreal' hT f hR hball t =
        lowRegularitySecondOrderActionLowerScaleTime (I := I) (M := M) g hT f hR hball t +
          lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ0 hδ0 hδ_le hreal'
            (Intrinsic.DeTurck.PrincipalOperator.lowRegularityStateL2 (I := I) (M := M) g hT f hR hball t) := rfl
    rw [hHi, hLo, ContinuousLinearMap.comp_add, hsqP t,
      hsqA (Intrinsic.DeTurck.PrincipalOperator.lowRegularityStateL2 (I := I) (M := M) g hT f hR hball t),
      ← ContinuousLinearMap.add_comp]

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Time

end
