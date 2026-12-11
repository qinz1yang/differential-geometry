module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.FirstOrder.Decomposition
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Solution.FixedPoint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Remainder.ZeroOrderBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Remainder.Symmetry
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothInclusion
import all DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Time.LowOrderOperators

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.UniformPathBounds

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Lifting

open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Analysis.Parabolic (lowerState)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet (ccTensorToHs ccTensorToHs_add ccTensorToHs_coeff)
open DifferentialGeometry.Analysis.Spectral (ccToHsLin ccToHsLin_apply ccToHsLin_dense deTurckSmoothN deTurckSmoothRemainder deTurckSmoothRemainderTensorHs norm_smoothCc_congr norm_smoothCcToTensorHs_ccTensor02Symm_le smoothCcToTensorHs smoothCcToTensorHs_eq_ccToHs tensorHsCongr_smoothCc tensorHsInclusion_ccTensorToHs tensorHsInclusion_smoothCcToTensorHs)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem tensorHsCongr_symm_self (g : SmoothRiemannianMetric I M) {a b : ℝ}
    (hab : a = b) (u : Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 a) :
    Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2 hab.symm
        (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2 hab u) = u := by
  cases hab
  rfl

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
theorem deTurckSmoothRem_congr (g₀ g_bg : SmoothRiemannianMetric I M)
    {S U : SmoothCcTensor g₀ 0 2} (h : S = U) {δ : ℝ} (hδ_lt : δ < 1)
    (hS : gFibreOpBound (I := I) (M := M) g₀
      (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ S) δ)
    (hU : gFibreOpBound (I := I) (M := M) g₀
      (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ U) δ) :
    deTurckSmoothRemainder (I := I) g₀ g_bg S hδ_lt hS =
      deTurckSmoothRemainder (I := I) g₀ g_bg U hδ_lt hU := by
  subst h
  rfl

section A1

variable (g : SmoothRiemannianMetric I M) {ρ δ : ℝ}

abbrev lowerScaleFirstOrderActionSecondToFirstOrderLocallyLipschitz (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ) : Prop :=
  ∀ r : ℝ, ∃ K : ℝ, ∀ S U : SmoothCcTensor g 0 2,
    ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S‖ ≤ r →
    ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U‖ ≤ r →
      ‖(LowRegularity.Time.lowCoreActionCoefficients (I := I) (M := M) g hρ hδ0 hδ_le hreal S).firstOrderActionSecondToFirstOrder
              (I := I) (M := M) -
            (LowRegularity.Time.lowCoreActionCoefficients (I := I) (M := M) g hρ hδ0 hδ_le hreal U).firstOrderActionSecondToFirstOrder
              (I := I) (M := M)‖ ≤
        K * ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S -
          ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) U‖

variable {g}

theorem lowerScaleFirstOrderActionSecondToFirstOrder_apply_ccToHsLin {hρ : 0 ≤ ρ} {hδ0 : 0 ≤ δ} {hδ_le : δ ≤ 1 / 3}
    {hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ}
    (hpair : lowerScaleFirstOrderActionSecondToFirstOrderLocallyLipschitz (I := I) (M := M) g hρ hδ0 hδ_le hreal)
    (S : SmoothCcTensor g 0 2) :
    LowRegularity.Time.lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
        (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S) =
      (LowRegularity.Time.lowCoreActionCoefficients (I := I) (M := M) g hρ hδ0 hδ_le hreal S).firstOrderActionSecondToFirstOrder
        (I := I) (M := M) :=
  DifferentialGeometry.Analysis.extend_pair_apply
    (ccToHsLin_dense (I := I) (M := M) g 2 (by positivity))
    (LowRegularity.Time.firstOrderActionSecondToFirstOrderOnDenseCore (I := I) (M := M) g hρ hδ0 hδ_le hreal)
    (fun U => (LowRegularity.Time.lowCoreActionCoefficients (I := I) (M := M) g hρ hδ0 hδ_le hreal U).firstOrderActionSecondToFirstOrder
      (I := I) (M := M))
    (LowRegularity.Time.firstOrderActionSecondToFirstOrderOnDenseCore_apply (I := I) (M := M)
      g hρ hδ0 hδ_le hreal)
    hpair S

theorem lowerScaleFirstOrderActionSecondToFirstOrder_continuous {hρ : 0 ≤ ρ} {hδ0 : 0 ≤ δ} {hδ_le : δ ≤ 1 / 3}
    {hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ}
    (hpair : lowerScaleFirstOrderActionSecondToFirstOrderLocallyLipschitz (I := I) (M := M) g hρ hδ0 hδ_le hreal) :
    Continuous (LowRegularity.Time.lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal) :=
  DifferentialGeometry.Analysis.cont_extend_pair
    (ccToHsLin_dense (I := I) (M := M) g 2 (by positivity))
    (LowRegularity.Time.firstOrderActionSecondToFirstOrderOnDenseCore (I := I) (M := M) g hρ hδ0 hδ_le hreal)
    (fun U => (LowRegularity.Time.lowCoreActionCoefficients (I := I) (M := M) g hρ hδ0 hδ_le hreal U).firstOrderActionSecondToFirstOrder
      (I := I) (M := M))
    (LowRegularity.Time.firstOrderActionSecondToFirstOrderOnDenseCore_apply (I := I) (M := M)
      g hρ hδ0 hδ_le hreal)
    hpair

end A1

noncomputable def lowerScaleNonlinearityWithFirstOrderOperator
    (g : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (FLo : Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →
      (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (2 : ℝ) →L[ℝ]
        Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)))
    (u : Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (3 : ℝ)) :
    Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (1 : ℝ) :=
  LowRegularity.Solution.lowerScaleForce (I := I) (M := M) g +
    LowRegularity.Time.lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ hδ0 hδ_le hreal
      (Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
        (show (2 : ℝ) ≤ (3 : ℝ) by norm_num) u)
      (LowRegularity.Time.lowRadialH3 (I := I) (M := M) g ρ u) +
    FLo u
      (LowRegularity.Time.lowRadialHs (I := I) (M := M) g ρ
        (Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (2 : ℝ) ≤ (3 : ℝ) by norm_num) u))

theorem lowerScaleN_cont
    (g : SmoothRiemannianMetric I M) {ρ δ : ℝ} (hρ : 0 < ρ)
    (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (hA2 : Continuous (LowRegularity.Time.lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal))
    (hA1 : Continuous (LowRegularity.Time.lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal)) :
    Continuous (LowRegularity.Solution.lowerScaleN (I := I) (M := M) g hρ.le hδ0 hδ_le hreal) := by
  have hincl : Continuous fun u : Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) =>
      Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
        (show (2 : ℝ) ≤ (3 : ℝ) by norm_num) u :=
    (Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
      (show (2 : ℝ) ≤ (3 : ℝ) by norm_num)).continuous
  have h2 : Continuous fun u : Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) =>
      LowRegularity.Time.lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal
        (Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (2 : ℝ) ≤ (3 : ℝ) by norm_num) u)
        (LowRegularity.Time.lowRadialH3 (I := I) (M := M) g ρ u) :=
    isBoundedBilinearMap_apply.continuous.comp
      ((hA2.comp hincl).prodMk (LowRegularity.Time.lowRadialH3_cont (I := I) (M := M) g hρ))
  have h1 : Continuous fun u : Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) =>
      LowRegularity.Time.lowerScaleFirstOrderActionSecondToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal u
        (LowRegularity.Time.lowRadialHs (I := I) (M := M) g ρ
          (Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (2 : ℝ) ≤ (3 : ℝ) by norm_num) u)) :=
    isBoundedBilinearMap_apply.continuous.comp
      (hA1.prodMk
        ((LowRegularity.Time.lowRadialHs_cont (I := I) (M := M) g hρ.le).comp hincl))
  exact (continuous_const.add h2).add h1

theorem lowerScaleNonlinearityWithFirstOrderOperator_continuous
    (g : SmoothRiemannianMetric I M) {ρ δ : ℝ} (hρ : 0 < ρ)
    (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (FLo : Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) →
      (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (2 : ℝ) →L[ℝ]
        Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)))
    (hA2 : Continuous (LowRegularity.Time.lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M)
      g hρ.le hδ0 hδ_le hreal))
    (hFLo : Continuous FLo) :
    Continuous (lowerScaleNonlinearityWithFirstOrderOperator (I := I) (M := M)
      g hρ.le hδ0 hδ_le hreal FLo) := by
  have hincl : Continuous fun u : Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) =>
      Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
        (show (2 : ℝ) ≤ (3 : ℝ) by norm_num) u :=
    (Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
      (show (2 : ℝ) ≤ (3 : ℝ) by norm_num)).continuous
  have h2 : Continuous fun u : Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) =>
      LowRegularity.Time.lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g hρ.le hδ0 hδ_le hreal
        (Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
          (show (2 : ℝ) ≤ (3 : ℝ) by norm_num) u)
        (LowRegularity.Time.lowRadialH3 (I := I) (M := M) g ρ u) :=
    isBoundedBilinearMap_apply.continuous.comp
      ((hA2.comp hincl).prodMk (LowRegularity.Time.lowRadialH3_cont (I := I) (M := M) g hρ))
  have h1 : Continuous fun u : Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (3 : ℝ) =>
      FLo u
        (LowRegularity.Time.lowRadialHs (I := I) (M := M) g ρ
          (Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
            (show (2 : ℝ) ≤ (3 : ℝ) by norm_num) u)) :=
    isBoundedBilinearMap_apply.continuous.comp
      (hFLo.prodMk ((LowRegularity.Time.lowRadialHs_cont (I := I) (M := M) g hρ.le).comp hincl))
  exact (continuous_const.add h2).add h1

theorem deTurckRemainderOnLowerState_affine
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {R ρ δ : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hRρ : R ≤ ρ)
    (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3) (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ S) δ)
    (hreal' : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g₀
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ S) δ)
    (hNcont : Continuous (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hR hδ hreal))
    (hcore : Continuous (Analysis.Spectral.deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g₀ hδ hreal))
    (hA2cont : Continuous
      (LowRegularity.Time.lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g₀ hρ.le hδ0 hδ_le hreal'))
    (hA2core : ∀ S : SmoothCcTensor g₀ 0 2,
      LowRegularity.Time.lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g₀ hρ.le hδ0 hδ_le hreal'
          (ccToHsLin (I := I) (M := M) g₀ 2 (2 : ℝ) S) =
        (Background.FirstOrder.combinedLowerScaleActionCoefficients (I := I) (M := M) g₀ hρ.le hδ0 hδ_le hreal' S).secondOrderActionThirdToFirstOrder
          (I := I) (M := M))
    (FLo : Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (3 : ℝ) →
      (Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (2 : ℝ) →L[ℝ]
        Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (1 : ℝ)))
    (hFLo : Continuous FLo)
    (hFcore : ∀ S : SmoothCcTensor g₀ 0 2,
      FLo (ccToHsLin (I := I) (M := M) g₀ 2 (3 : ℝ) S) =
        (radialLowerScaleActionCoefficients (I := I) (M := M)
            g₀ hρ.le hδ0 hδ_le hreal' S).firstOrderActionSecondToFirstOrder (I := I) (M := M) +
          (Background.FirstOrder.firstOrderCoreActionCoefficients (I := I) (M := M)
            g₀ hρ.le hδ0 hδ_le hreal' S).firstOrderActionSecondToFirstOrder (I := I) (M := M))
    (w : lowerState (I := I) (M := M) g₀ 1 R) :
    Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g₀ 0 2
        (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)
        (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hR hδ hreal w) =
      lowerScaleNonlinearityWithFirstOrderOperator (I := I) (M := M) g₀ hρ.le hδ0 hδ_le hreal' FLo
        (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g₀ 0 2
          (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num) w.1) := by
  classical
  have hzeroNorm : ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ)
      (0 : SmoothCcTensor g₀ 0 2)‖ ≤ ρ := by
    rw [show ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ)
        (0 : SmoothCcTensor g₀ 0 2) = 0 by
      simpa only [ccToHsLin_apply] using
        map_zero (ccToHsLin (I := I) (M := M) g₀ 2 (2 : ℝ))]
    simpa only [norm_zero] using hρ.le
  have hΦcont : Continuous fun v : lowerState (I := I) (M := M) g₀ 1 R =>
      Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g₀ 0 2
        (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)
        (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hR hδ hreal v) :=
    (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g₀ 0 2
      (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)).continuous.comp hNcont
  have hΨcont : Continuous fun v : lowerState (I := I) (M := M) g₀ 1 R =>
      lowerScaleNonlinearityWithFirstOrderOperator (I := I) (M := M) g₀ hρ.le hδ0 hδ_le hreal' FLo
        (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g₀ 0 2
          (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num) v.1) :=
    (lowerScaleNonlinearityWithFirstOrderOperator_continuous (I := I) (M := M) g₀ hρ hδ0 hδ_le hreal'
        FLo hA2cont hFLo).comp
      ((Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g₀ 0 2
        (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num)).continuous.comp
          continuous_subtype_val)
  have hclosed : IsClosed {v : lowerState (I := I) (M := M) g₀ 1 R |
      Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g₀ 0 2
          (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)
          (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hR hδ hreal v) =
        lowerScaleNonlinearityWithFirstOrderOperator (I := I) (M := M) g₀ hρ.le hδ0 hδ_le hreal' FLo
          (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g₀ 0 2
            (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num) v.1)} :=
    isClosed_eq hΦcont hΨcont
  have hsub : Analysis.Spectral.smoothCore (I := I) (M := M) g₀ R ⊆
      {v : lowerState (I := I) (M := M) g₀ 1 R |
        Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g₀ 0 2
            (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)
            (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hR hδ hreal v) =
          lowerScaleNonlinearityWithFirstOrderOperator (I := I) (M := M) g₀ hρ.le hδ0 hδ_le hreal' FLo
            (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g₀ 0 2
              (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num) v.1)} := by
    intro v hv
    obtain ⟨S, hS⟩ := hv
    have hball : ‖Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀)
        (r := 0) (s := 2)
        (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
        (smoothCcToTensorHs (I := I) (M := M) g₀
          (((1 : ℕ) : ℝ) + 2) S)‖ ≤ R := by
      rw [hS]
      exact v.2
    have hnorm : ‖smoothCcToTensorHs (I := I) (M := M) g₀
        (((1 : ℕ) : ℝ) + 1) S‖ ≤ R := by
      rwa [tensorHsInclusion_smoothCcToTensorHs] at hball
    have hnorm2 : ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) S‖ ≤ R := by
      rw [← smoothCcToTensorHs_eq_ccToHs,
        ← norm_smoothCc_congr (I := I) (M := M) g₀
          (show ((1 : ℕ) : ℝ) + 1 = (2 : ℝ) by norm_num) S]
      exact hnorm
    have hsymm2 : ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ)
        (ccTensor02Symm (I := I) (M := M) g₀ S)‖ ≤ ρ := by
      refine le_trans ?_ (le_trans hnorm2 hRρ)
      rw [← smoothCcToTensorHs_eq_ccToHs, ← smoothCcToTensorHs_eq_ccToHs]
      exact norm_smoothCcToTensorHs_ccTensor02Symm_le (I := I) (M := M) g₀ (2 : ℝ) S
    have hrad : LowRegularity.Time.lowRadial (I := I) (M := M) g₀ ρ S =
        ccTensor02Symm (I := I) (M := M) g₀ S :=
      LowRegularity.Time.lowRadial_eq_self (I := I) (M := M) g₀ S hsymm2
    have hveq : v = ⟨smoothCcToTensorHs (I := I) (M := M) g₀
        (((1 : ℕ) : ℝ) + 2) S, hball⟩ := Subtype.ext hS.symm
    set F := Background.FirstOrder.combinedLowerScaleActionCoefficients (I := I) (M := M) g₀ hρ.le hδ0 hδ_le hreal' S with hF
    set S' := LowRegularity.Time.lowRadial (I := I) (M := M) g₀ ρ S with hS'
    have hsmoothN :
        deTurckSmoothRemainderTensorHs (I := I) (M := M) g₀ g₀ 1
            (ccTensor02Symm (I := I) (M := M) g₀ S) hδ
            (hreal _ (symm_h2_of_state (I := I) (M := M) g₀ S hball)) =
          smoothCcToTensorHs (I := I) (M := M) g₀ ((1 : ℕ) : ℝ)
            (deTurckSmoothRemainder (I := I) g₀ g₀
              (ccTensor02Symm (I := I) (M := M) g₀ S) hδ
              (hreal _ (symm_h2_of_state (I := I) (M := M) g₀ S hball))) := by
      exact DifferentialGeometry.Analysis.Spectral.deTurckSmoothN_eq_smoothCcToTensorHs (I := I) (M := M) g₀ g₀ 1
        (ccTensor02Symm (I := I) (M := M) g₀ S) hδ
        (hreal _ (symm_h2_of_state (I := I) (M := M) g₀ S hball))
    have hLHS : Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g₀ 0 2
          (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)
          (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hR hδ hreal v) =
        ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
          (deTurckSmoothRemainder (I := I) g₀ g₀
            (ccTensor02Symm (I := I) (M := M) g₀ S) hδ
            (hreal _ (symm_h2_of_state (I := I) (M := M) g₀ S hball))) := by
      rw [hveq,
        deTurckRemainderOnLowerState_on_smooth (I := I) (M := M) g₀ g₀ hR hδ hreal hcore S hball,
        hsmoothN, tensorHsCongr_smoothCc,
        smoothCcToTensorHs_eq_ccToHs]
    have hu : Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g₀ 0 2
          (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num)
          (v.1 : Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (((1 : ℕ) : ℝ) + 2)) =
        ccToHsLin (I := I) (M := M) g₀ 2 (3 : ℝ) S := by
      rw [hveq, tensorHsCongr_smoothCc, ccToHsLin_apply,
        smoothCcToTensorHs_eq_ccToHs]
    have hsplit :
        deTurckSmoothRemainder (I := I) g₀ g₀ S' hδ
              (hreal' _ (LowRegularity.Time.lowRadial_norm (I := I) (M := M) g₀ hρ.le S)) -
            deTurckSmoothRemainder (I := I) g₀ g₀
              (0 : SmoothCcTensor g₀ 0 2) hδ (hreal' _ hzeroNorm) =
          F.secondOrderAction (I := I) (M := M) S' + F.firstOrderAction (I := I) (M := M) S' :=
      Background.FirstOrder.deTurckSmoothRemainder_sub_eq_combined_actions (I := I) (M := M) g₀ hρ.le hδ0 hδ_le hreal' S
    have e1 : Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
          (show (2 : ℝ) ≤ (3 : ℝ) by norm_num)
          (ccToHsLin (I := I) (M := M) g₀ 2 (3 : ℝ) S) =
        ccToHsLin (I := I) (M := M) g₀ 2 (2 : ℝ) S := by
      rw [ccToHsLin_apply, ccToHsLin_apply]
      exact tensorHsInclusion_ccTensorToHs (I := I) (M := M) g₀ 2 _ S
    have e6 : F.secondOrderActionThirdToFirstOrder (I := I) (M := M)
          (ccToHsLin (I := I) (M := M) g₀ 2 (3 : ℝ) S') =
        ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
          (F.secondOrderAction (I := I) (M := M) S') := by
      rw [ccToHsLin_apply]
      exact LowRegularity.Action.secondOrderActionThirdToFirstOrder_ccTensorToHs (I := I) (M := M) hDim g₀ F S'
    have e7 : FLo (ccToHsLin (I := I) (M := M) g₀ 2 (3 : ℝ) S)
          (ccToHsLin (I := I) (M := M) g₀ 2 (2 : ℝ) S') =
        ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
          (F.firstOrderAction (I := I) (M := M) S') := by
      rw [hFcore S, ccToHsLin_apply]
      simpa only [F] using
        (Background.FirstOrder.combinedLowerScaleActionCoefficients_firstOrderActionSecondToFirstOrder (I := I) (M := M) hDim g₀
          hρ.le hδ0 hδ_le hreal' S S')
    have hRHS : lowerScaleNonlinearityWithFirstOrderOperator (I := I) (M := M)
          g₀ hρ.le hδ0 hδ_le hreal' FLo
          (ccToHsLin (I := I) (M := M) g₀ 2 (3 : ℝ) S) =
        ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
          (deTurckSmoothRemainder (I := I) g₀ g₀
            (ccTensor02Symm (I := I) (M := M) g₀ S) hδ
            (hreal _ (symm_h2_of_state (I := I) (M := M) g₀ S hball))) := by
      rw [show lowerScaleNonlinearityWithFirstOrderOperator (I := I) (M := M)
            g₀ hρ.le hδ0 hδ_le hreal' FLo
            (ccToHsLin (I := I) (M := M) g₀ 2 (3 : ℝ) S) =
          LowRegularity.Solution.lowerScaleForce (I := I) (M := M) g₀ +
            LowRegularity.Time.lowerScaleSecondOrderActionThirdToFirstOrder (I := I) (M := M) g₀ hρ.le hδ0 hδ_le hreal'
              (Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                (show (2 : ℝ) ≤ (3 : ℝ) by norm_num)
                (ccToHsLin (I := I) (M := M) g₀ 2 (3 : ℝ) S))
              (LowRegularity.Time.lowRadialH3 (I := I) (M := M) g₀ ρ
                (ccToHsLin (I := I) (M := M) g₀ 2 (3 : ℝ) S)) +
            FLo (ccToHsLin (I := I) (M := M) g₀ 2 (3 : ℝ) S)
              (LowRegularity.Time.lowRadialHs (I := I) (M := M) g₀ ρ
                (Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀)
                  (r := 0) (s := 2)
                  (show (2 : ℝ) ≤ (3 : ℝ) by norm_num)
                  (ccToHsLin (I := I) (M := M) g₀ 2 (3 : ℝ) S))) from rfl,
        e1,
        LowRegularity.Time.lowRadialH3_apply_ccToHsLin (I := I) (M := M) g₀ hρ S,
        LowRegularity.Time.lowRadialHs_apply_ccToHsLin (I := I) (M := M) g₀ hρ.le S,
        hA2core S, ← hF, ← hS', e6, e7,
        LowRegularity.Solution.lowerScaleForce_eq_ccTensorToHs (I := I) (M := M) g₀,
        ← ccTensorToHs_add, ← ccTensorToHs_add]
      refine congrArg (ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)) ?_
      have hz0 := DifferentialGeometry.Analysis.Spectral.deTurckSmoothRemainder_zero (I := I) (M := M) g₀ g₀
        (show (0 : ℝ) < 1 by norm_num)
        (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.gFibreOpBound_ccTensorBilinSymm_zero (I := I) (M := M) g₀)
      have hz1 := DifferentialGeometry.Analysis.Spectral.deTurckSmoothRemainder_zero (I := I) (M := M) g₀ g₀ hδ
        (hreal' (0 : SmoothCcTensor g₀ 0 2) hzeroNorm)
      have hrem : deTurckSmoothRemainder (I := I) g₀ g₀ S' hδ
            (hreal' _ (LowRegularity.Time.lowRadial_norm (I := I) (M := M) g₀ hρ.le S)) =
          deTurckSmoothRemainder (I := I) g₀ g₀
            (ccTensor02Symm (I := I) (M := M) g₀ S) hδ
            (hreal _ (symm_h2_of_state (I := I) (M := M) g₀ S hball)) :=
        deTurckSmoothRem_congr (I := I) (M := M) g₀ g₀ hrad hδ _ _
      rw [← hrem, add_assoc, ← hsplit, hz0, ← hz1]
      abel
    rw [Set.mem_ofPred_eq, hLHS, hu, hRHS]
  have hclos : closure (Analysis.Spectral.smoothCore (I := I) (M := M) g₀ R) ⊆
      {v : lowerState (I := I) (M := M) g₀ 1 R |
        Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g₀ 0 2
            (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)
            (deTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hR hδ hreal v) =
          lowerScaleNonlinearityWithFirstOrderOperator (I := I) (M := M) g₀ hρ.le hδ0 hδ_le hreal' FLo
            (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g₀ 0 2
              (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num) v.1)} :=
    hclosed.closure_subset_iff.mpr hsub
  have hw : w ∈ closure (Analysis.Spectral.smoothCore (I := I) (M := M) g₀ R) := by
    rw [(Analysis.Spectral.smoothCore_dense (I := I) (M := M) g₀ hR).closure_eq]
    trivial
  exact hclos hw

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Lifting

end
