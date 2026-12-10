module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Lifting.Affine

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.UniformPathBounds

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Background.Lifting

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference
open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet (ccTensorToHs ccTensorToHs_add ccTensorToHs_coeff)
open DifferentialGeometry.Analysis.Spectral (ccToHsLin ccToHsLin_apply deTurckSmoothN deTurckSmoothRemainder deTurckSmoothRemainderTensorHs norm_smoothCc_congr norm_smoothCcToTensorHs_ccTensor02Symm_le smoothCcToTensorHs smoothCcToTensorHs_eq_ccToHs tensorHsCongr_smoothCc tensorHsInclusion_ccTensorToHs tensorHsInclusion_smoothCcToTensorHs)
open DifferentialGeometry.Analysis.Parabolic (lowerState)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

noncomputable abbrev backgroundMetricH2ToMetricH1 (g : SmoothRiemannianMetric I M) :
    DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g →L[ℝ] DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g :=
  Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
    (by norm_num)

noncomputable abbrev metricThirdOrderSobolevToMetricH2 (g : SmoothRiemannianMetric I M) :
    DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g →L[ℝ] DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g :=
  Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := 0) (s := 2)
    (by norm_num)

noncomputable def lowerScaleForceBackground
    (g gB : SmoothRiemannianMetric I M) : DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g :=
  backgroundMetricH2ToMetricH1 (I := I) (M := M) g
    (Analysis.Spectral.Intrinsic.DeTurck.Remainder.zeroStateDeTurckRemainderH2 (I := I) (M := M) g gB)

omit [BoundarylessManifold I M] in
theorem lowerScaleForceBackground_eq_ccTensorToHs
    (g gB : SmoothRiemannianMetric I M) :
    lowerScaleForceBackground (I := I) (M := M) g gB =
      ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
        (deTurckSmoothRemainder (I := I) g gB
          (0 : SmoothCcTensor g 0 2) (by norm_num)
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.gFibreOpBound_ccTensorBilinSymm_zero (I := I) (M := M) g)) := by
  apply Analysis.Spectral.Tensor.SobolevScale.TensorHs.ext
  funext i
  simp only [lowerScaleForceBackground, backgroundMetricH2ToMetricH1, Analysis.Spectral.Intrinsic.DeTurck.Remainder.zeroStateDeTurckRemainderH2,
    Analysis.Spectral.Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, ccTensorToHs_coeff]

noncomputable def lowerScaleNBackground
    (g gB : SmoothRiemannianMetric I M)
    {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (u : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g) :
    DifferentialGeometry.Analysis.Spectral.metricH1 (I := I) (M := M) g :=
  lowerScaleForceBackground (I := I) (M := M) g gB +
    Background.Time.lowerScaleSecondOrderActionThirdToFirstOrderBackground (I := I) (M := M) g gB hρ hδ0 hδ_le hreal
      (metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g u)
      (LowRegularity.Time.lowRadialH3 (I := I) (M := M) g ρ u) +
    Background.Time.lowerScaleFirstOrderActionSecondToFirstOrderBackground (I := I) (M := M) g gB hρ hδ0 hδ_le hreal u
      (LowRegularity.Time.lowRadialHs (I := I) (M := M) g ρ
        (metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g u))

theorem lowerScaleNBackground_cont
    (g gB : SmoothRiemannianMetric I M) {ρ δ : ℝ} (hρ : 0 < ρ)
    (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (hA2 : Continuous
      (Background.Time.lowerScaleSecondOrderActionThirdToFirstOrderBackground (I := I) (M := M) g gB hρ.le hδ0 hδ_le hreal))
    (hA1 : Continuous
      (Background.Time.lowerScaleFirstOrderActionSecondToFirstOrderBackground (I := I) (M := M) g gB hρ.le hδ0 hδ_le hreal)) :
    Continuous
      (lowerScaleNBackground (I := I) (M := M) g gB hρ.le hδ0 hδ_le hreal) := by
  have hincl : Continuous fun u : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g =>
      metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g u :=
    (metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g).continuous
  have h2 : Continuous fun u : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g =>
      Background.Time.lowerScaleSecondOrderActionThirdToFirstOrderBackground (I := I) (M := M) g gB hρ.le hδ0 hδ_le hreal
        (metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g u)
        (LowRegularity.Time.lowRadialH3 (I := I) (M := M) g ρ u) :=
    isBoundedBilinearMap_apply.continuous.comp
      ((hA2.comp hincl).prodMk (LowRegularity.Time.lowRadialH3_cont (I := I) (M := M) g hρ))
  have h1 : Continuous fun u : DifferentialGeometry.Analysis.Spectral.metricThirdOrderSobolev (I := I) (M := M) g =>
      Background.Time.lowerScaleFirstOrderActionSecondToFirstOrderBackground (I := I) (M := M) g gB hρ.le hδ0 hδ_le hreal u
        (LowRegularity.Time.lowRadialHs (I := I) (M := M) g ρ
          (metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g u)) :=
    isBoundedBilinearMap_apply.continuous.comp
      (hA1.prodMk
        ((LowRegularity.Time.lowRadialHs_cont (I := I) (M := M) g hρ.le).comp hincl))
  exact (continuous_const.add h2).add h1

theorem deTurckRemainderOnLowerState_affine_background
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) {R ρ δ : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hRρ : R ≤ ρ)
    (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ 1 / 3) (hδ : δ < 1)
    (hreal : ∀ S : SmoothCcTensor g 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g (((1 : ℕ) : ℝ) + 1) S‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (hreal' : ∀ S : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ ρ →
        gFibreOpBound (I := I) (M := M) g
          (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S) δ)
    (hNcont : Continuous
      (deTurckRemainderOnLowerState (I := I) (M := M) g gB hR hδ hreal))
    (hcore : Continuous (Analysis.Spectral.deTurckRemainderOnSmoothCore (I := I) (M := M) g gB hδ hreal))
    (hA2cont : Continuous
      (Background.Time.lowerScaleSecondOrderActionThirdToFirstOrderBackground (I := I) (M := M) g gB hρ.le hδ0 hδ_le hreal'))
    (hA2core : ∀ S : SmoothCcTensor g 0 2,
      Background.Time.lowerScaleSecondOrderActionThirdToFirstOrderBackground (I := I) (M := M) g gB hρ.le hδ0 hδ_le hreal'
          (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) S) =
        (Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
          g gB hρ.le hδ0 hδ_le hreal' S).secondOrderActionThirdToFirstOrder (I := I) (M := M))
    (hA1pair : Background.Time.BackgroundFirstOrderActionCorePair (I := I) (M := M)
      g gB hρ.le hδ0 hδ_le hreal')
    (w : lowerState (I := I) (M := M) g 1 R) :
    Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
        (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)
        (deTurckRemainderOnLowerState (I := I) (M := M) g gB hR hδ hreal w) =
      lowerScaleNBackground (I := I) (M := M)
        g gB hρ.le hδ0 hδ_le hreal'
        (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
          (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num) w.1) := by
  classical
  have hzeroNorm : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
      (0 : SmoothCcTensor g 0 2)‖ ≤ ρ := by
    rw [show ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (0 : SmoothCcTensor g 0 2) = 0 by
      simpa only [ccToHsLin_apply] using
        map_zero (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ))]
    simpa only [norm_zero] using hρ.le
  have hΦcont : Continuous fun v : lowerState (I := I) (M := M) g 1 R =>
      Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
        (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)
        (deTurckRemainderOnLowerState (I := I) (M := M) g gB hR hδ hreal v) :=
    (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
      (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)).continuous.comp hNcont
  have hΨcont : Continuous fun v : lowerState (I := I) (M := M) g 1 R =>
      lowerScaleNBackground (I := I) (M := M) g gB hρ.le hδ0 hδ_le hreal'
        (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
          (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num) v.1) :=
    (lowerScaleNBackground_cont (I := I) (M := M) g gB hρ hδ0 hδ_le hreal'
        hA2cont (Background.Time.lowerScaleFirstOrderActionSecondToFirstOrderBackground_continuous (I := I) (M := M) g gB hA1pair)).comp
      ((Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
        (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num)).continuous.comp
          continuous_subtype_val)
  have hclosed : IsClosed {v : lowerState (I := I) (M := M) g 1 R |
      Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
          (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)
          (deTurckRemainderOnLowerState (I := I) (M := M) g gB hR hδ hreal v) =
        lowerScaleNBackground (I := I) (M := M) g gB hρ.le hδ0 hδ_le hreal'
          (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
            (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num) v.1)} :=
    isClosed_eq hΦcont hΨcont
  have hsub : Analysis.Spectral.smoothCore (I := I) (M := M) g R ⊆
      {v : lowerState (I := I) (M := M) g 1 R |
        Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
            (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)
            (deTurckRemainderOnLowerState (I := I) (M := M) g gB hR hδ hreal v) =
          lowerScaleNBackground (I := I) (M := M) g gB hρ.le hδ0 hδ_le hreal'
            (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
              (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num) v.1)} := by
    intro v hv
    obtain ⟨S, hS⟩ := hv
    have hball : ‖Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g)
        (r := 0) (s := 2)
        (show ((1 : ℕ) : ℝ) + 1 ≤ ((1 : ℕ) : ℝ) + 2 by linarith)
        (smoothCcToTensorHs (I := I) (M := M) g
          (((1 : ℕ) : ℝ) + 2) S)‖ ≤ R := by
      rw [hS]
      exact v.2
    have hnorm : ‖smoothCcToTensorHs (I := I) (M := M) g
        (((1 : ℕ) : ℝ) + 1) S‖ ≤ R := by
      rwa [tensorHsInclusion_smoothCcToTensorHs] at hball
    have hnorm2 : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S‖ ≤ R := by
      rw [← smoothCcToTensorHs_eq_ccToHs,
        ← norm_smoothCc_congr (I := I) (M := M) g
          (show ((1 : ℕ) : ℝ) + 1 = (2 : ℝ) by norm_num) S]
      exact hnorm
    have hsymm2 : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (ccTensor02Symm (I := I) (M := M) g S)‖ ≤ ρ := by
      refine le_trans ?_ (le_trans hnorm2 hRρ)
      rw [← smoothCcToTensorHs_eq_ccToHs, ← smoothCcToTensorHs_eq_ccToHs]
      exact norm_smoothCcToTensorHs_ccTensor02Symm_le (I := I) (M := M) g (2 : ℝ) S
    have hrad : LowRegularity.Time.lowRadial (I := I) (M := M) g ρ S =
        ccTensor02Symm (I := I) (M := M) g S :=
      LowRegularity.Time.lowRadial_eq_self (I := I) (M := M) g S hsymm2
    have hveq : v = ⟨smoothCcToTensorHs (I := I) (M := M) g
        (((1 : ℕ) : ℝ) + 2) S, hball⟩ := Subtype.ext hS.symm
    set A := Background.Time.lowCoreActionCoefficientsBackground (I := I) (M := M)
      g gB hρ.le hδ0 hδ_le hreal' S with hA
    set S' := LowRegularity.Time.lowRadial (I := I) (M := M) g ρ S with hS'
    have hsmoothN :
        deTurckSmoothRemainderTensorHs (I := I) (M := M) g gB 1
            (ccTensor02Symm (I := I) (M := M) g S) hδ
            (hreal _ (symm_h2_of_state (I := I) (M := M) g S hball)) =
          smoothCcToTensorHs (I := I) (M := M) g ((1 : ℕ) : ℝ)
            (deTurckSmoothRemainder (I := I) g gB
              (ccTensor02Symm (I := I) (M := M) g S) hδ
              (hreal _ (symm_h2_of_state (I := I) (M := M) g S hball))) := by
      exact DifferentialGeometry.Analysis.Spectral.deTurckSmoothN_eq_smoothCcToTensorHs (I := I) (M := M) g gB 1
        (ccTensor02Symm (I := I) (M := M) g S) hδ
        (hreal _ (symm_h2_of_state (I := I) (M := M) g S hball))
    have hLHS : Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
          (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)
          (deTurckRemainderOnLowerState (I := I) (M := M) g gB hR hδ hreal v) =
        ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
          (deTurckSmoothRemainder (I := I) g gB
            (ccTensor02Symm (I := I) (M := M) g S) hδ
            (hreal _ (symm_h2_of_state (I := I) (M := M) g S hball))) := by
      rw [hveq,
        deTurckRemainderOnLowerState_on_smooth (I := I) (M := M) g gB hR hδ hreal hcore S hball,
        hsmoothN, tensorHsCongr_smoothCc, smoothCcToTensorHs_eq_ccToHs]
    have hu : Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
          (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num)
          (v.1 : Analysis.Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (((1 : ℕ) : ℝ) + 2)) =
        ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S := by
      rw [hveq, tensorHsCongr_smoothCc, ccToHsLin_apply, smoothCcToTensorHs_eq_ccToHs]
    have hsplit :
        deTurckSmoothRemainder (I := I) g gB S' hδ
              (hreal' _ (LowRegularity.Time.lowRadial_norm (I := I) (M := M) g hρ.le S)) -
            deTurckSmoothRemainder (I := I) g gB
              (0 : SmoothCcTensor g 0 2) hδ (hreal' _ hzeroNorm) =
          A.secondOrderAction (I := I) (M := M) S' + A.firstOrderAction (I := I) (M := M) S' := by
      simpa only [A, S'] using
        Background.Time.lowCoreBackground_split (I := I) (M := M)
          g gB hρ.le hδ0 hδ_le hreal' S
    have e1 : metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
          (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S) =
        ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) S := by
      rw [ccToHsLin_apply, ccToHsLin_apply]
      exact tensorHsInclusion_ccTensorToHs (I := I) (M := M) g 2 _ S
    have e6 : A.secondOrderActionThirdToFirstOrder (I := I) (M := M)
          (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S') =
        ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
          (A.secondOrderAction (I := I) (M := M) S') := by
      rw [ccToHsLin_apply]
      exact LowRegularity.Action.secondOrderActionThirdToFirstOrder_ccTensorToHs (I := I) (M := M) hDim g A S'
    have e7 : A.firstOrderActionSecondToFirstOrder (I := I) (M := M)
          (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) S') =
        ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
          (A.firstOrderAction (I := I) (M := M) S') := by
      rw [ccToHsLin_apply]
      exact LowRegularity.Action.firstOrderActionSecondToFirstOrder_apply_ccTensorToHs (I := I) (M := M) hDim g A S'
    have hRHS : lowerScaleNBackground (I := I) (M := M)
          g gB hρ.le hδ0 hδ_le hreal'
          (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S) =
        ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
          (deTurckSmoothRemainder (I := I) g gB
            (ccTensor02Symm (I := I) (M := M) g S) hδ
            (hreal _ (symm_h2_of_state (I := I) (M := M) g S hball))) := by
      rw [show lowerScaleNBackground (I := I) (M := M)
            g gB hρ.le hδ0 hδ_le hreal'
            (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S) =
          lowerScaleForceBackground (I := I) (M := M) g gB +
            Background.Time.lowerScaleSecondOrderActionThirdToFirstOrderBackground (I := I) (M := M)
              g gB hρ.le hδ0 hδ_le hreal'
              (metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
                (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S))
              (LowRegularity.Time.lowRadialH3 (I := I) (M := M) g ρ
                (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S)) +
            Background.Time.lowerScaleFirstOrderActionSecondToFirstOrderBackground (I := I) (M := M)
              g gB hρ.le hδ0 hδ_le hreal'
              (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S)
              (LowRegularity.Time.lowRadialHs (I := I) (M := M) g ρ
                (metricThirdOrderSobolevToMetricH2 (I := I) (M := M) g
                  (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) S))) from rfl,
        e1,
        LowRegularity.Time.lowRadialH3_apply_ccToHsLin (I := I) (M := M) g hρ S,
        LowRegularity.Time.lowRadialHs_apply_ccToHsLin (I := I) (M := M) g hρ.le S,
        hA2core S, Background.Time.lowerScaleFirstOrderActionSecondToFirstOrderBackground_apply_ccToHsLin (I := I) (M := M) g gB hA1pair S,
        ← hA, ← hS', e6, e7,
        lowerScaleForceBackground_eq_ccTensorToHs (I := I) (M := M) g gB,
        ← ccTensorToHs_add, ← ccTensorToHs_add]
      refine congrArg (ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)) ?_
      have hz0 := DifferentialGeometry.Analysis.Spectral.deTurckSmoothRemainder_zero (I := I) (M := M) g gB
        (show (0 : ℝ) < 1 by norm_num)
        (Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.gFibreOpBound_ccTensorBilinSymm_zero (I := I) (M := M) g)
      have hz1 := DifferentialGeometry.Analysis.Spectral.deTurckSmoothRemainder_zero (I := I) (M := M) g gB hδ
        (hreal' (0 : SmoothCcTensor g 0 2) hzeroNorm)
      have hrem : deTurckSmoothRemainder (I := I) g gB S' hδ
            (hreal' _ (LowRegularity.Time.lowRadial_norm (I := I) (M := M) g hρ.le S)) =
          deTurckSmoothRemainder (I := I) g gB
            (ccTensor02Symm (I := I) (M := M) g S) hδ
            (hreal _ (symm_h2_of_state (I := I) (M := M) g S hball)) :=
        LowRegularity.Lifting.deTurckSmoothRem_congr (I := I) (M := M) g gB hrad hδ _ _
      rw [← hrem, add_assoc, ← hsplit, hz0, ← hz1]
      abel
    rw [Set.mem_ofPred_eq, hLHS, hu, hRHS]
  have hclos : closure (Analysis.Spectral.smoothCore (I := I) (M := M) g R) ⊆
      {v : lowerState (I := I) (M := M) g 1 R |
        Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
            (show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num)
            (deTurckRemainderOnLowerState (I := I) (M := M) g gB hR hδ hreal v) =
          lowerScaleNBackground (I := I) (M := M) g gB hρ.le hδ0 hδ_le hreal'
            (Analysis.Spectral.Tensor.SobolevScale.Basic.tensorHsCongr (I := I) (M := M) g 0 2
              (show ((1 : ℕ) : ℝ) + 2 = (3 : ℝ) by norm_num) v.1)} :=
    hclosed.closure_subset_iff.mpr hsub
  have hw : w ∈ closure (Analysis.Spectral.smoothCore (I := I) (M := M) g R) := by
    rw [(Analysis.Spectral.smoothCore_dense (I := I) (M := M) g hR).closure_eq]
    trivial
  exact hclos hw

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Background.Lifting

end
