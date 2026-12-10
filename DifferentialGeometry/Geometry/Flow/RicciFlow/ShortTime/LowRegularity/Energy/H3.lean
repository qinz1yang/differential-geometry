module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Galerkin.ForcingTerms
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.TameBound
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ZeroPerturbation

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Energy

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)

open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

theorem galerkinRepresentation_iteratedCovGrad_sum_le (g₀ : SmoothRiemannianMetric I M) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {R : ℝ}, 0 ≤ R →
        ∀ (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
          (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ),
          ∑ j ∈ Finset.range (n + 1),
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
                (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀
                  (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R F c))‖ ≤
            C * Real.sqrt (∑ i ∈ F,
              Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) * (c i) ^ 2) := by
  obtain ⟨C, hC, hjet⟩ :=
    exists_iteratedCovGrad_sum_le_smoothCcToTensorHs (I := I) (M := M) g₀ n
  refine ⟨C, hC, ?_⟩
  intro R hR F c
  set θ : ℝ := min 1 (R / ‖Intrinsic.HeatSemigroup.Galerkin.galerkinLowView (I := I) (M := M) g₀ 1
    (finiteEigenComboHs (I := I) (M := M) g₀ F c (((1 : ℕ) : ℝ) + 2))‖) with hθdef
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθ0 : 0 ≤ θ := le_min zero_le_one (div_nonneg hR (norm_nonneg _))
  have hrep : Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀
      (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R F c) =
        θ • Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀
          (finiteEigenCombo (I := I) (M := M) g₀ F c) := by
    rw [Galerkin.galerkinCoreRep]
    change Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀
        (min 1 (R / ‖Intrinsic.HeatSemigroup.Galerkin.galerkinLowView (I := I) (M := M) g₀ 1
          (finiteEigenComboHs (I := I) (M := M) g₀ F c
            (((1 : ℕ) : ℝ) + 2))‖) •
          finiteEigenCombo (I := I) (M := M) g₀ F c) =
      θ • Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀
        (finiteEigenCombo (I := I) (M := M) g₀ F c)
    rw [Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_smul, ← hθdef]
  have hstep : ∀ j : ℕ,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀
            (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R F c))‖ ≤
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
          (finiteEigenCombo (I := I) (M := M) g₀ F c)‖ := by
    intro j
    rw [hrep, iteratedCovGrad_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hθ0]
    have hsymm := Intrinsic.DeTurck.PrincipalOperator.MetricPerturbation.symm_iteratedCovGrad_norm (I := I) (M := M) g₀
      (finiteEigenCombo (I := I) (M := M) g₀ F c) j
    nlinarith [norm_nonneg (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀
        (finiteEigenCombo (I := I) (M := M) g₀ F c))), hsymm, hθ0, hθ1]
  refine le_trans (Finset.sum_le_sum (fun j _ => hstep j)) ?_
  refine le_trans (hjet (finiteEigenCombo (I := I) (M := M) g₀ F c)) ?_
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) hC
  rw [← finiteEigenComboHs_eq]
  have hsq := finiteEigenCombo_spectral_normSq (I := I) (M := M) g₀ F c (n : ℝ)
  have hmass : (∑ i ∈ F,
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (n : ℝ) * (c i) ^ 2) =
      ‖finiteEigenComboHs (I := I) (M := M) g₀ F c (n : ℝ)‖ ^ 2 := by
    rw [hsq]; rfl
  rw [hmass, Real.sqrt_sq (norm_nonneg _)]

theorem galerkinRepresentation_lowOrder_iteratedCovGrad_sum_le (g₀ : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {R : ℝ}, 0 ≤ R →
        ∀ (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
          (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ),
          ∑ j ∈ Finset.range 3,
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
                (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀
                  (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R F c))‖ ≤ C * R := by
  obtain ⟨C, hC, hjet⟩ :=
    exists_iteratedCovGrad_sum_le_smoothCcToTensorHs (I := I) (M := M) g₀ 2
  refine ⟨C, hC, ?_⟩
  intro R hR F c
  have hball := symm_h2_of_state (I := I) (M := M) g₀
    (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R F c)
    (Galerkin.galerkinCoreRep_ball (I := I) (M := M) g₀ hR F c)
  have hcast : ((2 : ℕ) : ℝ) = ((1 : ℕ) : ℝ) + 1 := by norm_num
  have hbase := hjet (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀
    (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R F c))
  rw [hcast] at hbase
  refine le_trans (by simpa using hbase) ?_
  exact mul_le_mul_of_nonneg_left hball hC

def galerkinActionVector (g₀ : SmoothRiemannianMetric I M) {R δ : ℝ} (hR : 0 ≤ R)
    (hδ : δ < 1)
    (hreal : ∀ T : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀
        (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ) :=
  smoothCcToTensorHs (I := I) (M := M) g₀ ((1 : ℕ) : ℝ)
    ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g₀ g₀
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀
            (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R F c)) hδ
          (Galerkin.galerkinRepFib (I := I) (M := M) g₀ hR hreal F c)
          (gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g₀ hR hreal)).secondOrderAction
        (I := I) (M := M)
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R F c)) +
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g₀ g₀
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀
            (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R F c)) hδ
          (Galerkin.galerkinRepFib (I := I) (M := M) g₀ hR hreal F c)
          (gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g₀ hR hreal)).firstOrderAction
        (I := I) (M := M)
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R F c)))

theorem exists_galerkin_action_h2_tame_bound_constants (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ Ctop Kr2 Kr1 Kcap : ℝ,
      0 ≤ Ctop ∧ 0 ≤ Kr2 ∧ 0 ≤ Kr1 ∧ 0 ≤ Kcap ∧
      ∀ {R δ : ℝ} (hR : 0 ≤ R)
        (hδ : δ < 1) (_hδ0 : 0 ≤ δ) (_hδ3 : δ ≤ 1 / 3)
        (hreal : ∀ T : SmoothCcTensor g₀ 0 2,
          ‖smoothCcToTensorHs (I := I) (M := M) g₀
            (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
            DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
              (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ),
        ∃ Kmid : ℝ, 0 ≤ Kmid ∧
          ∀ (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
            (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ),
            Real.sqrt (∑ i ∈ F,
                Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (2 : ℝ) *
                  ((galerkinActionVector (I := I) (M := M) g₀ hR hδ hreal F c).coeff i) ^ 2) ≤
              (Ctop * (Kcap * (δ / (1 - δ) ^ 2)) + Kr2 * R + Kr1 * R) *
                  Real.sqrt (∑ i ∈ F,
                    Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) * (c i) ^ 2) +
                Kmid * (1 + Real.sqrt (∑ i ∈ F,
                  Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) * (c i) ^ 2)) ^ 2 := by
  classical
  obtain ⟨Ctop, Kr2, Kr1, Kmid, hCtop, hKr2, hKr1, hKmid, hlad⟩ :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.lower_scale_action_h2_tame_bound (I := I) (M := M) hDim g₀
  obtain ⟨Kcap, hKcap, hsplit⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowData_split (I := I) (M := M) g₀ g₀
  obtain ⟨Chs, hChs, hhs⟩ := TensorHilbert.CovariantJet.spectralNorm_le_iteratedCovGrad_sum (I := I) (M := M) g₀ 2 2
  obtain ⟨C4, hC4, hjet4⟩ := galerkinRepresentation_iteratedCovGrad_sum_le (I := I) (M := M) g₀ 4
  obtain ⟨C3, hC3, hjet3⟩ := galerkinRepresentation_iteratedCovGrad_sum_le (I := I) (M := M) g₀ 3
  obtain ⟨CR, hCR, hjetR⟩ := galerkinRepresentation_lowOrder_iteratedCovGrad_sum_le (I := I) (M := M) g₀
  simp only [Nat.cast_ofNat] at hjet4 hjet3 hhs
  refine ⟨Chs * C4 * Ctop, Chs * C4 * Kr2 * CR, Chs * C4 * Kr1 * CR,
    Kcap,
    mul_nonneg (mul_nonneg hChs hC4) hCtop,
    mul_nonneg (mul_nonneg (mul_nonneg hChs hC4) hKr2) hCR,
    mul_nonneg (mul_nonneg (mul_nonneg hChs hC4) hKr1) hCR,
    hKcap, ?_⟩
  intro R δ hR hδ hδ0 hδ3 hreal
  let Cδ : ℝ := Kcap * (δ / (1 - δ) ^ 2)
  have hCδ : 0 ≤ Cδ := mul_nonneg hKcap (div_nonneg hδ0 (sq_nonneg _))
  have hcap : ∀ (S : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
      (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ (2 + 2) 2 x
          ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g₀ g₀
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀
              (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R S c)) hδ
            (Galerkin.galerkinRepFib (I := I) (M := M) g₀ hR hreal S c)
            (gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g₀ hR hreal)).secondOrderCoefficient.toSection x) ≤
        Cδ ^ 2 := by
    intro S c x
    exact (hsplit _
      (smoothCcTensorBilinForm_ccTensor02Symm_symm (I := I) (M := M)
        g₀ (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R S c))
      hδ3 hδ0 (Galerkin.galerkinRepFib (I := I) (M := M) g₀ hR hreal S c)
      (gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g₀ hR hreal)).2 x
  refine ⟨Chs * Kmid * (1 + Cδ) * (1 + C3) ^ 2 * (1 + CR * R) ^ 2,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hChs hKmid) (by linarith))
      (sq_nonneg _)) (sq_nonneg _), ?_⟩
  intro F c
  rw [show Kcap * (δ / (1 - δ) ^ 2) = Cδ by rfl]
  set s4 : ℝ := Real.sqrt (∑ i ∈ F,
    Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) * (c i) ^ 2) with hs4def
  set s3 : ℝ := Real.sqrt (∑ i ∈ F,
    Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) * (c i) ^ 2) with hs3def
  have hs4nn : (0 : ℝ) ≤ s4 := by rw [hs4def]; positivity
  have hs3nn : (0 : ℝ) ≤ s3 := by rw [hs3def]; positivity
  have hsym := smoothCcTensorBilinForm_ccTensor02Symm_symm
    (I := I) (M := M) g₀ (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R F c)
  have h5 : Real.sqrt (∑ j ∈ Finset.range 5,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀
          (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R F c))‖ ^ 2) ≤ C4 * s4 :=
    le_trans (iteratedCovGrad_l2_window_le_l1_window (I := I) (M := M) g₀ 5 _) (hjet4 hR F c)
  have h4 : Real.sqrt (∑ j ∈ Finset.range 4,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀
          (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R F c))‖ ^ 2) ≤ C3 * s3 :=
    le_trans (iteratedCovGrad_l2_window_le_l1_window (I := I) (M := M) g₀ 4 _) (hjet3 hR F c)
  have h3 : Real.sqrt (∑ j ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀
          (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R F c))‖ ^ 2) ≤ CR * R :=
    le_trans (iteratedCovGrad_l2_window_le_l1_window (I := I) (M := M) g₀ 3 _) (hjetR hR F c)
  have hladb := hlad (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀
      (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R F c)) hsym hδ0 hδ3
    (Galerkin.galerkinRepFib (I := I) (M := M) g₀ hR hreal F c)
    (gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g₀ hR hreal) hCδ (hcap F c)
    (mul_nonneg hC3 hs3nn) (mul_nonneg hCR hR) h5 h4 h3
  have hmass := TensorHilbert.CovariantJet.cc_partial_le_norm (I := I) (M := M) g₀ 2 (2 : ℝ)
    ((DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g₀ g₀
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀
            (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R F c)) hδ
          (Galerkin.galerkinRepFib (I := I) (M := M) g₀ hR hreal F c)
          (gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g₀ hR hreal)).secondOrderAction
        (I := I) (M := M)
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R F c)) +
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.lowerScaleActionCoefficients (I := I) (M := M) g₀ g₀
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀
            (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R F c)) hδ
          (Galerkin.galerkinRepFib (I := I) (M := M) g₀ hR hreal F c)
          (gFibreOpBound_zero_of_ball_realization (I := I) (M := M) g₀ hR hreal)).firstOrderAction
        (I := I) (M := M)
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (Galerkin.galerkinCoreRep (I := I) (M := M) g₀ R F c))) F
  refine le_trans (le_trans (Real.sqrt_le_sqrt hmass)
    (le_of_eq (Real.sqrt_sq (norm_nonneg _)))) ?_
  refine le_trans (hhs _) ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (le_trans (Finset.sum_le_sum (fun j _ => by
      rw [iteratedCovGrad_add]; exact norm_add_le _ _)) hladb) hChs) ?_
  have h1 : (1 : ℝ) + C3 * s3 ≤ (1 + C3) * (1 + s3) := by
    nlinarith [hC3, hs3nn]
  have hsq : (1 + C3 * s3) ^ 2 ≤ (1 + C3) ^ 2 * (1 + s3) ^ 2 := by
    have h0 : (0 : ℝ) ≤ 1 + C3 * s3 := by nlinarith [mul_nonneg hC3 hs3nn]
    have := pow_le_pow_left₀ h0 h1 2
    calc (1 + C3 * s3) ^ 2 ≤ ((1 + C3) * (1 + s3)) ^ 2 := this
      _ = (1 + C3) ^ 2 * (1 + s3) ^ 2 := by ring
  have hcoef : (0 : ℝ) ≤ Chs * Kmid * (1 + Cδ) * (1 + CR * R) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg hChs hKmid) (by linarith)) (sq_nonneg _)
  have hB : Chs * (Kmid * (1 + Cδ) *
        ((1 + C3 * s3) ^ 2 * (1 + CR * R) ^ 2)) ≤
      Chs * Kmid * (1 + Cδ) * (1 + C3) ^ 2 * (1 + CR * R) ^ 2 * (1 + s3) ^ 2 := by
    calc Chs * (Kmid * (1 + Cδ) * ((1 + C3 * s3) ^ 2 * (1 + CR * R) ^ 2))
        = Chs * Kmid * (1 + Cδ) * (1 + CR * R) ^ 2 * (1 + C3 * s3) ^ 2 := by ring
      _ ≤ Chs * Kmid * (1 + Cδ) * (1 + CR * R) ^ 2 *
            ((1 + C3) ^ 2 * (1 + s3) ^ 2) := mul_le_mul_of_nonneg_left hsq hcoef
      _ = Chs * Kmid * (1 + Cδ) * (1 + C3) ^ 2 * (1 + CR * R) ^ 2 *
            (1 + s3) ^ 2 := by ring
  nlinarith [hB]

theorem exists_galerkin_action_h2_tame_bound (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {R δ : ℝ} (hR : 0 ≤ R)
    (hδ : δ < 1) (hδ0 : 0 ≤ δ) (hδ3 : δ ≤ 1 / 3)
    (hreal : ∀ T : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀
        (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ) :
    ∃ Ctop Kr2 Kr1 Kmid Cδ : ℝ,
      0 ≤ Ctop ∧ 0 ≤ Kr2 ∧ 0 ≤ Kr1 ∧ 0 ≤ Kmid ∧ 0 ≤ Cδ ∧
      ∀ (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2))
        (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ),
        Real.sqrt (∑ i ∈ F, Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (2 : ℝ) *
            ((galerkinActionVector (I := I) (M := M) g₀ hR hδ hreal F c).coeff i) ^ 2) ≤
          (Ctop * Cδ + Kr2 * R + Kr1 * R) *
              Real.sqrt (∑ i ∈ F,
                Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (4 : ℝ) * (c i) ^ 2) +
            Kmid * (1 + Real.sqrt (∑ i ∈ F,
              Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (3 : ℝ) * (c i) ^ 2)) ^ 2 := by
  obtain ⟨Ctop, Kr2, Kr1, Kcap, hCtop, hKr2, hKr1, hKcap, hord⟩ :=
    exists_galerkin_action_h2_tame_bound_constants (I := I) (M := M) hDim g₀
  obtain ⟨Kmid, hKmid, hmass⟩ := hord hR hδ hδ0 hδ3 hreal
  let Cδ : ℝ := Kcap * (δ / (1 - δ) ^ 2)
  refine ⟨Ctop, Kr2, Kr1, Kmid, Cδ, hCtop, hKr2, hKr1, hKmid,
    mul_nonneg hKcap (div_nonneg hδ0 (sq_nonneg _)), ?_⟩
  simpa only [Cδ] using hmass

private theorem exists_galerkin_energy_three_bound_parameters_explicit (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ Ctop₂ Kr2 Kr1 Kcap : ℝ,
      0 ≤ Ctop₂ ∧ 0 ≤ Kr2 ∧ 0 ≤ Kr1 ∧ 0 ≤ Kcap ∧
      ∀ {δ Ctop B1 ρ P T B : ℝ}
    (hδ : δ < 1) (_hδ0 : 0 ≤ δ) (_hδ3 : δ ≤ 1 / 3)
    (hCtop : 0 ≤ Ctop) (hB1 : 0 ≤ B1) (hρ : 0 < ρ) (hP : 0 < P)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ P →
        DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ S) δ)
    (_hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g₀ hδ
      (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1) (ρ := ρ)
        hP.le hreal)))
    {U : ℕ → ℝ → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ}
    (_hUcont : ∀ N, ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
      ContinuousOn (fun t => U N t i) (Set.Icc (0 : ℝ) T))
    (_hUderiv : ∀ N, ∀ t ∈ Set.Ico (0 : ℝ) T,
      ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
      HasDerivWithinAt (fun u => U N u i)
        (-(Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) * U N t i +
          Intrinsic.HeatSemigroup.Galerkin.galerkinTameForce (I := I) (M := M) g₀ 1
            (LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos hCtop hB1 hρ hP).le
            (LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal)
            (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t) i)
        (Set.Ici t) t)
    (_hUinit : ∀ N i, U N 0 i = 0)
    {Pr : ℕ → ℝ → ℝ}
    (_hPr0 : ∀ N, Pr N 0 = 0)
    (_hPrnn : ∀ N, ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ Pr N t)
    (_hPrcont : ∀ N, ContinuousOn (Pr N) (Set.Icc (0 : ℝ) T))
    (_hPrderiv : ∀ N, ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt (Pr N)
        (galerkinEnergy (I := I) (M := M)
          (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 t) (Set.Ici t) t)
    (_hPrbd : ∀ N, ∀ t ∈ Set.Icc (0 : ℝ) T, Pr N t ≤ B)
    {ε : ℝ}, 0 < ε →
        Ctop₂ * (Kcap * (δ / (1 - δ) ^ 2)) +
            Kr2 * LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P +
            Kr1 * LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P + ε < 1 →
        ∃ Φ : ℝ, ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
          galerkinEnergy (I := I) (M := M)
            (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 t ≤ Φ := by
  classical
  obtain ⟨Ctop₂, Kr2, Kr1, Kcap, hCtop₂, hKr2, hKr1, hKcap, hord⟩ :=
    exists_galerkin_action_h2_tame_bound_constants (I := I) (M := M) hDim g₀
  refine ⟨Ctop₂, Kr2, Kr1, Kcap, hCtop₂, hKr2, hKr1, hKcap, ?_⟩
  intro δ Ctop B1 ρ P T B hδ hδ0 hδ3 hCtop hB1 hρ hP hreal hcore U
    hUcont hUderiv hUinit Pr hPr0 hPrnn hPrcont hPrderiv hPrbd ε hε hH
  have hRpos : 0 < LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P :=
    LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos hCtop hB1 hρ hP
  obtain ⟨Kmid, hKmid, hmass⟩ := hord hRpos.le hδ hδ0 hδ3
      (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1) (ρ := ρ)
        hP.le hreal)
  let Cδ : ℝ := Kcap * (δ / (1 - δ) ^ 2)
  obtain ⟨Cseed, hCseed, hseed⟩ := exists_zero_state_deTurck_remainder_spectral_bound (I := I) (M := M) g₀ g₀
    hRpos hδ (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
      (ρ := ρ) hP.le hreal) hcore
  change Ctop₂ * Cδ + Kr2 * LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P +
      Kr1 * LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P + ε < 1 at hH
  have hclosure : ∀ N : ℕ, ∀ t ∈ Set.Ico (0 : ℝ) T,
      2 * ∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
          Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i 3 *
            (U N t i * Intrinsic.HeatSemigroup.Galerkin.galerkinTameForce (I := I) (M := M) g₀ 1 hRpos.le
              (LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal)
              (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t) i) ≤
        (2 * (Ctop₂ * Cδ + Kr2 * LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P +
              Kr1 * LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P) + 2 * ε) *
            galerkinEnergy (I := I) (M := M)
              (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) (3 + 1) t +
          (0 + 6 * Kmid ^ 2 / ε * (1 + galerkinEnergy (I := I) (M := M)
              (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 t)) *
            galerkinEnergy (I := I) (M := M)
              (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 t +
          2 * Cseed 3 * Real.sqrt (galerkinEnergy (I := I) (M := M)
              (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 t) +
          Kmid ^ 2 / ε := by
    intro N t _
    have hsplit : ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
        Intrinsic.HeatSemigroup.Galerkin.galerkinTameForce (I := I) (M := M) g₀ 1 hRpos.le
            (LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal)
            (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t) i =
          (galerkinActionVector (I := I) (M := M) g₀ hRpos.le hδ
            (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
              (ρ := ρ) hP.le hreal)
            (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t)).coeff i +
          (LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal
            ⟨0, DifferentialGeometry.Analysis.Parabolic.zero_mem_lowerState
              (I := I) (M := M) g₀ 1 hRpos.le⟩).coeff i := by
      intro i hi
      rw [Galerkin.galerkinForceTerm (I := I) (M := M) g₀ hδ hδ0 hδ3 hCtop hB1 hρ hP hreal
        hcore (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t) i, ite_eq_left hi]
      simp only [galerkinActionVector]
      module
    have hstat : ∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i 3 *
          ((LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal
            ⟨0, DifferentialGeometry.Analysis.Parabolic.zero_mem_lowerState
              (I := I) (M := M) g₀ 1 hRpos.le⟩).coeff i) ^ 2
          ≤ Cseed 3 ^ 2 := by
      have h := hseed 3 (eigenIdxFinset (I := I) (M := M) g₀ N)
      simpa only [LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState, Nat.cast_ofNat] using h
    have hladder :
        Real.sqrt (∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
            Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (3 - 1) *
              ((galerkinActionVector (I := I) (M := M) g₀ hRpos.le hδ
                (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
                  (ρ := ρ) hP.le hreal)
                (eigenIdxFinset (I := I) (M := M) g₀ N)
                (U N t)).coeff i) ^ 2) ≤
          (Ctop₂ * Cδ + Kr2 * LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P +
              Kr1 * LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P) *
              Real.sqrt (∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
                Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (3 + 1) *
                  (U N t i) ^ 2) +
            (Kmid * (2 + Real.sqrt (∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
                Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i 3 * (U N t i) ^ 2))) *
              Real.sqrt (∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
                Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i 3 * (U N t i) ^ 2) +
            Kmid := by
      rw [show (3 - 1 : ℝ) = 2 by norm_num, show (3 + 1 : ℝ) = 4 by norm_num]
      have hm := hmass (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t)
      nlinarith [hm]
    have hres := Tensor.SobolevScale.Pairing.CrossScaleCauchySchwarz.TensorHeatEquation.two_sum_ladder_add_le (I := I) (M := M)
      (eigenIdxFinset (I := I) (M := M) g₀ N) (3 : ℝ) (U N t)
      (fun i => (galerkinActionVector (I := I) (M := M) g₀ hRpos.le hδ
        (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1) (ρ := ρ)
          hP.le hreal) (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t)).coeff i)
      (fun i => (LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal
        ⟨0, DifferentialGeometry.Analysis.Parabolic.zero_mem_lowerState
          (I := I) (M := M) g₀ 1 hRpos.le⟩).coeff i)
      (Intrinsic.HeatSemigroup.Galerkin.galerkinTameForce (I := I) (M := M) g₀ 1 hRpos.le
        (LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal)
        (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t))
      (hCseed 3) hε hsplit hladder hstat
    unfold galerkinEnergy
    refine le_trans hres ?_
    set Eng : ℝ := ∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i 3 * (U N t i) ^ 2 with hEngDef
    have hEngnn : (0 : ℝ) ≤ Eng := by
      rw [hEngDef]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg
        (Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) i 3) (sq_nonneg _))
    have hssq : Real.sqrt Eng ^ 2 = Eng := Real.sq_sqrt hEngnn
    have hsnn : (0 : ℝ) ≤ Real.sqrt Eng := Real.sqrt_nonneg _
    clear_value Eng
    clear hEngDef
    have hbsq : (Kmid * (2 + Real.sqrt Eng)) ^ 2 ≤ 6 * Kmid ^ 2 * (1 + Eng) := by
      nlinarith [hssq, hsnn, sq_nonneg (Kmid * (Real.sqrt Eng - 1)),
        sq_nonneg (Kmid * Real.sqrt Eng)]
    have hmid : (Kmid * (2 + Real.sqrt Eng)) ^ 2 / ε * Eng ≤
        6 * Kmid ^ 2 / ε * (1 + Eng) * Eng := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have h2 := mul_le_mul_of_nonneg_right hbsq hEngnn
      have h3 := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hε.le)
      linarith [h3]
    linarith [hmid]
  refine Intrinsic.HeatSemigroup.Galerkin.galerkinRiderBound (I := I) (M := M) (g := g₀) (r := 0) (s₀ := 2)
    (U := U) (T := T) (σ := 3)
    (Fseq := fun N t => Intrinsic.HeatSemigroup.Galerkin.galerkinTameForce (I := I) (M := M) g₀ 1 hRpos.le
      (LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal)
      (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t))
    (sseq := fun N => eigenIdxFinset (I := I) (M := M) g₀ N)
    (Cδ := 2 * (Ctop₂ * Cδ + Kr2 * LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P +
      Kr1 * LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P) + 2 * ε)
    (Cmid := 0) (seed := 2 * Cseed 3) (B0 := 0)
    (c₀ := Kmid ^ 2 / ε) (Crid := 6 * Kmid ^ 2 / ε) (B := B) (P := Pr)
    (by linarith) le_rfl (by linarith [hCseed 3])
    (div_nonneg (sq_nonneg _) hε.le)
    (div_nonneg (by positivity) hε.le)
    hPr0 hPrnn hPrcont hPrderiv hPrbd hUcont hUderiv hclosure ?_
  intro N
  have hz : galerkinEnergy (I := I) (M := M)
      (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 0 = 0 := by
    unfold galerkinEnergy
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [hUinit N i]; ring
  rw [hz]

def HasGalerkinEnergyThreeBound (g₀ : SmoothRiemannianMetric I M)
    (Ctop₂ Kr2 Kr1 Kcap : ℝ) : Prop :=
  0 ≤ Ctop₂ ∧ 0 ≤ Kr2 ∧ 0 ≤ Kr1 ∧ 0 ≤ Kcap ∧
    ∀ {δ Ctop B1 ρ P T B : ℝ}
      (hδ : δ < 1) (_hδ0 : 0 ≤ δ) (_hδ3 : δ ≤ 1 / 3)
      (hCtop : 0 ≤ Ctop) (hB1 : 0 ≤ B1) (hρ : 0 < ρ) (hP : 0 < P)
      (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
        ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ P →
          DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
            (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ S) δ)
      (_hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g₀ hδ
        (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1) (ρ := ρ)
          hP.le hreal)))
      {U : ℕ → ℝ → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ}
      (_hUcont : ∀ N, ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
        ContinuousOn (fun t => U N t i) (Set.Icc (0 : ℝ) T))
      (_hUderiv : ∀ N, ∀ t ∈ Set.Ico (0 : ℝ) T,
        ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
        HasDerivWithinAt (fun u => U N u i)
          (-(Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) * U N t i +
            Intrinsic.HeatSemigroup.Galerkin.galerkinTameForce (I := I) (M := M) g₀ 1
              (LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos hCtop hB1 hρ hP).le
              (LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal)
              (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t) i)
          (Set.Ici t) t)
      (_hUinit : ∀ N i, U N 0 i = 0)
      {Pr : ℕ → ℝ → ℝ}
      (_hPr0 : ∀ N, Pr N 0 = 0)
      (_hPrnn : ∀ N, ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ Pr N t)
      (_hPrcont : ∀ N, ContinuousOn (Pr N) (Set.Icc (0 : ℝ) T))
      (_hPrderiv : ∀ N, ∀ t ∈ Set.Ico (0 : ℝ) T,
        HasDerivWithinAt (Pr N)
          (galerkinEnergy (I := I) (M := M)
            (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 t) (Set.Ici t) t)
      (_hPrbd : ∀ N, ∀ t ∈ Set.Icc (0 : ℝ) T, Pr N t ≤ B)
      {ε : ℝ}, 0 < ε →
        Ctop₂ * (Kcap * (δ / (1 - δ) ^ 2)) +
            Kr2 * LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P +
            Kr1 * LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P + ε < 1 →
        ∃ Φ : ℝ, ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
          galerkinEnergy (I := I) (M := M)
            (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 t ≤ Φ

theorem exists_galerkin_energy_three_bound_parameters (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ Ctop₂ Kr2 Kr1 Kcap : ℝ, HasGalerkinEnergyThreeBound (I := I) (M := M) g₀ Ctop₂ Kr2 Kr1 Kcap := by
  obtain ⟨Ctop₂, Kr2, Kr1, Kcap, hCtop₂, hKr2, hKr1, hKcap, hord⟩ :=
    exists_galerkin_energy_three_bound_parameters_explicit (I := I) (M := M) hDim g₀
  exact ⟨Ctop₂, Kr2, Kr1, Kcap, hCtop₂, hKr2, hKr1, hKcap, hord⟩

theorem exists_uniform_galerkin_energy_three_bound (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {δ Ctop B1 ρ P T B : ℝ}
    (hδ : δ < 1) (hδ0 : 0 ≤ δ) (hδ3 : δ ≤ 1 / 3)
    (hCtop : 0 ≤ Ctop) (hB1 : 0 ≤ B1) (hρ : 0 < ρ) (hP : 0 < P)
    (hreal : ∀ S : SmoothCcTensor g₀ 0 2,
      ‖smoothCcToTensorHs (I := I) (M := M) g₀ (((1 : ℕ) : ℝ) + 1) S‖ ≤ P →
        DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
          (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ S) δ)
    (hcore : Continuous (deTurckRemainderOnSmoothCore (I := I) (M := M) g₀ g₀ hδ
      (LowRegularity.Uniform.Bounds.lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1) (ρ := ρ)
        hP.le hreal)))
    {U : ℕ → ℝ → Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ}
    (hUcont : ∀ N, ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
      ContinuousOn (fun t => U N t i) (Set.Icc (0 : ℝ) T))
    (hUderiv : ∀ N, ∀ t ∈ Set.Ico (0 : ℝ) T,
      ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
      HasDerivWithinAt (fun u => U N u i)
        (-(Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) * U N t i +
          Intrinsic.HeatSemigroup.Galerkin.galerkinTameForce (I := I) (M := M) g₀ 1
            (LowRegularity.Uniform.Bounds.lowRegularityStateRadius_pos hCtop hB1 hρ hP).le
            (LowRegularity.Uniform.Bounds.boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g₀ hδ hCtop hB1 hρ hP hreal)
            (eigenIdxFinset (I := I) (M := M) g₀ N) (U N t) i)
        (Set.Ici t) t)
    (hUinit : ∀ N i, U N 0 i = 0)
    {Pr : ℕ → ℝ → ℝ}
    (hPr0 : ∀ N, Pr N 0 = 0)
    (hPrnn : ∀ N, ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ Pr N t)
    (hPrcont : ∀ N, ContinuousOn (Pr N) (Set.Icc (0 : ℝ) T))
    (hPrderiv : ∀ N, ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt (Pr N)
        (galerkinEnergy (I := I) (M := M)
          (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 t) (Set.Ici t) t)
    (hPrbd : ∀ N, ∀ t ∈ Set.Icc (0 : ℝ) T, Pr N t ≤ B) :
    ∃ Ctop₂ Kr2 Kr1 Cδ : ℝ, 0 ≤ Ctop₂ ∧ 0 ≤ Kr2 ∧ 0 ≤ Kr1 ∧ 0 ≤ Cδ ∧
      ∀ {ε : ℝ}, 0 < ε →
        Ctop₂ * Cδ + Kr2 * LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P +
            Kr1 * LowRegularity.Uniform.Bounds.lowRegularityStateRadius Ctop B1 ρ P + ε < 1 →
        ∃ Φ : ℝ, ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
          galerkinEnergy (I := I) (M := M)
            (eigenIdxFinset (I := I) (M := M) g₀ N) (U N) 3 t ≤ Φ := by
  obtain ⟨Ctop₂, Kr2, Kr1, Kcap, hCtop₂, hKr2, hKr1, hKcap, hord⟩ :=
    exists_galerkin_energy_three_bound_parameters_explicit (I := I) (M := M) hDim g₀
  let Cδ : ℝ := Kcap * (δ / (1 - δ) ^ 2)
  refine ⟨Ctop₂, Kr2, Kr1, Cδ, hCtop₂, hKr2, hKr1,
    mul_nonneg hKcap (div_nonneg hδ0 (sq_nonneg _)), ?_⟩
  intro ε hε hH
  exact hord hδ hδ0 hδ3 hCtop hB1 hρ hP hreal hcore hUcont hUderiv hUinit
    hPr0 hPrnn hPrcont hPrderiv hPrbd hε (by simpa only [Cδ] using hH)

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Energy

end
