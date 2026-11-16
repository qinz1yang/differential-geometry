module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalPath.Decomposition
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.PrincipalTerm.TameBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.PathLowerBounds
public import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS.SobolevBounds

@[expose] public section

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
    DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
    DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem rem_h0_lip {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M) (D : LowRegularityCoefficientBounds)
    (hD : HasLowRegularityCoefficientBounds (I := I) gBase gSeq D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k₁ k₂ : ι,
      ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
        ((deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
            deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)) -
          rawTensorConnLapSmooth (I := I) gBase 0 2
            (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
              metricCcTensor (I := I) (M := M) gBase (gSeq k₂)))‖ ≤
        C * ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ)
          (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
            metricCcTensor (I := I) (M := M) gBase (gSeq k₂))‖ := by
  obtain ⟨Crhs, hCrhs, hrhs⟩ := Analysis.Parabolic.deTurckRHS_lipschitz_sobolev_zero (I := I) (M := M) gBase gSeq D hD
  refine ⟨Crhs + 1, add_nonneg hCrhs zero_le_one, ?_⟩
  intro k₁ k₂
  let U : SmoothCcTensor gBase 0 2 :=
    metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
      metricCcTensor (I := I) (M := M) gBase (gSeq k₂)
  let S : SmoothCcTensor gBase 0 2 :=
    deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
      deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)
  have hrhs' : ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ) S‖ ≤
      Crhs * ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖ := by
    simpa only [S, U] using hrhs k₁ k₂
  have hlap := smoothCcToTensorHs_rawTensorConnLapSmooth_le
    (I := I) (M := M) gBase (0 : ℝ) U
  change ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
      (rawTensorConnLapSmooth (I := I) gBase 0 2 U)‖ ≤
    ‖ccTensorToHs (I := I) (M := M) gBase 2 ((0 : ℝ) + 2) U‖ at hlap
  have hlap' : ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
        (rawTensorConnLapSmooth (I := I) gBase 0 2 U)‖ ≤
      ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖ := by
    have h02 : (0 : ℝ) + 2 = 2 := by norm_num
    rw [h02] at hlap
    exact hlap
  change ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
      (S - rawTensorConnLapSmooth (I := I) gBase 0 2 U)‖ ≤
    (Crhs + 1) * ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖
  have hsub : ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
        (S - rawTensorConnLapSmooth (I := I) gBase 0 2 U) =
      ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ) S -
        ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
          (rawTensorConnLapSmooth (I := I) gBase 0 2 U) := by
    have hneg : ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
          (-rawTensorConnLapSmooth (I := I) gBase 0 2 U) =
        -ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
          (rawTensorConnLapSmooth (I := I) gBase 0 2 U) := by
      rw [show -rawTensorConnLapSmooth (I := I) gBase 0 2 U =
          (-1 : ℝ) • rawTensorConnLapSmooth (I := I) gBase 0 2 U by simp,
        ccTensorToHs_smul]
      simp
    rw [sub_eq_add_neg, ccTensorToHs_add, hneg]
    rfl
  rw [hsub]
  calc
    ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ) S -
        ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
          (rawTensorConnLapSmooth (I := I) gBase 0 2 U)‖
        ≤ ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ) S‖ +
          ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
            (rawTensorConnLapSmooth (I := I) gBase 0 2 U)‖ := norm_sub_le _ _
    _ ≤ Crhs * ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖ +
          ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖ :=
      add_le_add hrhs' hlap'
    _ = (Crhs + 1) *
          ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖ := by ring

theorem rem_h1_of_bounds
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g_bg : SmoothRiemannianMetric I M) :
    ∃ ρ Ctop Clow Ccoef : ℝ,
      0 < ρ ∧ 0 ≤ Ctop ∧ 0 ≤ Clow ∧ 0 ≤ Ccoef ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g₀ T x v w =
            smoothCcTensorBilinForm (I := I) g₀ T x w v)
        (_hT'symm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g₀ T' x v w =
            smoothCcTensorBilinForm (I := I) g₀ T' x w v)
        {δ : ℝ} (hδ_lt : δ < 1)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (hδ'_lt : δ' < 1)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T') δ')
        {R : ℝ} (_hR : 0 ≤ R) (_hRρ : R ≤ ρ)
        (_hT : ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T‖ ≤ R)
        (_hT' : ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T'‖ ≤ R)
        (B₀ B₀' B₁ : ℝ) (_hB₀ : 0 ≤ B₀) (_hB₀' : 0 ≤ B₀') (_hB₁ : 0 ≤ B₁)
        (_hΦ₀ : ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
            ((ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g₀ g_bg T T'
              hδ_lt hδ hδ'_lt hδ').toSection x) ≤ B₀ ^ 2)
        (_hΦ₀' : ‖covGrad (I := I) (M := M) g₀ 2 2
          (ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g₀ g_bg T T'
            hδ_lt hδ hδ'_lt hδ')‖ ≤ B₀')
        (_hΦ₁ : ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g₀ 3 2 x
            ((ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g₀ g_bg T T'
              hδ_lt hδ hδ'_lt hδ').toSection x) ≤ B₁ ^ 2)
        (_hΦ₁' : (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 3 2 j
            (ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g₀ g_bg T T'
              hδ_lt hδ hδ'_lt hδ')‖ ^ 2) ≤ B₁ ^ 2),
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
          ((deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T
                hδ_lt hδ -
              deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T'
                hδ'_lt hδ') -
            rawTensorConnLapSmooth (I := I) g₀ 0 2 (T - T'))‖ ≤
          Ctop * R * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) (T - T')‖ +
            (Clow + Ccoef * (B₀ + B₀' + B₁)) *
              ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) (T - T')‖ := by
  obtain ⟨ρ, Ctop, Clow, hρ, hCtop, hClow, htop⟩ :=
    top_path_ball_h1 (I := I) (M := M) hDim g₀
  obtain ⟨Ccoef, hCcoef, hlower⟩ := lower_coeff_h1 (I := I) (M := M) hDim g₀
  refine ⟨ρ, Ctop, Clow, Ccoef, hρ, hCtop, hClow, hCcoef, ?_⟩
  intro T T' hTsymm hT'symm δ hδ_lt hδ δ' hδ'_lt hδ' R hR hRρ hT hT'
    B₀ B₀' B₁ hB₀ hB₀' hB₁ hΦ₀ hΦ₀' hΦ₁ hΦ₁'
  let U : SmoothCcTensor g₀ 0 2 := T - T'
  let Φ₀ : SmoothCcTensor g₀ 2 2 :=
    ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ'
  let Φ₁ : SmoothCcTensor g₀ 3 2 :=
    ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ'
  let Φ₂ : SmoothCcTensor g₀ 4 2 :=
    rhsTopPathIntegral (I := I) (M := M) g₀ T T' hδ_lt hδ hδ'_lt hδ'
  have hpath :
      deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T hδ_lt hδ -
          deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T' hδ'_lt hδ' =
        operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ₀
            (iteratedCovGrad (I := I) g₀ 0 2 0 U) +
          operatorFieldApply (I := I) (M := M) g₀ 3 2 Φ₁
            (iteratedCovGrad (I := I) g₀ 0 2 1 U) +
          operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂
            (iteratedCovGrad (I := I) g₀ 0 2 2 U) := by
    simpa only [U, Φ₀, Φ₁, Φ₂] using
      de_turck_rhs_at_metric_perturbation_sub_eq_path_integrals (I := I) (M := M) g₀ g_bg T T'
        hTsymm hT'symm hδ_lt hδ hδ'_lt hδ'
  have hiter₀ : iteratedCovGrad (I := I) g₀ 0 2 0 U = U := by
    rw [iteratedCovGrad_zero]
  have hiter₁ : iteratedCovGrad (I := I) g₀ 0 2 1 U =
      covGrad (I := I) (M := M) g₀ 0 2 U := by
    rw [iteratedCovGrad_succ, iteratedCovGrad_zero]
  rw [hiter₀, hiter₁] at hpath
  have hlower' :
      ‖ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
        (operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ₀ U +
          operatorFieldApply (I := I) (M := M) g₀ 3 2 Φ₁
            (covGrad (I := I) (M := M) g₀ 0 2 U))‖ ≤
        Ccoef * (B₀ + B₀' + B₁) *
          ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ := by
    apply hlower Φ₀ Φ₁ U B₀ B₀' B₁ hB₀ hB₀' hB₁
    · simpa only [Φ₀] using hΦ₀
    · simpa only [Φ₀] using hΦ₀'
    · simpa only [Φ₁] using hΦ₁
    · simpa only [Φ₁] using hΦ₁'
  have htop' :
      ‖ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
        (operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂
            (iteratedCovGrad (I := I) g₀ 0 2 2 U) -
          rawTensorConnLapSmooth (I := I) g₀ 0 2 U)‖ ≤
        Ctop * R * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) U‖ +
          Clow * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ := by
    simpa only [U, Φ₂] using
      htop T T' hδ_lt hδ hδ'_lt hδ' hR hRρ hT hT' U
  rw [hpath]
  let Slow : SmoothCcTensor g₀ 0 2 :=
    operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ₀ U +
      operatorFieldApply (I := I) (M := M) g₀ 3 2 Φ₁
        (covGrad (I := I) (M := M) g₀ 0 2 U)
  let Stop : SmoothCcTensor g₀ 0 2 :=
    operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂
        (iteratedCovGrad (I := I) g₀ 0 2 2 U) -
      rawTensorConnLapSmooth (I := I) g₀ 0 2 U
  have hsplit :
      (operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ₀ U +
          operatorFieldApply (I := I) (M := M) g₀ 3 2 Φ₁
            (covGrad (I := I) (M := M) g₀ 0 2 U) +
        operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂
            (iteratedCovGrad (I := I) g₀ 0 2 2 U)) -
          rawTensorConnLapSmooth (I := I) g₀ 0 2 U = Slow + Stop := by
    simp only [Slow, Stop]
    abel
  rw [hsplit, ccTensorToHs_add]
  calc
    _ ≤ ‖ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ) Slow‖ +
          ‖ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ) Stop‖ := norm_add_le _ _
    _ ≤ Ccoef * (B₀ + B₀' + B₁) *
          ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ +
        (Ctop * R * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) U‖ +
          Clow * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖) := by
      apply add_le_add
      · simpa only [Slow] using hlower'
      · simpa only [Stop] using htop'
    _ = Ctop * R * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) U‖ +
          (Clow + Ccoef * (B₀ + B₀' + B₁)) *
            ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ := by ring

theorem rem_h1_of_jets
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g_bg : SmoothRiemannianMetric I M) :
    ∃ ρ Ctop Clow Ccoef : ℝ,
      0 < ρ ∧ 0 ≤ Ctop ∧ 0 ≤ Clow ∧ 0 ≤ Ccoef ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        (_hTsymm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g₀ T x v w =
            smoothCcTensorBilinForm (I := I) g₀ T x w v)
        (_hT'symm : ∀ (x : M) (v w : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g₀ T' x v w =
            smoothCcTensorBilinForm (I := I) g₀ T' x w v)
        {δ : ℝ} (hδ_lt : δ < 1)
        (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (hδ'_lt : δ' < 1)
        (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T') δ')
        {R : ℝ} (_hR : 0 ≤ R) (_hRρ : R ≤ ρ)
        (_hT : ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T‖ ≤ R)
        (_hT' : ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T'‖ ≤ R)
        (A₀ A₁ : ℝ) (_hA₀ : 0 ≤ A₀) (_hA₁ : 0 ≤ A₁)
        (_hΦ₀ : (∑ j ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g₀ 2 2 j
            (ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g₀ g_bg T T'
              hδ_lt hδ hδ'_lt hδ')‖ ^ 2) ≤ A₀ ^ 2)
        (_hΦ₁ : (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 3 2 j
            (ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g₀ g_bg T T'
              hδ_lt hδ hδ'_lt hδ')‖ ^ 2) ≤ A₁ ^ 2),
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
          ((deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T hδ_lt hδ -
              deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T' hδ'_lt hδ') -
            rawTensorConnLapSmooth (I := I) g₀ 0 2 (T - T'))‖ ≤
          Ctop * R * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) (T - T')‖ +
            (Clow + Ccoef * (A₀ + A₁)) *
              ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) (T - T')‖ := by
  obtain ⟨ρ, Ctop, Clow, hρ, hCtop, hClow, htop⟩ :=
    top_path_ball_h1 (I := I) (M := M) hDim g₀
  obtain ⟨Ccoef, hCcoef, hlower⟩ := lower_jet_h1 (I := I) (M := M) hDim g₀
  refine ⟨ρ, Ctop, Clow, Ccoef, hρ, hCtop, hClow, hCcoef, ?_⟩
  intro T T' hTsymm hT'symm δ hδ_lt hδ δ' hδ'_lt hδ' R hR hRρ hT hT'
    A₀ A₁ hA₀ hA₁ hΦ₀ hΦ₁
  let U : SmoothCcTensor g₀ 0 2 := T - T'
  let Φ₀ : SmoothCcTensor g₀ 2 2 :=
    ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ'
  let Φ₁ : SmoothCcTensor g₀ 3 2 :=
    ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ'
  let Φ₂ : SmoothCcTensor g₀ 4 2 :=
    rhsTopPathIntegral (I := I) (M := M) g₀ T T' hδ_lt hδ hδ'_lt hδ'
  have hpath :
      deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T hδ_lt hδ -
          deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T' hδ'_lt hδ' =
        operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ₀
            (iteratedCovGrad (I := I) g₀ 0 2 0 U) +
          operatorFieldApply (I := I) (M := M) g₀ 3 2 Φ₁
            (iteratedCovGrad (I := I) g₀ 0 2 1 U) +
          operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂
            (iteratedCovGrad (I := I) g₀ 0 2 2 U) := by
    simpa only [U, Φ₀, Φ₁, Φ₂] using
      de_turck_rhs_at_metric_perturbation_sub_eq_path_integrals (I := I) (M := M) g₀ g_bg T T'
        hTsymm hT'symm hδ_lt hδ hδ'_lt hδ'
  have hiter₀ : iteratedCovGrad (I := I) g₀ 0 2 0 U = U := by
    rw [iteratedCovGrad_zero]
  have hiter₁ : iteratedCovGrad (I := I) g₀ 0 2 1 U =
      covGrad (I := I) (M := M) g₀ 0 2 U := by
    rw [iteratedCovGrad_succ, iteratedCovGrad_zero]
  rw [hiter₀, hiter₁] at hpath
  have hlower' :
      ‖ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
        (operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ₀ U +
          operatorFieldApply (I := I) (M := M) g₀ 3 2 Φ₁
            (covGrad (I := I) (M := M) g₀ 0 2 U))‖ ≤
        Ccoef * (A₀ + A₁) *
          ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ := by
    apply hlower Φ₀ Φ₁ U A₀ A₁ hA₀ hA₁
    · simpa only [Φ₀] using hΦ₀
    · simpa only [Φ₁] using hΦ₁
  have htop' :
      ‖ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
        (operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂
            (iteratedCovGrad (I := I) g₀ 0 2 2 U) -
          rawTensorConnLapSmooth (I := I) g₀ 0 2 U)‖ ≤
        Ctop * R * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) U‖ +
          Clow * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ := by
    simpa only [U, Φ₂] using
      htop T T' hδ_lt hδ hδ'_lt hδ' hR hRρ hT hT' U
  rw [hpath]
  let Slow : SmoothCcTensor g₀ 0 2 :=
    operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ₀ U +
      operatorFieldApply (I := I) (M := M) g₀ 3 2 Φ₁
        (covGrad (I := I) (M := M) g₀ 0 2 U)
  let Stop : SmoothCcTensor g₀ 0 2 :=
    operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂
        (iteratedCovGrad (I := I) g₀ 0 2 2 U) -
      rawTensorConnLapSmooth (I := I) g₀ 0 2 U
  have hsplit :
      (operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ₀ U +
          operatorFieldApply (I := I) (M := M) g₀ 3 2 Φ₁
            (covGrad (I := I) (M := M) g₀ 0 2 U) +
        operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂
            (iteratedCovGrad (I := I) g₀ 0 2 2 U)) -
          rawTensorConnLapSmooth (I := I) g₀ 0 2 U = Slow + Stop := by
    simp only [Slow, Stop]
    abel
  rw [hsplit, ccTensorToHs_add]
  calc
    _ ≤ ‖ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ) Slow‖ +
          ‖ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ) Stop‖ := norm_add_le _ _
    _ ≤ Ccoef * (A₀ + A₁) *
          ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ +
        (Ctop * R * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) U‖ +
          Clow * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖) := by
      apply add_le_add
      · simpa only [Slow] using hlower'
      · simpa only [Stop] using htop'
    _ = Ctop * R * ‖ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) U‖ +
          (Clow + Ccoef * (A₀ + A₁)) *
            ‖ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ := by ring

end DifferentialGeometry.Analysis.Spectral
