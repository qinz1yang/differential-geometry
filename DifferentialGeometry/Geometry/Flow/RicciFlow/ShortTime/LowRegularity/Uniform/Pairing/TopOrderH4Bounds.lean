module

public import DifferentialGeometry.Analysis.Integration.L2.Parametric.CoefficientFieldPairing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.LowerScalePathDecomposition
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.CenteredPathIntegration
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.LowOrderJetBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.RicciDeTurckPairing.BackgroundDifferenceSecondDerivativePairingBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Solution.Lipschitz
public import DifferentialGeometry.Analysis.Integration.Integral.IntervalAverage
public import DifferentialGeometry.Analysis.Estimates.EnergyPairing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing.FirstOrderPathBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.Lifting.LowerScaleCoefficientBounds

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Filter intervalIntegral
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev
  (ccTensorToHs_norm_three_sq_le_norm_two_mul_norm_four covariantJetNormSq
    covariantJetNormSq_add_le)
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Geometry.Connection.CovariantGradient (iteratedCovGrad)
open DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral (operatorFieldApply)
open DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral (operatorFieldApplication_add_left)
open DifferentialGeometry.Geometry.Connection.OperatorField (operatorFieldComposition_zero_eq_operatorFieldApply)
open DifferentialGeometry.Analysis.Spectral (operator_field_composition_h2_h2_to_h2_bound deTurckMetricPrincipalDefectTotal hs2_low2 lieCorrectionZeroRiemann norm_ccHs_eq_smoothHs oneMinusConnLapSmooth metricPrincipalDefectCurvCoeff smoothCcToTensorHs smoothCcToTensorHs_even_norm_eq_toL2_iter)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet (ccTensorToHs ccTensorToHs_coeff ccTensorToHs_smul iteratedCovGrad_sum_le_spectralNorm)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem riem_action_h2_split
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ D F : ℝ, 0 < ρ ∧ 0 ≤ D ∧ 0 ≤ F ∧
      ∀ (P : SmoothCcTensor g 0 2) (gP : SmoothRiemannianMetric I M),
        (∀ (x : M) (u v : TangentSpace I x),
          gP.inner x u v = g.inner x u v +
            ccTensorBilinSymm (I := I) g P x u v) →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ →
        ∀ (W : SmoothCcTensor g 0 2) (R A : ℝ),
          0 ≤ R → 0 ≤ A →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ R →
          covariantJetNormSq (I := I) (M := M) g 2 W ≤ A ^ 2 →
          covariantJetNormSq (I := I) (M := M) g 2
              (operatorFieldApply (I := I) (M := M) g 2 2
                (lieCorrectionZeroRiemann (I := I) (M := M) g gP) W) ≤
            (D * R * A + F * A) ^ 2 := by
  obtain ⟨ρ, Cp, hρ, hCp, hpair⟩ :=
    DifferentialGeometry.Analysis.Spectral.exists_lieCorrectionZeroRiemann_covariantJetNormSq_difference_bound (I := I) (M := M) hDim g
  obtain ⟨Ca, hCa, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g 0 2 2
  let J : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (lieCorrectionZeroRiemann (I := I) (M := M) g g)
  let Q : ℝ := Real.sqrt J
  let D : ℝ := 2 * Ca * Cp
  let F : ℝ := 2 * Ca * Q
  have hJ : 0 ≤ J :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  refine ⟨ρ, D, F, hρ,
    mul_nonneg (mul_nonneg (by norm_num) hCa) hCp,
    mul_nonneg (mul_nonneg (by norm_num) hCa) hQ, ?_⟩
  intro P gP hPtie hPρ W R A hR hA hPR hW
  let Z : SmoothCcTensor g 2 2 :=
    lieCorrectionZeroRiemann (I := I) (M := M) g gP -
      lieCorrectionZeroRiemann (I := I) (M := M) g g
  let Y₁ : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 2 2 Z W
  let Y₀ : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 2 2
      (lieCorrectionZeroRiemann (I := I) (M := M) g g) W
  have hzeroTie : ∀ (x : M) (u v : TangentSpace I x),
      g.inner x u v = g.inner x u v +
        ccTensorBilinSymm (I := I) g
          (0 : SmoothCcTensor g 0 2) x u v := by
    intro x u v
    rw [show (0 : SmoothCcTensor g 0 2) =
        (0 : ℝ) • (0 : SmoothCcTensor g 0 2) from (zero_smul ℝ _).symm,
      Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ccTensorBilinSymm_smul]
    ring
  have hzeroHs : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
      (0 : SmoothCcTensor g 0 2)‖ ≤ ρ := by
    rw [show (0 : SmoothCcTensor g 0 2) =
        (0 : ℝ) • (0 : SmoothCcTensor g 0 2) from (zero_smul ℝ _).symm,
      ccTensorToHs_smul, zero_smul, norm_zero]
    exact hρ.le
  have hZ : covariantJetNormSq (I := I) (M := M) g 2 Z ≤ (Cp * R) ^ 2 := by
    have hraw := hpair P (0 : SmoothCcTensor g 0 2) gP g
      hPtie hzeroTie hPρ hzeroHs
    have hnorm : ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (P - (0 : SmoothCcTensor g 0 2))‖ ≤ R := by
      simpa only [sub_zero] using hPR
    exact hraw.trans
      (pow_le_pow_left₀ (mul_nonneg hCp (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hnorm hCp) 2)
  have hY₁ : covariantJetNormSq (I := I) (M := M) g 2 Y₁ ≤
      (Ca * (Cp * R) * A) ^ 2 := by
    simpa only [Y₁, Z, covariantJetNormSq, operatorFieldComposition_zero_eq_operatorFieldApply] using
      happ Z W (Cp * R) A (mul_nonneg hCp hR) hA hZ hW
  have hbase : covariantJetNormSq (I := I) (M := M) g 2
      (lieCorrectionZeroRiemann (I := I) (M := M) g g) ≤ Q ^ 2 := by
    simpa only [J, Q] using (Real.sq_sqrt hJ).symm.le
  have hY₀ : covariantJetNormSq (I := I) (M := M) g 2 Y₀ ≤
      (Ca * Q * A) ^ 2 := by
    simpa only [Y₀, covariantJetNormSq, operatorFieldComposition_zero_eq_operatorFieldApply] using
      happ (lieCorrectionZeroRiemann (I := I) (M := M) g g) W Q A hQ hA hbase hW
  have hsplit :
      operatorFieldApply (I := I) (M := M) g 2 2
          (lieCorrectionZeroRiemann (I := I) (M := M) g gP) W = Y₁ + Y₀ := by
    dsimp only [Y₁, Y₀, Z]
    rw [← operatorFieldApplication_add_left]
    congr 1
    module
  rw [hsplit]
  calc
    covariantJetNormSq (I := I) (M := M) g 2 (Y₁ + Y₀) ≤
        2 * (covariantJetNormSq (I := I) (M := M) g 2 Y₁ +
          covariantJetNormSq (I := I) (M := M) g 2 Y₀) :=
      covariantJetNormSq_add_le (I := I) (M := M) g 2 Y₁ Y₀
    _ ≤ 2 * ((Ca * (Cp * R) * A) ^ 2 + (Ca * Q * A) ^ 2) := by
      gcongr
    _ ≤ (D * R * A + F * A) ^ 2 := by
      dsimp only [D, F]
      nlinarith [sq_nonneg (Ca * (Cp * R) * A),
        sq_nonneg (Ca * Q * A),
        mul_nonneg (mul_nonneg (mul_nonneg hCa hCp) hR) hA,
        mul_nonneg (mul_nonneg hCa hQ) hA]

theorem rhs_self_bg_correction_action_h2
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M)
    (Rcap : ℝ) (hRcap : 0 ≤ Rcap) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (T : SmoothCcTensor g 0 2)
        {δ : ℝ}, δ ≤ 1 / 3 → 0 ≤ δ →
        ∀ (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T) δ)
          (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g
              (0 : SmoothCcTensor g 0 2)) δ)
          {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ Rcap →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (operatorFieldApply (I := I) (M := M) g 2 2
              (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
                  g gB T hδ hδZ s -
                DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
                  g g T hδ hδZ s) T)‖ ≤
          D * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ *
            (1 + ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖) := by
  obtain ⟨C2, hC2, hjet2⟩ := hs2_low2 (I := I) (M := M) g 2
  obtain ⟨C3, hC3, hjet3⟩ := Analysis.Sobolev.TensorHilbert.CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) g 2 3
  obtain ⟨B0, B1, hB0, hB1, hcorr⟩ :=
    Background.Lifting.exists_lowOrderPathIntegrand_backgroundDifference_covariantJetNormSq_two_tame_bound (I := I) (M := M) hDim g gB
      (hδ₀ := (by norm_num : (1 : ℝ) / 3 < 1))
  obtain ⟨Ca, hCa, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g 0 2 2
  let R0 : ℝ := C2 * Rcap
  let D : ℝ := 3 * Analysis.Spectral.hsTwoJetC (Module.finrank ℝ E) * Ca * C2 *
    (B0 R0 + B1 R0 * C3)
  have hR0 : 0 ≤ R0 := mul_nonneg hC2 hRcap
  have hD : 0 ≤ D := by
    dsimp only [D]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (by norm_num) (Analysis.Spectral.hsTwoJetC_nonneg _)) hCa) hC2)
      (add_nonneg (hB0 R0 hR0) (mul_nonneg (hB1 R0 hR0) hC3))
  refine ⟨D, hD, ?_⟩
  intro T δ hδ_le hδ_nonneg hδ hδZ s hs hTcap
  let x : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let A : ℝ := B0 R0 + B1 R0 * (C3 * y)
  let Q : ℝ := Ca * A * (C2 * x)
  let Y : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 2 2
      (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
          g gB T hδ hδZ s -
        DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
          g g T hδ hδZ s) T
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hA : 0 ≤ A := add_nonneg (hB0 R0 hR0)
    (mul_nonneg (hB1 R0 hR0) (mul_nonneg hC3 hy))
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg hCa hA) (mul_nonneg hC2 hx)
  have hT2 : covariantJetNormSq (I := I) (M := M) g 2 T ≤ R0 ^ 2 := by
    exact (hjet2 T).trans (pow_le_pow_left₀ (mul_nonneg hC2 hx)
      (mul_le_mul_of_nonneg_left (by simpa only [x] using hTcap) hC2) 2)
  have hT3sum :
      ∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 ≤ (C3 * y) ^ 2 := by
    exact (Finset.sum_sq_le_sq_sum_of_nonneg
      (fun j _ => norm_nonneg (iteratedCovGrad (I := I) g 0 2 j T))).trans
        (pow_le_pow_left₀
          (Finset.sum_nonneg fun j _ =>
            norm_nonneg (iteratedCovGrad (I := I) g 0 2 j T))
          (by
            have h := hjet3 T
            have hthree : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
            rw [hthree] at h
            simpa only [y] using h) 2)
  have hcoeff :
      covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
              g gB T hδ hδZ s -
            DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
              g g T hδ hδZ s) ≤ A ^ 2 := by
    simpa only [covariantJetNormSq, Nat.reduceAdd, A, mul_assoc] using
      hcorr T hδ_le hδ_nonneg hδ hδZ R0 (C3 * y)
        hR0 (mul_nonneg hC3 hy) hT2 hT3sum s hs
  have hTlow : covariantJetNormSq (I := I) (M := M) g 2 T ≤ (C2 * x) ^ 2 :=
    hjet2 T
  have hY : covariantJetNormSq (I := I) (M := M) g 2 Y ≤ Q ^ 2 := by
    simpa only [Y, Q, operatorFieldComposition_zero_eq_operatorFieldApply] using
      happ
        (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
            g gB T hδ hδZ s -
          DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
            g g T hδ hδZ s)
        T A (C2 * x) hA (mul_nonneg hC2 hx) hcoeff hTlow
  have hsp := Analysis.Spectral.hs_two_norm_le_of_covariantJetNormSq_le (I := I) (M := M) g Y hQ hY
  change ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
    D * x * (1 + y)
  calc
    _ ≤ 3 * Analysis.Spectral.hsTwoJetC (Module.finrank ℝ E) * Q := hsp
    _ = 3 * Analysis.Spectral.hsTwoJetC (Module.finrank ℝ E) * Ca * C2 *
        (B0 R0 * x + B1 R0 * C3 * x * y) := by
      dsimp only [Q, A]
      ring
    _ ≤ D * x * (1 + y) := by
      dsimp only [D]
      let K : ℝ := 3 * Analysis.Spectral.hsTwoJetC (Module.finrank ℝ E) * Ca * C2
      have hK : 0 ≤ K := by
        dsimp only [K]
        exact mul_nonneg
          (mul_nonneg
            (mul_nonneg (by norm_num) (Analysis.Spectral.hsTwoJetC_nonneg _)) hCa) hC2
      have hcore : B0 R0 * x + B1 R0 * C3 * x * y ≤
          (B0 R0 + B1 R0 * C3) * x * (1 + y) := by
        nlinarith [mul_nonneg (hB0 R0 hR0) (mul_nonneg hx hy),
          mul_nonneg (mul_nonneg (hB1 R0 hR0) hC3) hx]
      calc
        3 * Analysis.Spectral.hsTwoJetC (Module.finrank ℝ E) * Ca * C2 *
              (B0 R0 * x + B1 R0 * C3 * x * y) =
            K * (B0 R0 * x + B1 R0 * C3 * x * y) := by rfl
        _ ≤ K * ((B0 R0 + B1 R0 * C3) * x * (1 + y)) :=
          mul_le_mul_of_nonneg_left hcore hK
        _ = 3 * Analysis.Spectral.hsTwoJetC (Module.finrank ℝ E) * Ca * C2 *
              (B0 R0 + B1 R0 * C3) * x * (1 + y) := by
          dsimp only [K]
          ring

private lemma add_mul_le_mul_one_add {a b t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    a + b * t ≤ (a + b) * (1 + t) := by
  calc
    a + b * t ≤ (a + b) + (a + b) * t :=
      add_le_add (le_add_of_nonneg_right hb)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) ht)
    _ = (a + b) * (1 + t) := by rw [mul_add, mul_one]

theorem ricciDeTurck_low_order_path_action_h2_bound
    (hDim : Module.finrank ℝ E = 3)
    (g gB : SmoothRiemannianMetric I M) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ}, 0 ≤ δ → δ ≤ 1 / 3 →
        ∀ (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g T) δ)
          (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g
              (0 : SmoothCcTensor g 0 2)) δ)
          {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (operatorFieldApply (I := I) (M := M) g 2 2
              (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
                  g gB T hδ hδZ s +
                metricPrincipalDefectCurvCoeff (I := I) g g) T)‖ ≤
          D * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ *
            (1 + ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2) := by
  obtain ⟨C2, hC2, hjet2⟩ := hs2_low2 (I := I) (M := M) g 2
  obtain ⟨C3, hC3, hjet3⟩ := Analysis.Sobolev.TensorHilbert.CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) g 2 3
  obtain ⟨K0, K2, hK0, hK2, hself⟩ :=
    Coefficients.selfLowJetQBackground (I := I) (M := M) hDim g gB
  obtain ⟨Ca, hCa, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g 0 2 2
  let Ks : ℝ := (K0 2 + K2 2 * C3 ^ 2) * (1 + C3 ^ 2)
  let Qs : ℝ := Real.sqrt Ks
  let Jc : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (metricPrincipalDefectCurvCoeff (I := I) g g)
  let Qc : ℝ := Real.sqrt Jc
  let Q : ℝ := Real.sqrt (2 * (Qs ^ 2 + Qc ^ 2))
  let D : ℝ := 3 * Analysis.Spectral.hsTwoJetC (Module.finrank ℝ E) * Ca * Q * C2
  have hKs : 0 ≤ Ks := by
    dsimp only [Ks]
    exact mul_nonneg
      (add_nonneg (hK0 2) (mul_nonneg (hK2 2) (sq_nonneg C3)))
      (add_nonneg (by norm_num) (sq_nonneg C3))
  have hQs : 0 ≤ Qs := Real.sqrt_nonneg _
  have hQs_sq : Qs ^ 2 = Ks := by
    simpa only [Qs] using Real.sq_sqrt hKs
  have hJc : 0 ≤ Jc :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQc : 0 ≤ Qc := Real.sqrt_nonneg _
  have hQc_sq : Qc ^ 2 = Jc := by
    simpa only [Qc] using Real.sq_sqrt hJc
  have hQ : 0 ≤ Q := Real.sqrt_nonneg _
  have hQ_sq : Q ^ 2 = 2 * (Qs ^ 2 + Qc ^ 2) := by
    simpa only [Q] using Real.sq_sqrt
      (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg Qs) (sq_nonneg Qc)))
  have hD : 0 ≤ D := by
    dsimp only [D]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (by norm_num) (Analysis.Spectral.hsTwoJetC_nonneg _)) hCa) hQ) hC2
  refine ⟨D, hD, ?_⟩
  intro T _hT δ hδ0 hδ_le hδ hδZ s hs
  let x : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  let S : SmoothCcTensor g 2 2 :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
      g gB T hδ hδZ s
  let C : SmoothCcTensor g 2 2 := metricPrincipalDefectCurvCoeff (I := I) g g
  let Y : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 2 2 (S + C) T
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hsum3 :
      ∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 ≤ (C3 * y) ^ 2 := by
    have hsq :
        ∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 ≤
          (∑ j ∈ Finset.range 4,
            ‖iteratedCovGrad (I := I) g 0 2 j T‖) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg
        (fun j _ => norm_nonneg (iteratedCovGrad (I := I) g 0 2 j T))
    calc
      _ ≤ (∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖) ^ 2 := hsq
      _ ≤ (C3 * y) ^ 2 := pow_le_pow_left₀
        (Finset.sum_nonneg fun j _ =>
          norm_nonneg (iteratedCovGrad (I := I) g 0 2 j T))
        (by
          have h := hjet3 T
          have hthree : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
          rw [hthree] at h
          simpa only [y] using h) 2
  have hshift :
      ∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 2 (1 + j) T‖ ^ 2 ≤
            (C3 * y) ^ 2 := by
    refine (show
      ∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 2 (1 + j) T‖ ^ 2 ≤
        ∑ j ∈ Finset.range 4,
          ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2 by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, Nat.reduceAdd]
      linarith only [sq_nonneg
        ‖iteratedCovGrad (I := I) g 0 2 0 T‖]).trans hsum3
  have hS : covariantJetNormSq (I := I) (M := M) g 2 S ≤
      (Qs * (1 + y ^ 2)) ^ 2 := by
    refine (hself T _hT hδ0 hδ_le hδ hδZ 2 s hs).trans ?_
    let U : ℝ := ∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 0 2 (1 + j) T‖ ^ 2
    let V : ℝ := ∑ j ∈ Finset.range 4,
      ‖iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2
    have hU : U ≤ (C3 * y) ^ 2 := by simpa only [U] using hshift
    have hV : V ≤ (C3 * y) ^ 2 := by simpa only [V] using hsum3
    have hU0 : 0 ≤ U := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hV0 : 0 ≤ V := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hfirst : K0 2 + K2 2 * U ≤
        (K0 2 + K2 2 * C3 ^ 2) * (1 + y ^ 2) := by
      calc
        K0 2 + K2 2 * U ≤ K0 2 + K2 2 * (C3 * y) ^ 2 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hU (hK2 2))
        _ = K0 2 + (K2 2 * C3 ^ 2) * y ^ 2 := by
          rw [mul_pow, ← mul_assoc]
        _ ≤ (K0 2 + K2 2 * C3 ^ 2) * (1 + y ^ 2) :=
          add_mul_le_mul_one_add (hK0 2)
            (mul_nonneg (hK2 2) (sq_nonneg C3)) (sq_nonneg y)
    have hsecond : 1 + V ≤ (1 + C3 ^ 2) * (1 + y ^ 2) := by
      calc
        1 + V ≤ 1 + (C3 * y) ^ 2 := add_le_add le_rfl hV
        _ ≤ (1 + C3 ^ 2) * (1 + y ^ 2) := by
          simpa only [mul_pow] using
            add_mul_le_mul_one_add (a := (1 : ℝ))
              (by norm_num) (sq_nonneg C3) (sq_nonneg y)
    rw [show (Qs * (1 + y ^ 2)) ^ 2 =
      Ks * (1 + y ^ 2) ^ 2 by rw [mul_pow, hQs_sq]]
    change (K0 2 + K2 2 * U) * (1 + V) ≤
      Ks * (1 + y ^ 2) ^ 2
    calc
      _ ≤ ((K0 2 + K2 2 * C3 ^ 2) * (1 + y ^ 2)) *
          ((1 + C3 ^ 2) * (1 + y ^ 2)) :=
        mul_le_mul hfirst hsecond (add_nonneg (by norm_num) hV0)
          (mul_nonneg
            (add_nonneg (hK0 2) (mul_nonneg (hK2 2) (sq_nonneg C3)))
            (add_nonneg (by norm_num) (sq_nonneg y)))
      _ = Ks * (1 + y ^ 2) ^ 2 := by
        dsimp only [Ks]
        ring
  have hC : covariantJetNormSq (I := I) (M := M) g 2 C ≤
      (Qc * (1 + y ^ 2)) ^ 2 := by
    dsimp only [C]
    change Jc ≤ (Qc * (1 + y ^ 2)) ^ 2
    rw [← hQc_sq]
    exact pow_le_pow_left₀ hQc
      (le_mul_of_one_le_right hQc (le_add_of_nonneg_right (sq_nonneg y))) 2
  have hSC : covariantJetNormSq (I := I) (M := M) g 2 (S + C) ≤
      (Q * (1 + y ^ 2)) ^ 2 := by
    refine (covariantJetNormSq_add_le (I := I) (M := M) g 2 S C).trans ?_
    calc
      2 * (covariantJetNormSq (I := I) (M := M) g 2 S +
          covariantJetNormSq (I := I) (M := M) g 2 C) ≤
          2 * ((Qs * (1 + y ^ 2)) ^ 2 +
            (Qc * (1 + y ^ 2)) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hS hC) (by norm_num)
      _ = (Q * (1 + y ^ 2)) ^ 2 := by
        calc
          2 * ((Qs * (1 + y ^ 2)) ^ 2 +
              (Qc * (1 + y ^ 2)) ^ 2) =
              2 * (Qs ^ 2 + Qc ^ 2) * (1 + y ^ 2) ^ 2 := by ring
          _ = Q ^ 2 * (1 + y ^ 2) ^ 2 := by rw [hQ_sq]
          _ = (Q * (1 + y ^ 2)) ^ 2 := by ring
  have hT2 : covariantJetNormSq (I := I) (M := M) g 2 T ≤ (C2 * x) ^ 2 := by
    simpa only [x] using hjet2 T
  have hY : covariantJetNormSq (I := I) (M := M) g 2 Y ≤
      (Ca * (Q * (1 + y ^ 2)) * (C2 * x)) ^ 2 := by
    simpa only [Y, operatorFieldComposition_zero_eq_operatorFieldApply] using
      happ (S + C) T (Q * (1 + y ^ 2)) (C2 * x)
        (mul_nonneg hQ (add_nonneg (by norm_num) (sq_nonneg y)))
        (mul_nonneg hC2 hx) hSC hT2
  have hsp := Analysis.Spectral.hs_two_norm_le_of_covariantJetNormSq_le (I := I) (M := M) g Y
    (mul_nonneg
      (mul_nonneg hCa
        (mul_nonneg hQ (add_nonneg (by norm_num) (sq_nonneg y))))
      (mul_nonneg hC2 hx)) hY
  change ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
    D * x * (1 + y ^ 2)
  calc
    _ ≤ 3 * Analysis.Spectral.hsTwoJetC (Module.finrank ℝ E) *
        (Ca * (Q * (1 + y ^ 2)) * (C2 * x)) := hsp
    _ = D * x * (1 + y ^ 2) := by
      dsimp only [D]
      ring

theorem ricciDeTurck_remainder_pairing_h4_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∀ {eta : ℝ}, 0 < eta →
      ∃ delta2 R2 : ℝ,
        0 < delta2 ∧ delta2 ≤ 1 / 3 ∧ 0 < R2 ∧ R2 ≤ 1 ∧
        ∀ g : SmoothRiemannianMetric I M,
          MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
          (∀ a : ℕ, a ≤ 3 →
            MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
          ∃ G : ℝ, 0 ≤ G ∧
            ∀ (T : SmoothCcTensor g 0 2)
              (_hTsymm : ∀ (x : M) (u v : TangentSpace I x),
                ccTensorBilin (I := I) g T x u v =
                  ccTensorBilin (I := I) g T x v u)
              {delta : ℝ}, delta ≤ delta2 → 0 ≤ delta →
              ∀ (hdelta : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
                  (ccTensorBilinSymm (I := I) g T) delta)
                (hdeltaZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
                  (ccTensorBilinSymm (I := I) g
                    (0 : SmoothCcTensor g 0 2)) delta)
                {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
              ∀ {R : ℝ}, 0 ≤ R → R ≤ R2 →
              ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
              let gs := metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s
              let R0 := Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.rhsDecomposition0 (I := I) (M := M) g gBase T
                hdelta hdeltaZ s
              let K0 := metricPrincipalDefectCurvCoeff (I := I) g g
              let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
              let HT := iteratedCovGrad (I := I) g 0 2 2 T
              let HLT := iteratedCovGrad (I := I) g 0 2 2 LT
              let Q : SmoothCcTensor g 0 2 → SmoothCcTensor g 2 2 := fun U =>
                Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
                  Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.ricciDecompositionPermutations Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.ricciDecompositionPairedPermutations Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionQ Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionEps s
              let Z := operatorFieldApply (I := I) (M := M) g 2 2 (Q T) T
              let Cross :=
                operatorFieldApply (I := I) (M := M) g 2 2 (Q LT) T +
                  operatorFieldApply (I := I) (M := M) g 2 2 (Q T) LT
              let PairComm :=
                oneMinusConnLapSmooth (I := I) g 0 2 Z -
                  operatorFieldApply (I := I) (M := M) g 2 2 (Q LT) T -
                  operatorFieldApply (I := I) (M := M) g 2 2 (Q T) LT + Z
              let C : SmoothCcTensor g 4 2 :=
                deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gs -
                  deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
              let J :=
                oneMinusConnLapSmooth (I := I) g 0 2
                    (operatorFieldApply (I := I) (M := M) g 2 2 (R0 + K0) T) +
                  PairComm +
                  (oneMinusConnLapSmooth (I := I) g 0 2
                      (operatorFieldApply (I := I) (M := M) g 4 2 C HT) -
                    operatorFieldApply (I := I) (M := M) g 4 2 C HLT) - Z
              let V := oneMinusConnLapSmooth (I := I) g 0 2 LT
              2 * |Analysis.Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
                    (J + Cross).toFun| ≤
                eta * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
                  G * (‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 +
                    ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4) := by
  intro eta heta
  obtain ⟨delta2, R2, hdelta2, hdelta2third, hR2, hR2one, hcenter⟩ :=
    RicciDeTurckPairing.edge_center_pairing_abs_of_carrier_bound (I := I) (M := M)
      hDim gBase hΛ heta
  refine ⟨delta2, R2, hdelta2, hdelta2third, hR2, hR2one, ?_⟩
  intro g hEq hjet
  obtain ⟨Gd, hGd, hcenterG⟩ := hcenter g hEq hjet
  obtain ⟨D, hD, hcarrier⟩ :=
    ricciDeTurck_low_order_path_action_h2_bound (I := I) (M := M) hDim g gBase
  let Gc : ℝ := (eta / 8)⁻¹ * D ^ 2
  let G : ℝ := Gc + Gd
  have hGc : 0 ≤ Gc := by
    dsimp only [Gc]
    exact mul_nonneg (inv_nonneg.mpr (by positivity)) (sq_nonneg D)
  have hG : 0 ≤ G := add_nonneg hGc hGd
  refine ⟨G, hG, ?_⟩
  intro T hTsymm delta hdelta_le hdelta0 hdelta hdeltaZ s hs
    R hR hRle hT2
  let A : SmoothCcTensor g 2 2 :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.pathIntegrand (I := I) (M := M)
        g gBase T hdelta hdeltaZ s +
      metricPrincipalDefectCurvCoeff (I := I) g g
  let Y : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 2 2 A T
  let y : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖
  have hdelta_third : delta ≤ 1 / 3 := hdelta_le.trans hdelta2third
  have hY := hcarrier T hTsymm hdelta0 hdelta_third
    hdelta hdeltaZ hs
  have hRone : R ≤ 1 := hRle.trans hR2one
  have hpair := DifferentialGeometry.Analysis.Estimates.fourth_order_energy_pairing_bound_of_h2_polynomial_bound
    (I := I) (M := M) g T Y (eta := eta / 4)
    (by positivity) hRone hT2 (by
      simpa only [A, Y] using hY)
  have hpair' :
      2 * |Analysis.Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2
          (oneMinusConnLapSmooth (I := I) g 0 2
            (oneMinusConnLapSmooth (I := I) g 0 2 T)).toFun
          (oneMinusConnLapSmooth (I := I) g 0 2 Y).toFun| ≤
        (eta / 4) *
            ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
          Gc * (y ^ 2 + y ^ 4) := by
    have heq : eta / 4 / 2 = eta / 8 := by ring
    simpa only [Gc, y, heq] using hpair
  have hassembled := hcenterG T hTsymm hdelta_le hdelta0
    hdelta hdeltaZ hs hR hRle hT2 (Lc := Gc * (y ^ 2 + y ^ 4)) (by
      simpa only [Y, A, y] using hpair')
  dsimp only at hassembled ⊢
  have hy4 : 0 ≤ y ^ 4 := by positivity
  calc
    _ ≤ eta * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
        Gc * (y ^ 2 + y ^ 4) + Gd * y ^ 2 := by
      simpa only [y] using hassembled
    _ ≤ eta * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
        G * (y ^ 2 + y ^ 4) := by
      dsimp only [G]
      nlinarith [mul_nonneg hGd hy4]

theorem ricciDeTurck_remainder_path_pairing_h4_uniform_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∀ {eta : ℝ}, 0 < eta →
      ∃ delta2 R2 : ℝ,
        0 < delta2 ∧ delta2 ≤ 1 / 3 ∧ 0 < R2 ∧ R2 ≤ 1 ∧
        ∀ g : SmoothRiemannianMetric I M,
          MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
          (∀ a : ℕ, a ≤ 3 →
            MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
          ∃ G : ℝ, 0 ≤ G ∧
            ∀ (T : SmoothCcTensor g 0 2)
              (_hTsymm : ∀ (x : M) (u v : TangentSpace I x),
                ccTensorBilin (I := I) g T x u v =
                  ccTensorBilin (I := I) g T x v u)
              {delta : ℝ}, delta ≤ delta2 → 0 ≤ delta →
              ∀ (hdelta_lt : delta < 1)
                (hdelta : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
                  (ccTensorBilinSymm (I := I) g T) delta)
                (hdeltaZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
                  (ccTensorBilinSymm (I := I) g
                    (0 : SmoothCcTensor g 0 2)) delta)
                {R : ℝ}, 0 ≤ R → R ≤ R2 →
              ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ R →
              let P0 := ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g gBase T 0
                hdelta_lt hdelta hdelta_lt hdeltaZ
              let P2 := rhsTopPathIntegral (I := I) (M := M) g T 0
                hdelta_lt hdelta hdelta_lt hdeltaZ
              let K0 := metricPrincipalDefectCurvCoeff (I := I) g g
              let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
              let HT := iteratedCovGrad (I := I) g 0 2 2 T
              let HLT := iteratedCovGrad (I := I) g 0 2 2 LT
              let B02 :=
                oneMinusConnLapSmooth (I := I) g 0 2
                    (operatorFieldApply (I := I) (M := M) g 2 2 P0 T) +
                  (oneMinusConnLapSmooth (I := I) g 0 2
                      (operatorFieldApply (I := I) (M := M) g 4 2 P2 HT) -
                    operatorFieldApply (I := I) (M := M) g 4 2 P2 HLT)
              let V := oneMinusConnLapSmooth (I := I) g 0 2 LT
              2 * |Analysis.Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
                    (B02 + operatorFieldApply (I := I) (M := M) g 2 2 K0 LT).toFun| ≤
                eta * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
                  G * (‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 +
                    ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4) := by
  intro eta heta
  obtain ⟨delta2, R2, hdelta2, hdelta2third, hR2, hR2one, hpoint⟩ :=
    ricciDeTurck_remainder_pairing_h4_uniform_bound (I := I) (M := M) hDim gBase hΛ heta
  refine ⟨delta2, R2, hdelta2, hdelta2third, hR2, hR2one, ?_⟩
  intro g hEq hjet
  obtain ⟨G, hG, hpointG⟩ := hpoint g hEq hjet
  refine ⟨G, hG, ?_⟩
  intro T hTsymm delta hdelta_le hdelta0 hdelta_lt hdelta hdeltaZ R hR hRle hT2
  let P0 := ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g gBase T 0
    hdelta_lt hdelta hdelta_lt hdeltaZ
  let P2 := rhsTopPathIntegral (I := I) (M := M) g T 0
    hdelta_lt hdelta hdelta_lt hdeltaZ
  let K0 := metricPrincipalDefectCurvCoeff (I := I) g g
  let LT := oneMinusConnLapSmooth (I := I) g 0 2 T
  let HT := iteratedCovGrad (I := I) g 0 2 2 T
  let HLT := iteratedCovGrad (I := I) g 0 2 2 LT
  let B02 :=
    oneMinusConnLapSmooth (I := I) g 0 2
        (operatorFieldApply (I := I) (M := M) g 2 2 P0 T) +
      (oneMinusConnLapSmooth (I := I) g 0 2
          (operatorFieldApply (I := I) (M := M) g 4 2 P2 HT) -
        operatorFieldApply (I := I) (M := M) g 4 2 P2 HLT)
  let V := oneMinusConnLapSmooth (I := I) g 0 2 LT
  let Js := fun s : ℝ =>
    let gs := metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s
    let R0s := Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.rhsDecomposition0 (I := I) (M := M) g gBase T hdelta hdeltaZ s
    let Qs := fun U : SmoothCcTensor g 0 2 =>
      Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
        Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.ricciDecompositionPermutations Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.ricciDecompositionPairedPermutations Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionQ Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionEps s
    let Zs := operatorFieldApply (I := I) (M := M) g 2 2 (Qs T) T
    let PairComms := oneMinusConnLapSmooth (I := I) g 0 2 Zs -
      operatorFieldApply (I := I) (M := M) g 2 2 (Qs LT) T -
      operatorFieldApply (I := I) (M := M) g 2 2 (Qs T) LT + Zs
    let Cs := deTurckMetricPrincipalDefectTotal (I := I) (M := M) g gs -
      deTurckMetricPrincipalDefectTotal (I := I) (M := M) g g
    oneMinusConnLapSmooth (I := I) g 0 2
        (operatorFieldApply (I := I) (M := M) g 2 2 (R0s + K0) T) +
      PairComms +
      (oneMinusConnLapSmooth (I := I) g 0 2
          (operatorFieldApply (I := I) (M := M) g 4 2 Cs HT) -
        operatorFieldApply (I := I) (M := M) g 4 2 Cs HLT) - Zs
  let Crosss := fun s : ℝ =>
    let Qs := fun U : SmoothCcTensor g 0 2 =>
      Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
        Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.ricciDecompositionPermutations Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.ricciDecompositionPairedPermutations Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionQ Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionEps s
    operatorFieldApply (I := I) (M := M) g 2 2 (Qs LT) T +
      operatorFieldApply (I := I) (M := M) g 2 2 (Qs T) LT
  let f : ℝ → ℝ := fun s => Inner.inner ℝ V (Js s + Crosss s)
  let Cb : ℝ :=
    eta * ‖ccTensorToHs (I := I) (M := M) g 2 (4 : ℝ) T‖ ^ 2 +
      G * (‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 2 +
        ‖ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) T‖ ^ 4)
  obtain ⟨hpair, hfInt⟩ :=
    Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.centeredPathPairing_eq_intervalIntegral_and_intervalIntegrable
      (I := I) (M := M) g gBase T V hTsymm hdelta_lt hdelta hdeltaZ
  have hfInt' : IntervalIntegrable f volume 0 1 := by
    simpa only [f, Js, Crosss, V, LT, HT, HLT, K0] using hfInt
  have hpointwise : ∀ s ∈ Set.Icc (0 : ℝ) 1, 2 * |f s| ≤ Cb := by
    intro s hs
    simpa only [f, Cb, Js, Crosss, V, LT, HT, HLT, K0,
      SmoothCcTensor.inner_def] using
      hpointG T hTsymm hdelta_le hdelta0 hdelta hdeltaZ hs hR hRle hT2
  have hmain : 2 * |∫ s in (0 : ℝ)..1, f s| ≤ Cb :=
    DifferentialGeometry.Analysis.Integration.Integral.two_mul_abs_intervalIntegral_le_of_pointwise_bound hfInt' hpointwise
  change 2 * |Analysis.Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
      (B02 + operatorFieldApply (I := I) (M := M) g 2 2 K0 LT).toFun| ≤ Cb
  calc
    2 * |Analysis.Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 V.toFun
        (B02 + operatorFieldApply (I := I) (M := M) g 2 2 K0 LT).toFun| =
        2 * |∫ s in (0 : ℝ)..1, f s| := by
      rw [← SmoothCcTensor.inner_def]
      generalize hleft : Inner.inner ℝ V
        (B02 + operatorFieldApply (I := I) (M := M) g 2 2 K0 LT) = lhs
        at hpair ⊢
      generalize hright : (∫ s in (0 : ℝ)..1, f s) = rhs at hpair ⊢
      exact congrArg (fun z : ℝ => 2 * |z|) hpair
    _ ≤ Cb := hmain

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing

end
