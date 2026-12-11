module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalPath.Decomposition
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.PrincipalTerm.TameBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.OperatorFieldApplicationSobolevBound
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Principal.OperatorFieldApplicationSobolevEstimates
public import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS.SobolevBounds

public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS
    DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS

section GeneralModel

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [T2Space M]
theorem lower_coeff_h1
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ₀ : SmoothCcTensor g 2 2) (Φ₁ : SmoothCcTensor g 3 2)
        (U : SmoothCcTensor g 0 2) (B₀ B₀' B₁ : ℝ),
        0 ≤ B₀ → 0 ≤ B₀' → 0 ≤ B₁ →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 2 2 x
              (Φ₀.toSection x) ≤ B₀ ^ 2) →
        ‖covGrad (I := I) (M := M) g 2 2 Φ₀‖ ≤ B₀' →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 3 2 x
              (Φ₁.toSection x) ≤ B₁ ^ 2) →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 3 2 j Φ₁‖ ^ 2) ≤ B₁ ^ 2 →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 Φ₀ U +
              DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 2 Φ₁
                (covGrad (I := I) (M := M) g 0 2 U))‖ ≤
          C * (B₀ + B₀' + B₁) *
            ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ := by
  obtain ⟨C₀, hC₀, hzero⟩ := operatorFieldApplication_c1_h2_h1 (I := I) (M := M) hDim g 2 2
  obtain ⟨C₁, hC₁, hone⟩ := operatorFieldApplication_h2_cov_h1 (I := I) (M := M) hDim g 1 2
  refine ⟨C₀ + C₁, add_nonneg hC₀ hC₁, ?_⟩
  intro Φ₀ Φ₁ U B₀ B₀' B₁ hB₀ hB₀' hB₁ hΦ₀ hΦ₀' hΦ₁ hΦ₁'
  have hzero' := hzero Φ₀ U B₀ B₀' hB₀ hB₀' hΦ₀ hΦ₀'
  have hone' := hone Φ₁ U B₁ hB₁ hΦ₁ hΦ₁'
  have hsum : 0 ≤ B₀ + B₀' + B₁ := by positivity
  have hnorm : 0 ≤
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ := norm_nonneg _
  rw [TensorHilbert.CovariantJet.ccTensorToHs_add]
  calc
    _ ≤
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 Φ₀ U)‖ +
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 2 Φ₁
              (covGrad (I := I) (M := M) g 0 2 U))‖ := norm_add_le _ _
    _ ≤ C₀ * (B₀ + B₀') *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ +
        C₁ * B₁ *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ :=
      add_le_add hzero' hone'
    _ ≤ C₀ * (B₀ + B₀' + B₁) *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ +
        C₁ * (B₀ + B₀' + B₁) *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hC₀) hnorm
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hC₁) hnorm
    _ = (C₀ + C₁) * (B₀ + B₀' + B₁) *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ := by ring

end GeneralModel

section GeneralJetModel

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [T2Space M] [SigmaCompactSpace M]

theorem lower_jet_h1
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ₀ : SmoothCcTensor g 2 2) (Φ₁ : SmoothCcTensor g 3 2)
        (U : SmoothCcTensor g 0 2) (A₀ A₁ : ℝ),
        0 ≤ A₀ → 0 ≤ A₁ →
        (∑ j ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g 2 2 j Φ₀‖ ^ 2) ≤ A₀ ^ 2 →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 3 2 j Φ₁‖ ^ 2) ≤ A₁ ^ 2 →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 Φ₀ U +
              DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 2 Φ₁
                (covGrad (I := I) (M := M) g 0 2 U))‖ ≤
          C * (A₀ + A₁) *
            ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ := by
  obtain ⟨C₀, hC₀, hzero⟩ := operator_field_application_h1_h2_to_h1_bound
    (I := I) (M := M) (hDim := hDim) (g := g) (r := 2) (c := 2)
  obtain ⟨C₁, hC₁, hone⟩ := operatorFieldApplication_h2_cov_h1
    (I := I) (M := M) (hDim := hDim) (g := g) (s := 1) (c := 2)
  obtain ⟨Cp, hCp, hp⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g 3 2
  let K : ℝ := 1 + Cp
  refine ⟨C₀ + C₁ * K, add_nonneg hC₀ (mul_nonneg hC₁ (by dsimp [K]; linarith)), ?_⟩
  intro Φ₀ Φ₁ U A₀ A₁ hA₀ hA₁ hΦ₀ hΦ₁
  have hK : 0 ≤ K := by dsimp [K]; linarith
  have hKone : 1 ≤ K := by dsimp [K]; linarith
  have hzero' := hzero Φ₀ U A₀ hA₀ hΦ₀
  have hrange :
      Finset.range (Module.finrank ℝ E / 2 + 2) = Finset.range 3 := by
    rw [hDim]
  have hpoint : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 3 2 x
          (Φ₁.toSection x) ≤ (K * A₁) ^ 2 := by
    intro x
    have hpx := hp Φ₁ x
    rw [hrange] at hpx
    calc
      riemannianFiberNormSq (I := I) (M := M) g 3 2 x
          (Φ₁.toSection x)
          ≤ Cp ^ 2 * (∑ j ∈ Finset.range 3,
              ‖iteratedCovGrad (I := I) g 3 2 j Φ₁‖ ^ 2) := hpx
      _ ≤ Cp ^ 2 * A₁ ^ 2 :=
        mul_le_mul_of_nonneg_left hΦ₁ (sq_nonneg Cp)
      _ = (Cp * A₁) ^ 2 := by ring
      _ ≤ (K * A₁) ^ 2 := by
        apply pow_le_pow_left₀ (mul_nonneg hCp hA₁)
        exact mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hA₁
  have hjet : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 3 2 j Φ₁‖ ^ 2) ≤ (K * A₁) ^ 2 := by
    refine hΦ₁.trans ?_
    have hA₁K : A₁ ≤ K * A₁ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hKone hA₁
    exact pow_le_pow_left₀ hA₁ hA₁K 2
  have hone' := hone Φ₁ U (K * A₁) (mul_nonneg hK hA₁) hpoint hjet
  have hnorm : 0 ≤
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ := norm_nonneg _
  rw [TensorHilbert.CovariantJet.ccTensorToHs_add]
  calc
    _ ≤
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 Φ₀ U)‖ +
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 2 Φ₁
              (covGrad (I := I) (M := M) g 0 2 U))‖ := norm_add_le _ _
    _ ≤ C₀ * A₀ *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ +
        C₁ * (K * A₁) *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ :=
      add_le_add hzero' hone'
    _ ≤ C₀ * (A₀ + A₁) *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ +
        (C₁ * K) * (A₀ + A₁) *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hC₀) hnorm
      · apply mul_le_mul_of_nonneg_right _ hnorm
        calc
          C₁ * (K * A₁) = (C₁ * K) * A₁ := by ring
          _ ≤ (C₁ * K) * (A₀ + A₁) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC₁ hK)
    _ = (C₀ + C₁ * K) * (A₀ + A₁) *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ := by ring

end GeneralJetModel

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem rem_h0_lip {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M) (D : DifferentialGeometry.Geometry.Metric.Convergence.LowRegularityCoefficientBounds)
    (hD : DifferentialGeometry.Geometry.Metric.Convergence.HasLowRegularityCoefficientBounds (I := I) gBase gSeq D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k₁ k₂ : ι,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
        ((Parabolic.DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
            Parabolic.DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)) -
          DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) gBase 0 2
            (Parabolic.RicciLinearization.ResidualCoefficient.metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
              Parabolic.RicciLinearization.ResidualCoefficient.metricCcTensor (I := I) (M := M) gBase (gSeq k₂)))‖ ≤
        C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ)
          (Parabolic.RicciLinearization.ResidualCoefficient.metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
            Parabolic.RicciLinearization.ResidualCoefficient.metricCcTensor (I := I) (M := M) gBase (gSeq k₂))‖ := by
  obtain ⟨Crhs, hCrhs, hrhs⟩ := Analysis.Parabolic.deTurckRHS_lipschitz_sobolev_zero (I := I) (M := M) gBase gSeq D hD
  refine ⟨Crhs + 1, add_nonneg hCrhs zero_le_one, ?_⟩
  intro k₁ k₂
  let U : SmoothCcTensor gBase 0 2 :=
    Parabolic.RicciLinearization.ResidualCoefficient.metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
      Parabolic.RicciLinearization.ResidualCoefficient.metricCcTensor (I := I) (M := M) gBase (gSeq k₂)
  let S : SmoothCcTensor gBase 0 2 :=
    Parabolic.DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
      Parabolic.DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)
  have hrhs' : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ) S‖ ≤
      Crhs * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖ := by
    simpa only [S, U] using hrhs k₁ k₂
  have hlap := Intrinsic.smoothCcToTensorHs_rawTensorConnLapSmooth_le
    (I := I) (M := M) gBase (0 : ℝ) U
  change ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) gBase 0 2 U)‖ ≤
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 ((0 : ℝ) + 2) U‖ at hlap
  have hlap' : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) gBase 0 2 U)‖ ≤
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖ := by
    have h02 : (0 : ℝ) + 2 = 2 := by norm_num
    rw [h02] at hlap
    exact hlap
  change ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
      (S - DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) gBase 0 2 U)‖ ≤
    (Crhs + 1) * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖
  have hsub : TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
        (S - DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) gBase 0 2 U) =
      TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ) S -
        TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) gBase 0 2 U) := by
    have hneg : TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
          (-DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) gBase 0 2 U) =
        -TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) gBase 0 2 U) := by
      rw [show -DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) gBase 0 2 U =
          (-1 : ℝ) • DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) gBase 0 2 U by simp,
        TensorHilbert.CovariantJet.ccTensorToHs_smul]
      simp
    rw [sub_eq_add_neg, TensorHilbert.CovariantJet.ccTensorToHs_add, hneg]
    rfl
  rw [hsub]
  calc
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ) S -
        TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) gBase 0 2 U)‖
        ≤ ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ) S‖ +
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) gBase 0 2 U)‖ := norm_sub_le _ _
    _ ≤ Crhs * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖ +
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖ :=
      add_le_add hrhs' hlap'
    _ = (Crhs + 1) *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖ := by ring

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
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (hδ'_lt : δ' < 1)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
        {R : ℝ} (_hR : 0 ≤ R) (_hRρ : R ≤ ρ)
        (_hT : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T‖ ≤ R)
        (_hT' : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T'‖ ≤ R)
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
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
          ((deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T
                hδ_lt hδ -
              deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T'
                hδ'_lt hδ') -
            DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 (T - T'))‖ ≤
          Ctop * R * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) (T - T')‖ +
            (Clow + Ccoef * (B₀ + B₀' + B₁)) *
              ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) (T - T')‖ := by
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
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ₀
            (iteratedCovGrad (I := I) g₀ 0 2 0 U) +
          DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2 Φ₁
            (iteratedCovGrad (I := I) g₀ 0 2 1 U) +
          DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂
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
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ₀ U +
          DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2 Φ₁
            (covGrad (I := I) (M := M) g₀ 0 2 U))‖ ≤
        Ccoef * (B₀ + B₀' + B₁) *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ := by
    apply hlower Φ₀ Φ₁ U B₀ B₀' B₁ hB₀ hB₀' hB₁
    · simpa only [Φ₀] using hΦ₀
    · simpa only [Φ₀] using hΦ₀'
    · simpa only [Φ₁] using hΦ₁
    · simpa only [Φ₁] using hΦ₁'
  have htop' :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂
            (iteratedCovGrad (I := I) g₀ 0 2 2 U) -
          DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 U)‖ ≤
        Ctop * R * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) U‖ +
          Clow * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ := by
    simpa only [U, Φ₂] using
      htop T T' hδ_lt hδ hδ'_lt hδ' hR hRρ hT hT' U
  rw [hpath]
  let Slow : SmoothCcTensor g₀ 0 2 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ₀ U +
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2 Φ₁
        (covGrad (I := I) (M := M) g₀ 0 2 U)
  let Stop : SmoothCcTensor g₀ 0 2 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂
        (iteratedCovGrad (I := I) g₀ 0 2 2 U) -
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 U
  have hsplit :
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ₀ U +
          DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2 Φ₁
            (covGrad (I := I) (M := M) g₀ 0 2 U) +
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂
            (iteratedCovGrad (I := I) g₀ 0 2 2 U)) -
          DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 U = Slow + Stop := by
    simp only [Slow, Stop]
    abel
  rw [hsplit, TensorHilbert.CovariantJet.ccTensorToHs_add]
  calc
    _ ≤ ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ) Slow‖ +
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ) Stop‖ := norm_add_le _ _
    _ ≤ Ccoef * (B₀ + B₀' + B₁) *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ +
        (Ctop * R * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) U‖ +
          Clow * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖) := by
      apply add_le_add
      · simpa only [Slow] using hlower'
      · simpa only [Stop] using htop'
    _ = Ctop * R * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) U‖ +
          (Clow + Ccoef * (B₀ + B₀' + B₁)) *
            ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ := by ring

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
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
        {δ' : ℝ} (hδ'_lt : δ' < 1)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
        {R : ℝ} (_hR : 0 ≤ R) (_hRρ : R ≤ ρ)
        (_hT : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T‖ ≤ R)
        (_hT' : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T'‖ ≤ R)
        (A₀ A₁ : ℝ) (_hA₀ : 0 ≤ A₀) (_hA₁ : 0 ≤ A₁)
        (_hΦ₀ : (∑ j ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g₀ 2 2 j
            (ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g₀ g_bg T T'
              hδ_lt hδ hδ'_lt hδ')‖ ^ 2) ≤ A₀ ^ 2)
        (_hΦ₁ : (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g₀ 3 2 j
            (ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g₀ g_bg T T'
              hδ_lt hδ hδ'_lt hδ')‖ ^ 2) ≤ A₁ ^ 2),
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
          ((deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T hδ_lt hδ -
              deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T' hδ'_lt hδ') -
            DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 (T - T'))‖ ≤
          Ctop * R * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) (T - T')‖ +
            (Clow + Ccoef * (A₀ + A₁)) *
              ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) (T - T')‖ := by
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
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ₀
            (iteratedCovGrad (I := I) g₀ 0 2 0 U) +
          DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2 Φ₁
            (iteratedCovGrad (I := I) g₀ 0 2 1 U) +
          DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂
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
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ₀ U +
          DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2 Φ₁
            (covGrad (I := I) (M := M) g₀ 0 2 U))‖ ≤
        Ccoef * (A₀ + A₁) *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ := by
    apply hlower Φ₀ Φ₁ U A₀ A₁ hA₀ hA₁
    · simpa only [Φ₀] using hΦ₀
    · simpa only [Φ₁] using hΦ₁
  have htop' :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂
            (iteratedCovGrad (I := I) g₀ 0 2 2 U) -
          DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 U)‖ ≤
        Ctop * R * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) U‖ +
          Clow * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ := by
    simpa only [U, Φ₂] using
      htop T T' hδ_lt hδ hδ'_lt hδ' hR hRρ hT hT' U
  rw [hpath]
  let Slow : SmoothCcTensor g₀ 0 2 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ₀ U +
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2 Φ₁
        (covGrad (I := I) (M := M) g₀ 0 2 U)
  let Stop : SmoothCcTensor g₀ 0 2 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂
        (iteratedCovGrad (I := I) g₀ 0 2 2 U) -
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 U
  have hsplit :
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2 Φ₀ U +
          DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 3 2 Φ₁
            (covGrad (I := I) (M := M) g₀ 0 2 U) +
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2 Φ₂
            (iteratedCovGrad (I := I) g₀ 0 2 2 U)) -
          DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 U = Slow + Stop := by
    simp only [Slow, Stop]
    abel
  rw [hsplit, TensorHilbert.CovariantJet.ccTensorToHs_add]
  calc
    _ ≤ ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ) Slow‖ +
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (1 : ℝ) Stop‖ := norm_add_le _ _
    _ ≤ Ccoef * (A₀ + A₁) *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ +
        (Ctop * R * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) U‖ +
          Clow * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖) := by
      apply add_le_add
      · simpa only [Slow] using hlower'
      · simpa only [Stop] using htop'
    _ = Ctop * R * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) U‖ +
          (Clow + Ccoef * (A₀ + A₁)) *
            ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) U‖ := by ring

end DifferentialGeometry.Analysis.Spectral
