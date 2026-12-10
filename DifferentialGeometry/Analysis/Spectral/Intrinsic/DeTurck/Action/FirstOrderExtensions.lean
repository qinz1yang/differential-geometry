module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.LowOrderDecomposition
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Interpolation
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCompactSupportDense
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Principal.OperatorFieldApplicationSecondOrderEstimates

@[expose] public section

noncomputable section



open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff RealInnerProductSpace BigOperators
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.Variational

namespace DifferentialGeometry.Analysis.Spectral

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

abbrev metricThirdOrderSobolev (g : SmoothRiemannianMetric I M) :=
  Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (3 : ℝ)

abbrev metricH2 (g : SmoothRiemannianMetric I M) :=
  Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (2 : ℝ)

abbrev metricH1 (g : SmoothRiemannianMetric I M) :=
  Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)

noncomputable def firstOrderActionCore
    (g : SmoothRiemannianMetric I M)
    (C₀ : SmoothCcTensor g 2 2) (C₁ : SmoothCcTensor g 3 2) (σ : ℝ) :
    SmoothCcTensor g 0 2 →ₗ[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ where
  toFun := fun W =>
    TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 σ
      (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W)
  map_add' := fun W V => by
    simp only [firstOrderCoefficientAction, iteratedCovGrad_add,
      DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.operatorFieldApplication_add_right, TensorHilbert.CovariantJet.ccTensorToHs_add]
    module
  map_smul' := fun c W => by
    simp only [RingHom.id_apply, firstOrderCoefficientAction,
      iteratedCovGrad_smul, DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.operatorFieldApplication_smul_right, TensorHilbert.CovariantJet.ccTensorToHs_add,
      TensorHilbert.CovariantJet.ccTensorToHs_smul, smul_add]

noncomputable def firstOrderActionThirdToSecondOrder
    (g : SmoothRiemannianMetric I M)
    (C₀ : SmoothCcTensor g 2 2) (C₁ : SmoothCcTensor g 3 2) :
    metricThirdOrderSobolev (I := I) (M := M) g →L[ℝ]
      metricH2 (I := I) (M := M) g :=
  (firstOrderActionCore (I := I) (M := M) g C₀ C₁ (2 : ℝ)).extendOfNorm
    (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ))

noncomputable def firstOrderActionSecondToFirstOrder
    (g : SmoothRiemannianMetric I M)
    (C₀ : SmoothCcTensor g 2 2) (C₁ : SmoothCcTensor g 3 2) :
    metricH2 (I := I) (M := M) g →L[ℝ]
      metricH1 (I := I) (M := M) g :=
  (firstOrderActionCore (I := I) (M := M) g C₀ C₁ (1 : ℝ)).extendOfNorm
    (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem covariantJetNormSq_two_iteratedCovGrad_le_three
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (W : SmoothCcTensor g 0 s) :
    covariantJetNormSq (I := I) (M := M) g 2
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s 1 W) ≤
      covariantJetNormSq (I := I) (M := M) g 3 W := by
  have h0 := iteratedCovGrad_comp_norm (I := I) (M := M) g s 1 0 W
  have h1 := iteratedCovGrad_comp_norm (I := I) (M := M) g s 1 1 W
  have h2 := iteratedCovGrad_comp_norm (I := I) (M := M) g s 1 2 W
  unfold covariantJetNormSq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.reduceAdd] at h0 h1 h2 ⊢
  rw [h0, h1, h2]
  nlinarith only [sq_nonneg ‖W‖]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem covariantJetNormSq_one_iteratedCovGrad_le_two
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (W : SmoothCcTensor g 0 s) :
    covariantJetNormSq (I := I) (M := M) g 1
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s 1 W) ≤
      covariantJetNormSq (I := I) (M := M) g 2 W := by
  have h0 := iteratedCovGrad_comp_norm (I := I) (M := M) g s 1 0 W
  have h1 := iteratedCovGrad_comp_norm (I := I) (M := M) g s 1 1 W
  unfold covariantJetNormSq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.reduceAdd] at h0 h1 ⊢
  rw [h0, h1]
  nlinarith only [sq_nonneg ‖W‖]

private theorem exists_firstOrderActionThirdToSecondOrderCore_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (C₀ : SmoothCcTensor g 2 2) (C₁ : SmoothCcTensor g 3 2)
        (W : SmoothCcTensor g 0 2),
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
            (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W)‖ ≤
          C * Real.sqrt
              (covariantJetNormSq (I := I) (M := M) g 2 C₀ +
                covariantJetNormSq (I := I) (M := M) g 2 C₁) *
            ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) W‖ := by
  obtain ⟨A0, hA0, hA0bound⟩ :=
    operatorFieldApplication_h2_h2_h2 (I := I) (M := M) hDim g 2 2
  obtain ⟨A1, hA1, hA1bound⟩ :=
    operatorFieldApplication_h2_h2_h2 (I := I) (M := M) hDim g 3 2
  obtain ⟨K, hK, hKbound⟩ :=
    exists_spectralSobolevNorm_le_of_covariantJetNormSq_le_sq (I := I) (M := M) g 2 2
  obtain ⟨J3, hJ3, hJ3bound⟩ :=
    exists_covariantJetNormSq_le_spectralSobolevNorm_sq (I := I) (M := M) g 2 3
  let C : ℝ := K * (2 * (A0 + A1)) * J3
  have hC : 0 ≤ C := by
    simp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro C₀ C₁ W
  let B : ℝ := Real.sqrt
    (covariantJetNormSq (I := I) (M := M) g 2 C₀ +
      covariantJetNormSq (I := I) (M := M) g 2 C₁)
  let D : ℝ := J3 * ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) W‖
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hD : 0 ≤ D := mul_nonneg hJ3 (norm_nonneg _)
  have hJ : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2 C₀ +
      covariantJetNormSq (I := I) (M := M) g 2 C₁ :=
    add_nonneg (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g C₀)
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g C₁)
  have hBsq : B ^ 2 = covariantJetNormSq (I := I) (M := M) g 2 C₀ +
      covariantJetNormSq (I := I) (M := M) g 2 C₁ := by
    simpa only [B] using Real.sq_sqrt hJ
  have hC0 : covariantJetNormSq (I := I) (M := M) g 2 C₀ ≤ B ^ 2 := by
    rw [hBsq]
    exact le_add_of_nonneg_right
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g C₁)
  have hC1 : covariantJetNormSq (I := I) (M := M) g 2 C₁ ≤ B ^ 2 := by
    rw [hBsq]
    exact le_add_of_nonneg_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g C₀)
  have hW3 : covariantJetNormSq (I := I) (M := M) g 3 W ≤ D ^ 2 := by
    simpa only [D, mul_pow, ccToHsLin_apply, Nat.cast_ofNat] using hJ3bound W
  have hW : covariantJetNormSq (I := I) (M := M) g 2 W ≤ D ^ 2 :=
    (covariantJetNormSq_mono (I := I) (M := M) g (by omega : 2 ≤ 3) W).trans hW3
  have hGW : covariantJetNormSq (I := I) (M := M) g 2
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W) ≤ D ^ 2 :=
    (covariantJetNormSq_two_iteratedCovGrad_le_three (I := I) (M := M) g W).trans hW3
  have hY0 : covariantJetNormSq (I := I) (M := M) g 2
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 C₀ W) ≤
        (A0 * B * D) ^ 2 := by
    simpa only [covariantJetNormSq, Nat.reduceAdd] using
      hA0bound C₀ W B D hB hD
        (by simpa only [covariantJetNormSq, Nat.reduceAdd] using hC0)
        (by simpa only [covariantJetNormSq, Nat.reduceAdd] using hW)
  have hY1 : covariantJetNormSq (I := I) (M := M) g 2
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 2 C₁
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W)) ≤
        (A1 * B * D) ^ 2 := by
    simpa only [covariantJetNormSq, Nat.reduceAdd] using
      hA1bound C₁ (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W) B D hB hD
        (by simpa only [covariantJetNormSq, Nat.reduceAdd] using hC1)
        (by simpa only [covariantJetNormSq, Nat.reduceAdd] using hGW)
  have hcoef : 2 * (A0 ^ 2 + A1 ^ 2) ≤ (2 * (A0 + A1)) ^ 2 := by
    nlinarith only [mul_nonneg hA0 hA1]
  have hraw :
      covariantJetNormSq (I := I) (M := M) g 2
          (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W) ≤
        (2 * (A0 + A1) * B * D) ^ 2 := by
    rw [firstOrderCoefficientAction]
    calc
      covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 C₀ W +
            DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 2 C₁
              (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W)) ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2
              (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 C₀ W) +
            covariantJetNormSq (I := I) (M := M) g 2
              (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 2 C₁
                (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W))) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 2 _ _
      _ ≤ 2 * ((A0 * B * D) ^ 2 + (A1 * B * D) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hY0 hY1) (by norm_num)
      _ = (2 * (A0 ^ 2 + A1 ^ 2)) * (B * D) ^ 2 := by ring
      _ ≤ (2 * (A0 + A1)) ^ 2 * (B * D) ^ 2 :=
        mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      _ = (2 * (A0 + A1) * B * D) ^ 2 := by ring
  have hQ : 0 ≤ 2 * (A0 + A1) * B * D := by positivity
  have hout := hKbound
    (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W)
    (2 * (A0 + A1) * B * D) hQ hraw
  calc
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W)‖ ≤
        K * (2 * (A0 + A1) * B * D) := hout
    _ = C * B * ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) W‖ := by
      simp only [C, D]
      ring

private theorem exists_firstOrderActionSecondToFirstOrderCore_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (C₀ : SmoothCcTensor g 2 2) (C₁ : SmoothCcTensor g 3 2)
        (W : SmoothCcTensor g 0 2),
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
            (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W)‖ ≤
          C * Real.sqrt
              (covariantJetNormSq (I := I) (M := M) g 2 C₀ +
                covariantJetNormSq (I := I) (M := M) g 2 C₁) *
            ‖ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) W‖ := by
  obtain ⟨B0, hB0, hB0bound⟩ :=
    exists_sobolev_norm_comp_le_of_h2_h1 (I := I) (M := M) hDim g 0 2 2
  obtain ⟨B1, hB1, hB1bound⟩ :=
    exists_sobolev_norm_comp_le_of_h2_h1 (I := I) (M := M) hDim g 0 3 2
  obtain ⟨K, hK, hKbound⟩ :=
    exists_spectralSobolevNorm_le_of_covariantJetNormSq_le_sq (I := I) (M := M) g 2 1
  obtain ⟨J2, hJ2, hJ2bound⟩ :=
    exists_covariantJetNormSq_le_spectralSobolevNorm_sq (I := I) (M := M) g 2 2
  let C : ℝ := K * (2 * (B0 + B1)) * J2
  have hC : 0 ≤ C := by
    simp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro C₀ C₁ W
  let B : ℝ := Real.sqrt
    (covariantJetNormSq (I := I) (M := M) g 2 C₀ +
      covariantJetNormSq (I := I) (M := M) g 2 C₁)
  let D : ℝ := J2 * ‖ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) W‖
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hD : 0 ≤ D := mul_nonneg hJ2 (norm_nonneg _)
  have hJ : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2 C₀ +
      covariantJetNormSq (I := I) (M := M) g 2 C₁ :=
    add_nonneg (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g C₀)
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g C₁)
  have hBsq : B ^ 2 = covariantJetNormSq (I := I) (M := M) g 2 C₀ +
      covariantJetNormSq (I := I) (M := M) g 2 C₁ := by
    simpa only [B] using Real.sq_sqrt hJ
  have hC0 : covariantJetNormSq (I := I) (M := M) g 2 C₀ ≤ B ^ 2 := by
    rw [hBsq]
    exact le_add_of_nonneg_right
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g C₁)
  have hC1 : covariantJetNormSq (I := I) (M := M) g 2 C₁ ≤ B ^ 2 := by
    rw [hBsq]
    exact le_add_of_nonneg_left
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g C₀)
  have hW : covariantJetNormSq (I := I) (M := M) g 2 W ≤ D ^ 2 := by
    simpa only [D, mul_pow, ccToHsLin_apply, Nat.cast_ofNat] using hJ2bound W
  have hW1 : covariantJetNormSq (I := I) (M := M) g 1 W ≤ D ^ 2 :=
    (covariantJetNormSq_mono (I := I) (M := M) g (by omega : 1 ≤ 2) W).trans hW
  have hGW : covariantJetNormSq (I := I) (M := M) g 1
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W) ≤ D ^ 2 :=
    (covariantJetNormSq_one_iteratedCovGrad_le_two (I := I) (M := M) g W).trans hW
  let Y0 : SmoothCcTensor g 0 2 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 C₀ W
  let Y1 : SmoothCcTensor g 0 2 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 2 C₁
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W)
  have hY0norm :
      ‖(⟨Y0⟩ : SmoothCcTensorH1 g 0 2)‖ ≤ B0 * B * D := by
    simpa only [Y0, DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply] using
      hB0bound C₀ W B D hB hD
        (by simpa only [covariantJetNormSq, Nat.reduceAdd] using hC0)
        (by simpa only [covariantJetNormSq, Nat.reduceAdd] using hW1)
  have hY1norm :
      ‖(⟨Y1⟩ : SmoothCcTensorH1 g 0 2)‖ ≤ B1 * B * D := by
    simpa only [Y1, DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply] using
      hB1bound C₁ (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W) B D hB hD
        (by simpa only [covariantJetNormSq, Nat.reduceAdd] using hC1)
        (by simpa only [covariantJetNormSq, Nat.reduceAdd] using hGW)
  have hY0 : covariantJetNormSq (I := I) (M := M) g 1 Y0 ≤
      (B0 * B * D) ^ 2 := by
    have hsq := pow_le_pow_left₀
      (norm_nonneg (⟨Y0⟩ : SmoothCcTensorH1 g 0 2)) hY0norm 2
    rw [h1_norm_sq_jet (I := I) (M := M) g 0 2 Y0] at hsq
    simpa only [covariantJetNormSq, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.reduceAdd,
      DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero, DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_succ] using hsq
  have hY1 : covariantJetNormSq (I := I) (M := M) g 1 Y1 ≤
      (B1 * B * D) ^ 2 := by
    have hsq := pow_le_pow_left₀
      (norm_nonneg (⟨Y1⟩ : SmoothCcTensorH1 g 0 2)) hY1norm 2
    rw [h1_norm_sq_jet (I := I) (M := M) g 0 2 Y1] at hsq
    simpa only [covariantJetNormSq, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.reduceAdd,
      DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero, DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_succ] using hsq
  have hcoef : 2 * (B0 ^ 2 + B1 ^ 2) ≤ (2 * (B0 + B1)) ^ 2 := by
    nlinarith only [mul_nonneg hB0 hB1]
  have hraw :
      covariantJetNormSq (I := I) (M := M) g 1
          (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W) ≤
        (2 * (B0 + B1) * B * D) ^ 2 := by
    rw [firstOrderCoefficientAction]
    change covariantJetNormSq (I := I) (M := M) g 1 (Y0 + Y1) ≤ _
    calc
      covariantJetNormSq (I := I) (M := M) g 1 (Y0 + Y1) ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 1 Y0 +
            covariantJetNormSq (I := I) (M := M) g 1 Y1) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 1 Y0 Y1
      _ ≤ 2 * ((B0 * B * D) ^ 2 + (B1 * B * D) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hY0 hY1) (by norm_num)
      _ = (2 * (B0 ^ 2 + B1 ^ 2)) * (B * D) ^ 2 := by ring
      _ ≤ (2 * (B0 + B1)) ^ 2 * (B * D) ^ 2 :=
        mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      _ = (2 * (B0 + B1) * B * D) ^ 2 := by ring
  have hQ : 0 ≤ 2 * (B0 + B1) * B * D := by positivity
  have hout := hKbound
    (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W)
    (2 * (B0 + B1) * B * D) hQ hraw
  calc
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
        (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W)‖ ≤
        K * (2 * (B0 + B1) * B * D) := by
      have hcast : ((1 : ℕ) : ℝ) = (1 : ℝ) := by norm_num
      rw [hcast] at hout
      exact hout
    _ = C * B * ‖ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) W‖ := by
      simp only [C, D]
      ring

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem firstOrderCoefficientAction_sub
    (g : SmoothRiemannianMetric I M)
    (C₀ D₀ : SmoothCcTensor g 2 2) (C₁ D₁ : SmoothCcTensor g 3 2)
    (W : SmoothCcTensor g 0 2) :
    firstOrderCoefficientAction (I := I) (M := M) g
        (C₀ - D₀) (C₁ - D₁) W =
      firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W -
        firstOrderCoefficientAction (I := I) (M := M) g D₀ D₁ W := by
  simp only [firstOrderCoefficientAction, DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.operatorFieldApplication_sub_left]
  module

theorem firstOrderActionThirdToSecondOrder_apply_ccTensorToHs
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    (C₀ : SmoothCcTensor g 2 2) (C₁ : SmoothCcTensor g 3 2)
    (W : SmoothCcTensor g 0 2) :
    firstOrderActionThirdToSecondOrder (I := I) (M := M) g C₀ C₁
        (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) W) =
      TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
        (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W) := by
  obtain ⟨C, _hC, hbound⟩ :=
    exists_firstOrderActionThirdToSecondOrderCore_bound (I := I) (M := M) hDim g
  let B : ℝ := Real.sqrt
    (covariantJetNormSq (I := I) (M := M) g 2 C₀ +
      covariantJetNormSq (I := I) (M := M) g 2 C₁)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hdense := ccToHsLin_dense (I := I) (M := M) g 2 (by positivity : (0 : ℝ) ≤ 3)
  change
    ((firstOrderActionCore (I := I) (M := M) g C₀ C₁ (2 : ℝ)).extendOfNorm
        (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ)))
        ((ccToHsLin (I := I) (M := M) g 2 (3 : ℝ)) W) =
      (firstOrderActionCore (I := I) (M := M) g C₀ C₁ (2 : ℝ)) W
  apply LinearMap.extendOfNorm_eq hdense
  refine ⟨C * B, ?_⟩
  intro V
  change ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
    (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ V)‖ ≤
      (C * B) * ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) V‖
  simpa only [mul_assoc] using hbound C₀ C₁ V

private theorem firstOrderActionSecondToFirstOrder_apply_ccTensorToHs
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    (C₀ : SmoothCcTensor g 2 2) (C₁ : SmoothCcTensor g 3 2)
    (W : SmoothCcTensor g 0 2) :
    firstOrderActionSecondToFirstOrder (I := I) (M := M) g C₀ C₁
        (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) W) =
      TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
        (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W) := by
  obtain ⟨C, _hC, hbound⟩ :=
    exists_firstOrderActionSecondToFirstOrderCore_bound (I := I) (M := M) hDim g
  let B : ℝ := Real.sqrt
    (covariantJetNormSq (I := I) (M := M) g 2 C₀ +
      covariantJetNormSq (I := I) (M := M) g 2 C₁)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hdense := ccToHsLin_dense (I := I) (M := M) g 2 (by positivity : (0 : ℝ) ≤ 2)
  change
    ((firstOrderActionCore (I := I) (M := M) g C₀ C₁ (1 : ℝ)).extendOfNorm
        (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ)))
        ((ccToHsLin (I := I) (M := M) g 2 (2 : ℝ)) W) =
      (firstOrderActionCore (I := I) (M := M) g C₀ C₁ (1 : ℝ)) W
  apply LinearMap.extendOfNorm_eq hdense
  refine ⟨C * B, ?_⟩
  intro V
  change ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
    (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ V)‖ ≤
      (C * B) * ‖ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) V‖
  simpa only [mul_assoc] using hbound C₀ C₁ V

private theorem firstOrderActionThirdToSecondOrder_sub
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    (C₀ D₀ : SmoothCcTensor g 2 2) (C₁ D₁ : SmoothCcTensor g 3 2) :
    firstOrderActionThirdToSecondOrder (I := I) (M := M) g C₀ C₁ -
        firstOrderActionThirdToSecondOrder (I := I) (M := M) g D₀ D₁ =
      firstOrderActionThirdToSecondOrder (I := I) (M := M) g
        (C₀ - D₀) (C₁ - D₁) := by
  let L := firstOrderActionThirdToSecondOrder (I := I) (M := M) g C₀ C₁ -
    firstOrderActionThirdToSecondOrder (I := I) (M := M) g D₀ D₁
  let P := firstOrderActionThirdToSecondOrder (I := I) (M := M) g
    (C₀ - D₀) (C₁ - D₁)
  have hdense : DenseRange (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)
  have hfun : (L : _ → _) = P :=
    hdense.equalizer L.continuous P.continuous (by
      funext W
      simp only [Function.comp_apply, L, P, ccToHsLin_apply,
        sub_apply]
      rw [firstOrderActionThirdToSecondOrder_apply_ccTensorToHs (I := I) (M := M) hDim g C₀ C₁ W,
        firstOrderActionThirdToSecondOrder_apply_ccTensorToHs (I := I) (M := M) hDim g D₀ D₁ W,
        firstOrderActionThirdToSecondOrder_apply_ccTensorToHs (I := I) (M := M) hDim g
          (C₀ - D₀) (C₁ - D₁) W,
        firstOrderCoefficientAction_sub (I := I) (M := M) g C₀ D₀ C₁ D₁ W]
      simpa only [ccToHsLin_apply] using
        (map_sub (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ))
          (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W)
          (firstOrderCoefficientAction (I := I) (M := M) g D₀ D₁ W)).symm)
  apply ContinuousLinearMap.ext
  intro W
  exact congrFun hfun W

private theorem firstOrderActionSecondToFirstOrder_sub
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    (C₀ D₀ : SmoothCcTensor g 2 2) (C₁ D₁ : SmoothCcTensor g 3 2) :
    firstOrderActionSecondToFirstOrder (I := I) (M := M) g C₀ C₁ -
        firstOrderActionSecondToFirstOrder (I := I) (M := M) g D₀ D₁ =
      firstOrderActionSecondToFirstOrder (I := I) (M := M) g
        (C₀ - D₀) (C₁ - D₁) := by
  let L := firstOrderActionSecondToFirstOrder (I := I) (M := M) g C₀ C₁ -
    firstOrderActionSecondToFirstOrder (I := I) (M := M) g D₀ D₁
  let P := firstOrderActionSecondToFirstOrder (I := I) (M := M) g
    (C₀ - D₀) (C₁ - D₁)
  have hdense : DenseRange (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)
  have hfun : (L : _ → _) = P :=
    hdense.equalizer L.continuous P.continuous (by
      funext W
      simp only [Function.comp_apply, L, P, ccToHsLin_apply,
        sub_apply]
      rw [firstOrderActionSecondToFirstOrder_apply_ccTensorToHs (I := I) (M := M) hDim g C₀ C₁ W,
        firstOrderActionSecondToFirstOrder_apply_ccTensorToHs (I := I) (M := M) hDim g D₀ D₁ W,
        firstOrderActionSecondToFirstOrder_apply_ccTensorToHs (I := I) (M := M) hDim g
          (C₀ - D₀) (C₁ - D₁) W,
        firstOrderCoefficientAction_sub (I := I) (M := M) g C₀ D₀ C₁ D₁ W]
      simpa only [ccToHsLin_apply] using
        (map_sub (ccToHsLin (I := I) (M := M) g 2 (1 : ℝ))
          (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W)
          (firstOrderCoefficientAction (I := I) (M := M) g D₀ D₁ W)).symm)
  apply ContinuousLinearMap.ext
  intro W
  exact congrFun hfun W

theorem firstOrderAction_continuous_extension_and_lipschitz
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (C₀ D₀ : SmoothCcTensor g 2 2) (C₁ D₁ : SmoothCcTensor g 3 2) (R : ℝ),
        0 ≤ R →
        covariantJetNormSq (I := I) (M := M) g 2 (C₀ - D₀) +
            covariantJetNormSq (I := I) (M := M) g 2 (C₁ - D₁) ≤ R ^ 2 →
        ‖firstOrderActionThirdToSecondOrder (I := I) (M := M) g C₀ C₁ -
            firstOrderActionThirdToSecondOrder (I := I) (M := M) g D₀ D₁‖ ≤ C * R ∧
        ‖firstOrderActionSecondToFirstOrder (I := I) (M := M) g C₀ C₁ -
            firstOrderActionSecondToFirstOrder (I := I) (M := M) g D₀ D₁‖ ≤ C * R := by
  obtain ⟨Chi, hChi, hboundHi⟩ :=
    exists_firstOrderActionThirdToSecondOrderCore_bound (I := I) (M := M) hDim g
  obtain ⟨Clo, hClo, hboundLo⟩ :=
    exists_firstOrderActionSecondToFirstOrderCore_bound (I := I) (M := M) hDim g
  let C : ℝ := max Chi Clo
  have hC : 0 ≤ C := le_max_of_le_left hChi
  refine ⟨C, hC, ?_⟩
  intro C₀ D₀ C₁ D₁ R hR hcoeff
  let E₀ : SmoothCcTensor g 2 2 := C₀ - D₀
  let E₁ : SmoothCcTensor g 3 2 := C₁ - D₁
  let B : ℝ := Real.sqrt
    (covariantJetNormSq (I := I) (M := M) g 2 E₀ +
      covariantJetNormSq (I := I) (M := M) g 2 E₁)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hBsq : B ^ 2 =
      covariantJetNormSq (I := I) (M := M) g 2 E₀ +
        covariantJetNormSq (I := I) (M := M) g 2 E₁ := by
    simpa only [B] using Real.sq_sqrt (add_nonneg
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g E₀)
      (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g E₁))
  have hBle : B ≤ R := by
    apply (Real.sqrt_le_left hR).mpr
    simpa only [E₀, E₁] using hcoeff
  have hHiCore : ∀ W : SmoothCcTensor g 0 2,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
          (firstOrderCoefficientAction (I := I) (M := M) g E₀ E₁ W)‖ ≤
        C * R * ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) W‖ := by
    intro W
    calc
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
          (firstOrderCoefficientAction (I := I) (M := M) g E₀ E₁ W)‖ ≤
          Chi * B * ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) W‖ :=
        hboundHi E₀ E₁ W
      _ ≤ C * R * ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) W‖ := by
        gcongr
        exact le_max_left _ _
  have hLoCore : ∀ W : SmoothCcTensor g 0 2,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
          (firstOrderCoefficientAction (I := I) (M := M) g E₀ E₁ W)‖ ≤
        C * R * ‖ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) W‖ := by
    intro W
    calc
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
          (firstOrderCoefficientAction (I := I) (M := M) g E₀ E₁ W)‖ ≤
          Clo * B * ‖ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) W‖ :=
        hboundLo E₀ E₁ W
      _ ≤ C * R * ‖ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) W‖ := by
        gcongr
        exact le_max_right _ _
  have hdense3 : DenseRange (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)
  have hdense2 : DenseRange (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)
  have hHi : ‖firstOrderActionThirdToSecondOrder (I := I) (M := M) g E₀ E₁‖ ≤ C * R := by
    unfold firstOrderActionThirdToSecondOrder
    apply LinearMap.opNorm_extendOfNorm_le hdense3 (mul_nonneg hC hR)
    intro W
    change ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
      (firstOrderCoefficientAction (I := I) (M := M) g E₀ E₁ W)‖ ≤
        (C * R) * ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) W‖
    simpa only [mul_assoc] using hHiCore W
  have hLo : ‖firstOrderActionSecondToFirstOrder (I := I) (M := M) g E₀ E₁‖ ≤ C * R := by
    unfold firstOrderActionSecondToFirstOrder
    apply LinearMap.opNorm_extendOfNorm_le hdense2 (mul_nonneg hC hR)
    intro W
    change ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
      (firstOrderCoefficientAction (I := I) (M := M) g E₀ E₁ W)‖ ≤
        (C * R) * ‖ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) W‖
    simpa only [mul_assoc] using hLoCore W
  constructor
  · rw [firstOrderActionThirdToSecondOrder_sub (I := I) (M := M) hDim g C₀ D₀ C₁ D₁]
    exact hHi
  · rw [firstOrderActionSecondToFirstOrder_sub (I := I) (M := M) hDim g C₀ D₀ C₁ D₁]
    exact hLo

theorem firstOrderAction_operatorNorm_le_sqrt
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (C₀ : SmoothCcTensor g 2 2) (C₁ : SmoothCcTensor g 3 2) (Q : ℝ),
        0 ≤ Q →
        (∀ W : SmoothCcTensor g 0 2,
          covariantJetNormSq (I := I) (M := M) g 2
              (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W) ≤
            Q * covariantJetNormSq (I := I) (M := M) g 3 W) →
        (∀ W : SmoothCcTensor g 0 2,
          covariantJetNormSq (I := I) (M := M) g 1
              (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W) ≤
            Q * covariantJetNormSq (I := I) (M := M) g 2 W) →
        ‖firstOrderActionThirdToSecondOrder (I := I) (M := M) g C₀ C₁‖ ≤
            C * Real.sqrt Q ∧
        ‖firstOrderActionSecondToFirstOrder (I := I) (M := M) g C₀ C₁‖ ≤
            C * Real.sqrt Q := by
  obtain ⟨K2, hK2, hK2bound⟩ :=
    exists_spectralSobolevNorm_le_of_covariantJetNormSq_le_sq (I := I) (M := M) g 2 2
  obtain ⟨K1, hK1, hK1bound⟩ :=
    exists_spectralSobolevNorm_le_of_covariantJetNormSq_le_sq (I := I) (M := M) g 2 1
  obtain ⟨J3, hJ3, hJ3bound⟩ :=
    exists_covariantJetNormSq_le_spectralSobolevNorm_sq (I := I) (M := M) g 2 3
  obtain ⟨J2, hJ2, hJ2bound⟩ :=
    exists_covariantJetNormSq_le_spectralSobolevNorm_sq (I := I) (M := M) g 2 2
  let C : ℝ := max (K2 * J3) (K1 * J2)
  have hC : 0 ≤ C := by
    simp only [C]
    exact le_max_of_le_left (mul_nonneg hK2 hJ3)
  refine ⟨C, hC, ?_⟩
  intro C₀ C₁ Q hQ hHi hLo
  have hQsqrt : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg _
  have hdense3 : DenseRange (ccToHsLin (I := I) (M := M) g 2 (3 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)
  have hdense2 : DenseRange (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)
  have hHiNorm :
      ‖firstOrderActionThirdToSecondOrder (I := I) (M := M) g C₀ C₁‖ ≤
        (K2 * J3) * Real.sqrt Q := by
    unfold firstOrderActionThirdToSecondOrder
    apply LinearMap.opNorm_extendOfNorm_le hdense3
      (mul_nonneg (mul_nonneg hK2 hJ3) hQsqrt)
    intro W
    let D : ℝ := J3 * ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) W‖
    have hD : 0 ≤ D := mul_nonneg hJ3 (norm_nonneg _)
    have hW3 : covariantJetNormSq (I := I) (M := M) g 3 W ≤ D ^ 2 := by
      simpa only [D, mul_pow, ccToHsLin_apply, Nat.cast_ofNat] using hJ3bound W
    have hQ2 : 0 ≤ Real.sqrt Q * D := mul_nonneg hQsqrt hD
    have hA : covariantJetNormSq (I := I) (M := M) g 2
        (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W) ≤
          (Real.sqrt Q * D) ^ 2 := by
      calc
        covariantJetNormSq (I := I) (M := M) g 2
            (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W) ≤
            Q * covariantJetNormSq (I := I) (M := M) g 3 W := hHi W
        _ ≤ Q * D ^ 2 := mul_le_mul_of_nonneg_left hW3 hQ
        _ = (Real.sqrt Q * D) ^ 2 := by
          have hQsq : (Real.sqrt Q) ^ 2 = Q := Real.sq_sqrt hQ
          calc
            Q * D ^ 2 = (Real.sqrt Q) ^ 2 * D ^ 2 := by rw [hQsq]
            _ = (Real.sqrt Q * D) ^ 2 := by ring
    have hout := hK2bound
      (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W)
      (Real.sqrt Q * D) hQ2 hA
    change ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
      (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W)‖ ≤
        (K2 * J3) * Real.sqrt Q *
          ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) W‖
    calc
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
          (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W)‖ ≤
          K2 * (Real.sqrt Q * D) := hout
      _ = (K2 * J3) * Real.sqrt Q *
          ‖ccToHsLin (I := I) (M := M) g 2 (3 : ℝ) W‖ := by
        simp only [D]
        ring
  have hLoNorm :
      ‖firstOrderActionSecondToFirstOrder (I := I) (M := M) g C₀ C₁‖ ≤
        (K1 * J2) * Real.sqrt Q := by
    unfold firstOrderActionSecondToFirstOrder
    apply LinearMap.opNorm_extendOfNorm_le hdense2
      (mul_nonneg (mul_nonneg hK1 hJ2) hQsqrt)
    intro W
    let D : ℝ := J2 * ‖ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) W‖
    have hD : 0 ≤ D := mul_nonneg hJ2 (norm_nonneg _)
    have hW2 : covariantJetNormSq (I := I) (M := M) g 2 W ≤ D ^ 2 := by
      simpa only [D, mul_pow, ccToHsLin_apply, Nat.cast_ofNat] using hJ2bound W
    have hQ2 : 0 ≤ Real.sqrt Q * D := mul_nonneg hQsqrt hD
    have hA : covariantJetNormSq (I := I) (M := M) g 1
        (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W) ≤
          (Real.sqrt Q * D) ^ 2 := by
      calc
        covariantJetNormSq (I := I) (M := M) g 1
            (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W) ≤
            Q * covariantJetNormSq (I := I) (M := M) g 2 W := hLo W
        _ ≤ Q * D ^ 2 := mul_le_mul_of_nonneg_left hW2 hQ
        _ = (Real.sqrt Q * D) ^ 2 := by
          have hQsq : (Real.sqrt Q) ^ 2 = Q := Real.sq_sqrt hQ
          calc
            Q * D ^ 2 = (Real.sqrt Q) ^ 2 * D ^ 2 := by rw [hQsq]
            _ = (Real.sqrt Q * D) ^ 2 := by ring
    have hout := hK1bound
      (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W)
      (Real.sqrt Q * D) hQ2 hA
    have hcast : ((1 : ℕ) : ℝ) = (1 : ℝ) := by norm_num
    rw [hcast] at hout
    change ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
      (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W)‖ ≤
        (K1 * J2) * Real.sqrt Q *
          ‖ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) W‖
    calc
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
          (firstOrderCoefficientAction (I := I) (M := M) g C₀ C₁ W)‖ ≤
          K1 * (Real.sqrt Q * D) := hout
      _ = (K1 * J2) * Real.sqrt Q *
          ‖ccToHsLin (I := I) (M := M) g 2 (2 : ℝ) W‖ := by
        simp only [D]
        ring
  constructor
  · calc
      ‖firstOrderActionThirdToSecondOrder (I := I) (M := M) g C₀ C₁‖ ≤
          (K2 * J3) * Real.sqrt Q := hHiNorm
      _ ≤ C * Real.sqrt Q := by
        gcongr
        exact le_max_left _ _
  · calc
      ‖firstOrderActionSecondToFirstOrder (I := I) (M := M) g C₀ C₁‖ ≤
          (K1 * J2) * Real.sqrt Q := hLoNorm
      _ ≤ C * Real.sqrt Q := by
        gcongr
        exact le_max_right _ _

end DifferentialGeometry.Analysis.Spectral

end
