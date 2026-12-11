module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.ApplicationJetWindow
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Embedding.H2PointwiseUniform
public import DifferentialGeometry.Analysis.Sobolev.OperatorField.SecondDerivativePairing
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bochner.LaplacianIterateLadder

public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Integration.L2.Pairing
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Analysis.Sobolev

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
theorem one_minus_connection_laplacian_squared_pairing_h3_h1_bound
    (g : SmoothRiemannianMetric I M) (W A : Integration.L2.SmoothSections.SmoothCcTensor g 0 2) :
    |tensorL2Inner (I := I) (M := M) g 0 2
        (oneMinusConnLapSmooth (I := I) g 0 2
          (oneMinusConnLapSmooth (I := I) g 0 2 W)).toFun A.toFun| ≤
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) W‖ *
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ) A‖ := by
  simpa [Function.iterate_succ, Function.iterate_zero] using
    abs_inner_oneMinusConnLap_pow_le (I := I) (M := M) g 2 2 (by norm_num) W A

omit [BoundarylessManifold I M] in
theorem operator_field_application_second_covariant_derivative_pairing_h3_bound
    (g : SmoothRiemannianMetric I M) {K₀ K₁ B₀ B₁ : ℝ}
    (hact₀ : IsCurvAction0 (I := I) (M := M) g 2 K₀)
    (hact₁ : IsCurvAction0 (I := I) (M := M) g 3 K₁)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (Φ : Integration.L2.SmoothSections.SmoothCcTensor g 4 2)
    (hΦ₀ : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        (Φ.toSection x) ≤ B₀ ^ 2)
    (hΦ₁ : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 4 3 x
        ((covGrad (I := I) (M := M) g 4 2 Φ).toSection x) ≤ B₁ ^ 2)
    (W : Integration.L2.SmoothSections.SmoothCcTensor g 0 2) :
    |tensorL2Inner (I := I) (M := M) g 0 2
        (oneMinusConnLapSmooth (I := I) g 0 2
          (oneMinusConnLapSmooth (I := I) g 0 2 W)).toFun
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 Φ
          (iteratedCovGrad (I := I) g 0 2 2 W)).toFun| ≤
      B₀ * h2CovsumC K₀ *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) W‖ ^ 2 +
        B₁ * h2CovsumC K₀ *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) W‖ *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) W‖ +
        Real.sqrt (Module.finrank ℝ E) * B₀ * h3CovsumC K₀ K₁ *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) W‖ ^ 2 := by
  classical
  let L : Integration.L2.SmoothSections.SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 W
  let V : Integration.L2.SmoothSections.SmoothCcTensor g 0 2 :=
    oneMinusConnLapSmooth (I := I) g 0 2 L
  let D₂ : Integration.L2.SmoothSections.SmoothCcTensor g 0 4 :=
    iteratedCovGrad (I := I) g 0 2 2 W
  let A : Integration.L2.SmoothSections.SmoothCcTensor g 0 2 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 Φ D₂
  let Y₁ : Integration.L2.SmoothSections.SmoothCcTensor g 0 3 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 3
      (covGrad (I := I) (M := M) g 4 2 Φ) D₂
  let Y₀ : Integration.L2.SmoothSections.SmoothCcTensor g 0 3 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 5 3
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 4 2 Φ)
      (covGrad (I := I) (M := M) g 0 4 D₂)
  let x : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) W‖
  let y : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) W‖
  let C₂ : ℝ := h2CovsumC K₀
  let C₃ : ℝ := h3CovsumC K₀ K₁
  let d : ℝ := Module.finrank ℝ E
  let sd : ℝ := Real.sqrt d
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hsd : 0 ≤ sd := Real.sqrt_nonneg _
  have hL : ‖L‖ = x := by
    have heven := smoothCcToTensorHs_even_norm_eq_toL2_iter
      (I := I) (M := M) g 1 W
    rw [show (1 : ℕ) = 0 + 1 from rfl,
      oneMinusConnLapSmoothIter_succ,
      oneMinusConnLapSmoothIter_zero,
      Integration.L2.SmoothSections.SmoothCcTensor.norm_toL2] at heven
    rw [show (((2 * (0 + 1) : ℕ) : ℝ)) = 2 by norm_num] at heven
    simpa only [L, x, Nat.reduceMul, Nat.cast_ofNat,
      norm_ccHs_eq_smoothHs] using heven.symm
  have hgradL :
      ‖covGrad (I := I) (M := M) g 0 2 L‖ ≤ y := by
    have hodd := smoothCcToTensorHs_odd_norm_sq_eq_toL2_iter_add_covGrad
      (I := I) (M := M) g 1 W
    have hodd' : y ^ 2 = ‖L‖ ^ 2 +
        ‖covGrad (I := I) (M := M) g 0 2 L‖ ^ 2 := by
      simpa only [y, L, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat,
        norm_ccHs_eq_smoothHs, oneMinusConnLapSmoothIter_succ,
        oneMinusConnLapSmoothIter_zero, Integration.L2.SmoothSections.SmoothCcTensor.norm_toL2] using hodd
    apply (sq_le_sq₀ (norm_nonneg _) hy).mp
    rw [hodd']
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hD₂ : ‖D₂‖ ≤ C₂ * x := by
    have hpick : ‖D₂‖ ≤
        ∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 2 j W‖ := by
      exact Finset.single_le_sum
        (fun j _ => norm_nonneg (iteratedCovGrad (I := I) g 0 2 j W))
        (by decide)
    exact hpick.trans (by
      simpa only [C₂, x] using
        covsum_hs_two (I := I) (M := M) g 2 hact₀ W)
  have hD₃ :
      ‖covGrad (I := I) (M := M) g 0 4 D₂‖ ≤ C₃ * y := by
    have hcomp :
        ‖covGrad (I := I) (M := M) g 0 4 D₂‖ =
          ‖iteratedCovGrad (I := I) g 0 2 3 W‖ := by
      dsimp only [D₂]
      exact iteratedCovGrad_comp_norm (I := I) (M := M) g 2 2 1 W
    rw [hcomp]
    exact (Finset.single_le_sum (s := Finset.range 4)
      (f := fun j => ‖iteratedCovGrad (I := I) g 0 2 j W‖)
      (fun j _ => norm_nonneg _) (show 3 ∈ Finset.range 4 by decide)).trans (by
        simpa only [C₃, y] using
          covsum_hs_three (I := I) (M := M) g 2 hact₀ hact₁ W)
  have hA : ‖A‖ ≤ B₀ * (C₂ * x) := by
    have h := operatorFieldApply_l2_le_of_pointwise_fiberNormSq_bound_left
      (I := I) (M := M) g 4 2 Φ D₂ B₀ hB₀ hΦ₀
    exact h.trans (mul_le_mul_of_nonneg_left hD₂ hB₀)
  have hY₁ : ‖Y₁‖ ≤ B₁ * (C₂ * x) := by
    have h := operatorFieldApply_l2_le_of_pointwise_fiberNormSq_bound_left
      (I := I) (M := M) g 4 3
      (covGrad (I := I) (M := M) g 4 2 Φ) D₂ B₁ hB₁ hΦ₁
    exact h.trans (mul_le_mul_of_nonneg_left hD₂ hB₁)
  have hslot : ∀ p : M,
      riemannianFiberNormSq (I := I) (M := M) g 5 3 p
          ((DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 4 2 Φ).toSection p) ≤
        (sd * B₀) ^ 2 := by
    intro p
    rw [riemannianFiberNormSq_slotExtend_eq (I := I) (M := M) g 4 2 Φ p]
    calc
      (Module.finrank ℝ E : ℝ) *
          riemannianFiberNormSq (I := I) (M := M) g 4 2 p
            (Φ.toSection p) ≤ d * B₀ ^ 2 :=
        mul_le_mul_of_nonneg_left (hΦ₀ p) (Nat.cast_nonneg _)
      _ = (sd * B₀) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by dsimp only [d]; positivity)]
  have hY₀ : ‖Y₀‖ ≤ (sd * B₀) * (C₃ * y) := by
    have h := operatorFieldApply_l2_le_of_pointwise_fiberNormSq_bound_left
      (I := I) (M := M) g 5 3
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 4 2 Φ)
      (covGrad (I := I) (M := M) g 0 4 D₂)
      (sd * B₀) (mul_nonneg hsd hB₀) hslot
    exact h.trans (mul_le_mul_of_nonneg_left hD₃
      (mul_nonneg hsd hB₀))
  have hgradA :
      covGrad (I := I) (M := M) g 0 2 A = Y₁ + Y₀ := by
    dsimp only [A, Y₁, Y₀]
    exact DifferentialGeometry.Geometry.Connection.OperatorField.Calculus.covGrad_operatorFieldApply_eq (I := I) (M := M) g 4 2 Φ D₂
  have hsplit := oneMinusConnLapSmooth_l2Inner_eq_add_covGrad
    (I := I) (M := M) g 0 2 L A
  change tensorL2Inner (I := I) (M := M) g 0 2 V.toFun A.toFun = _ at hsplit
  have hadd := tensorL2Inner_add_right (I := I) (M := M) g 0 3
    (covGrad (I := I) (M := M) g 0 2 L).toFun Y₁.toFun Y₀.toFun
    (Integration.L2.SmoothSections.SmoothCcTensor.integrable_inner_cross (I := I) (M := M)
      (covGrad (I := I) (M := M) g 0 2 L) Y₁)
    (Integration.L2.SmoothSections.SmoothCcTensor.integrable_inner_cross (I := I) (M := M)
      (covGrad (I := I) (M := M) g 0 2 L) Y₀)
  rw [hgradA, Integration.L2.SmoothSections.SmoothCcTensor.toFun_add, hadd] at hsplit
  have hp₀ :
      |tensorL2Inner (I := I) (M := M) g 0 2 L.toFun A.toFun| ≤
        x * (B₀ * (C₂ * x)) := by
    rw [← Integration.L2.SmoothSections.SmoothCcTensor.inner_def (I := I) (M := M) L A]
    exact (abs_real_inner_le_norm L A).trans (by
      rw [hL]
      exact mul_le_mul_of_nonneg_left hA hx)
  have hp₁ :
      |tensorL2Inner (I := I) (M := M) g 0 3
          (covGrad (I := I) (M := M) g 0 2 L).toFun Y₁.toFun| ≤
        y * (B₁ * (C₂ * x)) := by
    rw [← Integration.L2.SmoothSections.SmoothCcTensor.inner_def (I := I) (M := M)
      (covGrad (I := I) (M := M) g 0 2 L) Y₁]
    exact (abs_real_inner_le_norm
      (covGrad (I := I) (M := M) g 0 2 L) Y₁).trans
        (mul_le_mul hgradL hY₁ (norm_nonneg _) hy)
  have hp₂ :
      |tensorL2Inner (I := I) (M := M) g 0 3
          (covGrad (I := I) (M := M) g 0 2 L).toFun Y₀.toFun| ≤
        y * ((sd * B₀) * (C₃ * y)) := by
    rw [← Integration.L2.SmoothSections.SmoothCcTensor.inner_def (I := I) (M := M)
      (covGrad (I := I) (M := M) g 0 2 L) Y₀]
    exact (abs_real_inner_le_norm
      (covGrad (I := I) (M := M) g 0 2 L) Y₀).trans
        (mul_le_mul hgradL hY₀ (norm_nonneg _) hy)
  change |tensorL2Inner (I := I) (M := M) g 0 2 V.toFun A.toFun| ≤ _
  calc
    _ = |tensorL2Inner (I := I) (M := M) g 0 2 L.toFun A.toFun +
        (tensorL2Inner (I := I) (M := M) g 0 3
            (covGrad (I := I) (M := M) g 0 2 L).toFun Y₁.toFun +
          tensorL2Inner (I := I) (M := M) g 0 3
            (covGrad (I := I) (M := M) g 0 2 L).toFun Y₀.toFun)| :=
      congrArg abs hsplit
    _ ≤
      |tensorL2Inner (I := I) (M := M) g 0 2 L.toFun A.toFun| +
        |tensorL2Inner (I := I) (M := M) g 0 3
          (covGrad (I := I) (M := M) g 0 2 L).toFun Y₁.toFun| +
        |tensorL2Inner (I := I) (M := M) g 0 3
          (covGrad (I := I) (M := M) g 0 2 L).toFun Y₀.toFun| := by
        calc
          _ ≤ |tensorL2Inner (I := I) (M := M) g 0 2 L.toFun A.toFun| +
              |tensorL2Inner (I := I) (M := M) g 0 3
                  (covGrad (I := I) (M := M) g 0 2 L).toFun Y₁.toFun +
                tensorL2Inner (I := I) (M := M) g 0 3
                  (covGrad (I := I) (M := M) g 0 2 L).toFun Y₀.toFun| :=
            abs_add_le _ _
          _ ≤ |tensorL2Inner (I := I) (M := M) g 0 2 L.toFun A.toFun| +
                (|tensorL2Inner (I := I) (M := M) g 0 3
                    (covGrad (I := I) (M := M) g 0 2 L).toFun Y₁.toFun| +
                  |tensorL2Inner (I := I) (M := M) g 0 3
                    (covGrad (I := I) (M := M) g 0 2 L).toFun Y₀.toFun|) :=
            add_le_add le_rfl (abs_add_le _ _)
          _ = _ := by ring
    _ ≤ x * (B₀ * (C₂ * x)) + y * (B₁ * (C₂ * x)) +
        y * ((sd * B₀) * (C₃ * y)) := by
      gcongr
    _ = B₀ * h2CovsumC K₀ * x ^ 2 +
        B₁ * h2CovsumC K₀ * y * x +
        Real.sqrt (Module.finrank ℝ E) * B₀ * h3CovsumC K₀ K₁ * y ^ 2 := by
      dsimp only [C₂, C₃, sd, d]
      ring

end DifferentialGeometry.Analysis.Spectral

end
