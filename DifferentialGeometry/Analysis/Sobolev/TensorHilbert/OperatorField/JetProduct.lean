module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.OperatorFieldCompositionSobolevBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic

public section

noncomputable section

open Manifold
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem exists_covariantJetNormSq_operatorFieldComposition_tame_bound
    (g : SmoothRiemannianMetric I M) (m : ℕ)
    (p r c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g r c) (W : SmoothCcTensor g p r),
        covariantJetNormSq (I := I) (M := M) g m
            (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W) ≤
          C * (covariantJetNormSq (I := I) (M := M) g m Φ *
              covariantJetNormSq (I := I) (M := M) g
                (max (m - 1) (Module.finrank ℝ E / 2 + 1)) W +
            covariantJetNormSq (I := I) (M := M) g
                (max (m - 1) (Module.finrank ℝ E / 2 + 1)) Φ *
              covariantJetNormSq (I := I) (M := M) g m W) := by
  classical
  let L : ℕ := max (m - 1) (Module.finrank ℝ E / 2 + 1)
  have hL : Module.finrank ℝ E / 2 + 1 ≤ L := le_max_right _ _
  obtain ⟨CΦ, hCΦ, hΦpt⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g r c
  obtain ⟨CW, hCW, hWpt⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
      (I := I) (M := M) g p r
  obtain ⟨K, hK, hKle⟩ :=
    exists_sobolev_norm_comp_le_of_fiber_norm_le (I := I) (M := M) g p r c
  refine ⟨K m * (CΦ ^ 2 + CW ^ 2), mul_nonneg (hK m) (by positivity), ?_⟩
  intro Φ W
  set SΦ : ℝ := covariantJetNormSq (I := I) (M := M) g m Φ with hSΦ_def
  set SW : ℝ := covariantJetNormSq (I := I) (M := M) g m W with hSW_def
  set LΦ : ℝ := covariantJetNormSq (I := I) (M := M) g L Φ with hLΦ_def
  set LW : ℝ := covariantJetNormSq (I := I) (M := M) g L W with hLW_def
  have hSΦ_nn : 0 ≤ SΦ := covariantJetNormSq_nonneg (I := I) (M := M) g Φ
  have hSW_nn : 0 ≤ SW := covariantJetNormSq_nonneg (I := I) (M := M) g W
  have hLΦ_nn : 0 ≤ LΦ := covariantJetNormSq_nonneg (I := I) (M := M) g Φ
  have hLW_nn : 0 ≤ LW := covariantJetNormSq_nonneg (I := I) (M := M) g W
  have hwin : Module.finrank ℝ E / 2 + 2 ≤ L + 1 := by omega
  set A : ℝ := CΦ * Real.sqrt LΦ with hA_def
  set B : ℝ := CW * Real.sqrt LW with hB_def
  have hA_nn : 0 ≤ A := mul_nonneg hCΦ (Real.sqrt_nonneg _)
  have hB_nn : 0 ≤ B := mul_nonneg hCW (Real.sqrt_nonneg _)
  have hA2 : A ^ 2 = CΦ ^ 2 * LΦ := by
    rw [hA_def, mul_pow, Real.sq_sqrt hLΦ_nn]
  have hB2 : B ^ 2 = CW ^ 2 * LW := by
    rw [hB_def, mul_pow, Real.sq_sqrt hLW_nn]
  have hΦsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g r c x (Φ.toSection x) ≤ A ^ 2 := by
    intro x
    refine (hΦpt Φ x).trans ?_
    rw [hA2]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg CΦ)
    rw [hLΦ_def, covariantJetNormSq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hwin)
      (fun j _ _ => sq_nonneg _)
  have hWsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g p r x (W.toSection x) ≤ B ^ 2 := by
    intro x
    refine (hWpt W x).trans ?_
    rw [hB2]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg CW)
    rw [hLW_def, covariantJetNormSq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hwin)
      (fun j _ _ => sq_nonneg _)
  have hmain := hKle m Φ W A B hA_nn hB_nn hΦsup hWsup
  have hmain' : covariantJetNormSq (I := I) (M := M) g m
      (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W) ≤
        K m * (B ^ 2 * SΦ + A ^ 2 * SW) := by
    simpa only [covariantJetNormSq, hSΦ_def, hSW_def] using hmain
  have hcoef : CW ^ 2 * LW * SΦ + CΦ ^ 2 * LΦ * SW ≤
      (CΦ ^ 2 + CW ^ 2) * (SΦ * LW + LΦ * SW) := by
    nlinarith [mul_nonneg (sq_nonneg CΦ) (mul_nonneg hSΦ_nn hLW_nn),
      mul_nonneg (sq_nonneg CW) (mul_nonneg hLΦ_nn hSW_nn)]
  calc
    covariantJetNormSq (I := I) (M := M) g m
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W) ≤
      K m * (B ^ 2 * SΦ + A ^ 2 * SW) := hmain'
    _ = K m * (CW ^ 2 * LW * SΦ + CΦ ^ 2 * LΦ * SW) := by
      rw [hA2, hB2]
    _ ≤ K m * ((CΦ ^ 2 + CW ^ 2) * (SΦ * LW + LΦ * SW)) :=
      mul_le_mul_of_nonneg_left hcoef (hK m)
    _ = (K m * (CΦ ^ 2 + CW ^ 2)) * (SΦ * LW + LΦ * SW) := by ring
    _ = (K m * (CΦ ^ 2 + CW ^ 2)) *
        (covariantJetNormSq (I := I) (M := M) g m Φ *
            covariantJetNormSq (I := I) (M := M) g L W +
          covariantJetNormSq (I := I) (M := M) g L Φ *
            covariantJetNormSq (I := I) (M := M) g m W) := by
      rw [hSΦ_def, hSW_def, hLΦ_def, hLW_def]
    _ = (K m * (CΦ ^ 2 + CW ^ 2)) *
        (covariantJetNormSq (I := I) (M := M) g m Φ *
            covariantJetNormSq (I := I) (M := M) g
              (max (m - 1) (Module.finrank ℝ E / 2 + 1)) W +
          covariantJetNormSq (I := I) (M := M) g
              (max (m - 1) (Module.finrank ℝ E / 2 + 1)) Φ *
            covariantJetNormSq (I := I) (M := M) g m W) := by
      dsimp only [L]

theorem exists_covariantJetNormSq_two_operatorFieldComposition_le
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (p r c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g r c) (W : SmoothCcTensor g p r),
        covariantJetNormSq (I := I) (M := M) g 2
            (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W) ≤
          C * covariantJetNormSq (I := I) (M := M) g 2 Φ *
            covariantJetNormSq (I := I) (M := M) g 2 W := by
  have hm : Module.finrank ℝ E < 2 * 2 := by omega
  obtain ⟨C, hC, hle⟩ :=
    exists_covariantJetNormSq_operatorFieldComposition_tame_bound
      (I := I) (M := M) g 2 p r c
  refine ⟨2 * C, mul_nonneg (by norm_num) hC, ?_⟩
  intro Φ W
  have hL : max (2 - 1) (Module.finrank ℝ E / 2 + 1) = 2 := by
    rw [hDim]
    norm_num
  have h := hle Φ W
  rw [hL] at h
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W) ≤
      C * (covariantJetNormSq (I := I) (M := M) g 2 Φ *
          covariantJetNormSq (I := I) (M := M) g 2 W +
        covariantJetNormSq (I := I) (M := M) g 2 Φ *
          covariantJetNormSq (I := I) (M := M) g 2 W) := h
    _ = (2 * C) * (covariantJetNormSq (I := I) (M := M) g 2 Φ *
        covariantJetNormSq (I := I) (M := M) g 2 W) := by ring
    _ = (2 * C) * covariantJetNormSq (I := I) (M := M) g 2 Φ *
        covariantJetNormSq (I := I) (M := M) g 2 W := by ring

omit [BoundarylessManifold I M] in
theorem exists_covariantJetNormSq_one_operatorFieldComposition_le
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (p r c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g r c) (W : SmoothCcTensor g p r),
        covariantJetNormSq (I := I) (M := M) g 1
            (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W) ≤
          C * covariantJetNormSq (I := I) (M := M) g 2 Φ *
            covariantJetNormSq (I := I) (M := M) g 1 W := by
  obtain ⟨C₀, hC₀, happ⟩ :=
    exists_sobolev_norm_comp_le_of_h2_h1 (I := I) (M := M) hDim g p r c
  refine ⟨C₀ ^ 2, sq_nonneg _, ?_⟩
  intro Φ W
  let A : ℝ := Real.sqrt (covariantJetNormSq (I := I) (M := M) g 2 Φ)
  let B : ℝ := Real.sqrt (covariantJetNormSq (I := I) (M := M) g 1 W)
  have hΦ0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 2 Φ :=
    covariantJetNormSq_nonneg (I := I) (M := M) g Φ
  have hW0 : 0 ≤ covariantJetNormSq (I := I) (M := M) g 1 W :=
    covariantJetNormSq_nonneg (I := I) (M := M) g W
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hAsq : A ^ 2 = covariantJetNormSq (I := I) (M := M) g 2 Φ := by
    simpa only [A] using Real.sq_sqrt hΦ0
  have hBsq : B ^ 2 = covariantJetNormSq (I := I) (M := M) g 1 W := by
    simpa only [B] using Real.sq_sqrt hW0
  have hnorm := happ Φ W A B hA hB
    (by
      simpa only [covariantJetNormSq, Nat.reduceAdd] using
        (le_of_eq hAsq.symm))
    (by
      simpa only [covariantJetNormSq, Nat.reduceAdd] using
        (le_of_eq hBsq.symm))
  have hsq := pow_le_pow_left₀
    (norm_nonneg
      (⟨DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W⟩ :
        Tensor.Variational.SmoothCcTensorH1 g p c))
    hnorm 2
  have hjet :
      covariantJetNormSq (I := I) (M := M) g 1
          (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W) ≤
        (C₀ * A * B) ^ 2 := by
    rw [h1_norm_sq_jet (I := I) (M := M) g p c
      (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)] at hsq
    simpa only [covariantJetNormSq, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, Nat.reduceAdd,
      Nat.add_zero, iteratedCovGrad_zero, iteratedCovGrad_succ] using hsq
  calc
    covariantJetNormSq (I := I) (M := M) g 1
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W) ≤
      (C₀ * A * B) ^ 2 := hjet
    _ = C₀ ^ 2 * covariantJetNormSq (I := I) (M := M) g 2 Φ *
        covariantJetNormSq (I := I) (M := M) g 1 W := by
      rw [mul_pow, mul_pow, hAsq, hBsq]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem iteratedCovGrad_covGrad_norm_sq
    (g : SmoothRiemannianMetric I M) (r s i : ℕ)
    (S : SmoothCcTensor g r s) :
    ‖iteratedCovGrad (I := I) g r (s + 1) i
        (covGrad (I := I) (M := M) g r s S)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g r s (i + 1) S‖ ^ 2 := by
  rw [SmoothCcTensor.norm_def,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
    SmoothCcTensor.norm_def,
    Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
  refine MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun x => ?_)
  exact Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_db
    (I := I) (M := M) g r s i S x

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem covariantJetNormSq_two_covGrad_le_three
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (S : SmoothCcTensor g r s) :
    covariantJetNormSq (I := I) (M := M) g 2
        (covGrad (I := I) (M := M) g r s S) ≤
      covariantJetNormSq (I := I) (M := M) g 3 S := by
  have h0 := iteratedCovGrad_covGrad_norm_sq (I := I) (M := M) g r s 0 S
  have h1 := iteratedCovGrad_covGrad_norm_sq (I := I) (M := M) g r s 1 S
  have h2 := iteratedCovGrad_covGrad_norm_sq (I := I) (M := M) g r s 2 S
  unfold covariantJetNormSq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.reduceAdd] at h0 h1 h2 ⊢
  rw [h0, h1, h2]
  nlinarith only [sq_nonneg ‖S‖]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem covariantJetNormSq_one_covGrad_le_two
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (S : SmoothCcTensor g r s) :
    covariantJetNormSq (I := I) (M := M) g 1
        (covGrad (I := I) (M := M) g r s S) ≤
      covariantJetNormSq (I := I) (M := M) g 2 S := by
  have h0 := iteratedCovGrad_covGrad_norm_sq (I := I) (M := M) g r s 0 S
  have h1 := iteratedCovGrad_covGrad_norm_sq (I := I) (M := M) g r s 1 S
  unfold covariantJetNormSq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.reduceAdd] at h0 h1 ⊢
  rw [h0, h1]
  nlinarith [sq_nonneg ‖S‖]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem covariantJetNormSq_three_le_two_add_covGrad
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (S : SmoothCcTensor g r s) :
    covariantJetNormSq (I := I) (M := M) g 3 S ≤
      covariantJetNormSq (I := I) (M := M) g 2 S +
        covariantJetNormSq (I := I) (M := M) g 2
          (covGrad (I := I) (M := M) g r s S) := by
  have h0 := iteratedCovGrad_covGrad_norm_sq (I := I) (M := M) g r s 0 S
  have h1 := iteratedCovGrad_covGrad_norm_sq (I := I) (M := M) g r s 1 S
  have h2 := iteratedCovGrad_covGrad_norm_sq (I := I) (M := M) g r s 2 S
  unfold covariantJetNormSq
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.reduceAdd] at h0 h1 h2 ⊢
  rw [h0, h1, h2]
  nlinarith only [sq_nonneg
    ‖iteratedCovGrad (I := I) g r s 1 S‖,
    sq_nonneg ‖iteratedCovGrad (I := I) g r s 2 S‖]

omit [BoundarylessManifold I M] in
private theorem operatorFieldComposition_tame_coefficient_bound
    {c0 c1 c2 fr X Y : ℝ}
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hfr : 0 ≤ fr) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    c0 * X + 2 * (c1 * X + c2 * fr * Y) ≤
      (c0 + 2 * (c1 + c2 * fr)) * (X + Y) := by
  have h0Y : 0 ≤ c0 * Y := mul_nonneg hc0 hY
  have h1Y : 0 ≤ 2 * c1 * Y :=
    mul_nonneg (mul_nonneg (by norm_num) hc1) hY
  have h2X : 0 ≤ 2 * c2 * fr * X :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc2) hfr) hX
  nlinarith only [h0Y, h1Y, h2X]

theorem exists_covariantJetNormSq_three_operatorFieldComposition_tame_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (p r c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g r c) (W : SmoothCcTensor g p r),
        covariantJetNormSq (I := I) (M := M) g 3
            (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W) ≤
          C * (covariantJetNormSq (I := I) (M := M) g 3 Φ *
              covariantJetNormSq (I := I) (M := M) g 2 W +
            covariantJetNormSq (I := I) (M := M) g 2 Φ *
              covariantJetNormSq (I := I) (M := M) g 3 W) := by
  have hm : Module.finrank ℝ E < 2 * 3 := by omega
  obtain ⟨C, hC, hle⟩ :=
    exists_covariantJetNormSq_operatorFieldComposition_tame_bound
      (I := I) (M := M) g 3 p r c
  refine ⟨C, hC, ?_⟩
  intro Φ W
  have hL : max (3 - 1) (Module.finrank ℝ E / 2 + 1) = 2 := by
    rw [hDim]
    norm_num
  simpa only [hL] using hle Φ W

end DifferentialGeometry.Analysis.Sobolev
