module

public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Pairing.FiniteSpectral

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev TensorEigenIdx0 (g : SmoothRiemannianMetric I M) (s : ℕ) : Type _ :=
  Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 s

omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] [BoundarylessManifold I M] in
private lemma oneMinusConnLap_iterate_eq
    (g : SmoothRiemannianMetric I M) (s : ℕ) (m : ℕ)
    (W : SmoothCcTensor g 0 s) :
    (oneMinusConnLapSmooth (I := I) g 0 s)^[m] W =
      oneMinusConnLapSmoothIter (I := I) g 0 s m W := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply', ih, oneMinusConnLapSmoothIter_succ]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private lemma tensorSobolevWeight_sqrt_mul
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 s) {m : ℕ} (hm : 1 ≤ m) :
    Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (m : ℝ) =
      Real.sqrt (Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i
          (((2 * m - 1 : ℕ) : ℝ)) *
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i 1) := by
  have hbase : 0 ≤ 1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i := by
    linarith [Tensor.SobolevScale.one_le_one_add_lambda (I := I) (M := M) (g := g) i]
  unfold Tensor.SobolevScale.tensorSobolevWeight
  rw [Real.rpow_natCast, Real.rpow_natCast, Real.rpow_one]
  have hexp : 2 * m - 1 + 1 = 2 * m := by omega
  have hpow : (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * m - 1) *
      (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) =
      ((1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ m) ^ 2 := by
    rw [← pow_succ, hexp, pow_two, ← pow_add]
    congr 1
    omega
  rw [hpow]
  exact (Real.sqrt_sq (pow_nonneg hbase m)).symm

omit [BoundarylessManifold I M] in
theorem abs_inner_oneMinusConnLap_pow_le
    (g : SmoothRiemannianMetric I M) (s m : ℕ) (hm : 1 ≤ m)
    (W A : SmoothCcTensor g 0 s) :
    |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 s
        ((oneMinusConnLapSmooth (I := I) g 0 s)^[m] W).toFun A.toFun| ≤
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (((2 * m - 1 : ℕ) : ℝ)) W‖ *
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (1 : ℝ) A‖ := by
  classical
  let ι := TensorEigenIdx0 g s
  let wm : ι → ℝ := fun i => Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (m : ℝ)
  let wW : ι → ℝ := fun i =>
    Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (((2 * m - 1 : ℕ) : ℝ))
  let wA : ι → ℝ := fun i => Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i 1
  let cW : ι → ℝ := fun i =>
    (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (((2 * m - 1 : ℕ) : ℝ)) W).coeff i
  let cA : ι → ℝ := fun i =>
    (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (1 : ℝ) A).coeff i
  let f : ι → ℝ := fun i => Real.sqrt (wW i) * |cW i|
  let hA : ι → ℝ := fun i => Real.sqrt (wA i) * |cA i|
  have hwW_nn : ∀ i, 0 ≤ wW i := fun i =>
    Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) i _
  have hwA_nn : ∀ i, 0 ≤ wA i := fun i =>
    Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) i _
  have hf_nn : ∀ i, 0 ≤ f i := fun i =>
    mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hh_nn : ∀ i, 0 ≤ hA i := fun i =>
    mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hf_sum : Summable (fun i => f i ^ 2) := by
    have h := (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s
      (((2 * m - 1 : ℕ) : ℝ)) W).weighted_summable
    refine h.congr (fun i => ?_)
    simp only [f, wW, cW]
    rw [mul_pow, Real.sq_sqrt (hwW_nn i), sq_abs]
  have hh_sum : Summable (fun i => hA i ^ 2) := by
    have hsum := (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (1 : ℝ) A).weighted_summable
    refine hsum.congr (fun i => ?_)
    simp only [hA, wA, cA]
    rw [mul_pow, Real.sq_sqrt (hwA_nn i), sq_abs]
  have hweight (i : ι) : wm i = Real.sqrt (wW i * wA i) := by
    simpa only [wm, wW, wA] using
      tensorSobolevWeight_sqrt_mul (I := I) (M := M) (g := g) (s := s) i hm
  have hterm (i : ι) : f i * hA i = wm i * |cW i * cA i| := by
    calc
      f i * hA i = Real.sqrt (wW i * wA i) * |cW i * cA i| := by
        simp only [f, hA, abs_mul]
        rw [Real.sqrt_mul (hwW_nn i)]
        ring
      _ = wm i * |cW i * cA i| := by rw [← hweight i]
  have hf_sum_rpow : Summable (fun i => f i ^ (2 : ℝ)) := by
    simpa only [Real.rpow_two] using hf_sum
  have hh_sum_rpow : Summable (fun i => hA i ^ (2 : ℝ)) := by
    simpa only [Real.rpow_two] using hh_sum
  have hpq : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hHolder := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    (p := (2 : ℝ)) (q := (2 : ℝ)) hpq hf_nn hh_nn hf_sum_rpow hh_sum_rpow
  have hprod_sum : Summable (fun i => wm i * |cW i * cA i|) := by
    simpa only [← hterm] using hHolder.1
  have hprod_bound :
      (∑' i, wm i * |cW i * cA i|) ≤
        (∑' i, f i ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) *
          (∑' i, hA i ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    simpa only [hterm] using hHolder.2
  have hnormW : (∑' i, f i ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (((2 * m - 1 : ℕ) : ℝ)) W‖ := by
    rw [← Real.sqrt_eq_rpow]
    have hsq := TensorHilbert.CovariantJet.ccToHs_norm_sq (I := I) (M := M) g s
      (((2 * m - 1 : ℕ) : ℝ)) W
    have hsum : (∑' i, f i ^ (2 : ℝ)) =
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (((2 * m - 1 : ℕ) : ℝ)) W‖ ^ 2 := by
      rw [hsq]
      refine tsum_congr (fun i => ?_)
      rw [Real.rpow_two]
      simp only [f, wW, cW, TensorHilbert.CovariantJet.ccTensorToHs_coeff]
      rw [mul_pow, Real.sq_sqrt (hwW_nn i), sq_abs]
    rw [hsum, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hnormA : (∑' i, hA i ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (1 : ℝ) A‖ := by
    rw [← Real.sqrt_eq_rpow]
    have hsq := TensorHilbert.CovariantJet.ccToHs_norm_sq (I := I) (M := M) g s (1 : ℝ) A
    have hsum : (∑' i, hA i ^ (2 : ℝ)) =
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (1 : ℝ) A‖ ^ 2 := by
      rw [hsq]
      refine tsum_congr (fun i => ?_)
      rw [Real.rpow_two]
      simp only [hA, wA, cA, TensorHilbert.CovariantJet.ccTensorToHs_coeff]
      rw [mul_pow, Real.sq_sqrt (hwA_nn i), sq_abs]
    rw [hsum, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hpair := cc_pair_tsum (I := I) (M := M) g s m W A
  have hiter : (oneMinusConnLapSmooth (I := I) g 0 s)^[m] W =
      oneMinusConnLapSmoothIter (I := I) g 0 s m W :=
    oneMinusConnLap_iterate_eq (I := I) (M := M) g s m W
  rw [hiter, ← hpair]
  have hnorm_sum : Summable (fun i : ι =>
      ‖Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
        (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s)
            (SmoothCcTensor.toL2 W) i *
          Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s)
            (SmoothCcTensor.toL2 A) i)‖) := by
    simpa only [wm, cW, cA, TensorHilbert.CovariantJet.ccTensorToHs_coeff, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) _ _)]
      using hprod_sum
  calc
    |∑' i : ι,
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s)
              (SmoothCcTensor.toL2 W) i *
            Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s)
              (SmoothCcTensor.toL2 A) i)|
        = ‖∑' i : ι,
            Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
              (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s)
                  (SmoothCcTensor.toL2 W) i *
                Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s)
                  (SmoothCcTensor.toL2 A) i)‖ := by
          rw [Real.norm_eq_abs]
    _ ≤ ∑' i : ι, ‖Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s)
              (SmoothCcTensor.toL2 W) i *
            Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 s)
              (SmoothCcTensor.toL2 A) i)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ = ∑' i : ι, wm i * |cW i * cA i| := by
        refine tsum_congr (fun i => ?_)
        simp only [wm, cW, cA, TensorHilbert.CovariantJet.ccTensorToHs_coeff, Real.norm_eq_abs, abs_mul]
        rw [abs_of_nonneg (Tensor.SobolevScale.tensorSobolevWeight_nonneg (I := I) (M := M) i _)]
    _ ≤ ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (((2 * m - 1 : ℕ) : ℝ)) W‖ *
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (1 : ℝ) A‖ := by
        rw [← hnormW, ← hnormA]
        exact hprod_bound

end Sobolev
end Analysis
end DifferentialGeometry
