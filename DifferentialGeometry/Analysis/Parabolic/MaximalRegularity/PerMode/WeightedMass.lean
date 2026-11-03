module

public import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.PerMode.Smoothing

@[expose] public section

noncomputable section

open Set MeasureTheory Filter intervalIntegral
open scoped Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace MaximalRegularity

theorem perModeConvolution_iteratedDeriv_weightedMass {ι : Type*}
    (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) (w : ι → ℝ → ℝ)
    (hw : ∀ i σ, w i (σ + 2) = w i σ * (1 + lam i) ^ 2)
    (hw0 : ∀ i σ, 0 ≤ w i σ) {T : ℝ} (hT : 0 ≤ T) (k : ℕ)
    {f : ι → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ k (f i))
    (hmass : ∀ j ≤ k, ∀ σ, 0 ≤ σ → ∃ B, Summable B ∧
      ∀ i t, t ∈ Icc (0 : ℝ) T → w i σ * (iteratedDeriv j (f i) t) ^ 2 ≤ B i) :
    (∀ i, ContDiff ℝ (k + 1) (perModeConvolution (lam i) (f i))) ∧
      ∀ j ≤ k + 1, ∀ σ, 0 ≤ σ → ∃ B, Summable B ∧
        ∀ i t, t ∈ Icc (0 : ℝ) T →
          w i σ * (iteratedDeriv j (perModeConvolution (lam i) (f i)) t) ^ 2 ≤ B i := by
  refine ⟨fun i => perModeConvolution_contDiff_succ_of_contDiff (lam i) k (hf i), ?_⟩
  intro j
  induction j with
  | zero =>
      intro _ σ hσ
      obtain ⟨B, hB_sum, hB_le⟩ := hmass 0 (Nat.zero_le k) σ hσ
      refine ⟨fun i => T * (T * B i), (hB_sum.mul_left T).mul_left T, ?_⟩
      intro i t ht
      let l : ℝ := lam i
      have hlam_nn : 0 ≤ l := hlam i
      have hwt_nn : 0 ≤ w i σ := hw0 i σ
      have hcont : Continuous (f i) := (hf i).continuous
      have hbound : (perModeConvolution l (f i) t) ^ 2 ≤
          T * ∫ s in (0 : ℝ)..T, f i s ^ 2 :=
        perModeConvolution_sq_le_T_mul_integral l hlam_nn hcont hT ht
      have hintegral_le : w i σ * ∫ s in (0 : ℝ)..T, f i s ^ 2 ≤ T * B i := by
        have hpoint : ∀ s ∈ Icc (0 : ℝ) T, w i σ * f i s ^ 2 ≤ B i := by
          intro s hs
          have := hB_le i s hs
          rwa [iteratedDeriv_zero] at this
        have hi_lhs : IntervalIntegrable (fun s => w i σ * f i s ^ 2) volume 0 T :=
          ((hcont.pow 2).const_mul _).intervalIntegrable 0 T
        have hi_const : IntervalIntegrable (fun _ : ℝ => B i) volume 0 T :=
          intervalIntegrable_const
        have hmono : ∫ s in (0 : ℝ)..T, w i σ * f i s ^ 2 ≤ ∫ _s in (0 : ℝ)..T, B i := by
          refine intervalIntegral.integral_mono_on hT hi_lhs hi_const ?_
          intro s hs
          exact hpoint s hs
        rw [intervalIntegral.integral_const_mul] at hmono
        simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
        calc w i σ * ∫ s in (0 : ℝ)..T, f i s ^ 2
            ≤ (T - 0) * B i := hmono
          _ = T * B i := by ring
      calc w i σ * (iteratedDeriv 0 (perModeConvolution l (f i)) t) ^ 2
          = w i σ * (perModeConvolution l (f i) t) ^ 2 := by
            rw [iteratedDeriv_zero]
        _ ≤ w i σ * (T * ∫ s in (0 : ℝ)..T, f i s ^ 2) :=
            mul_le_mul_of_nonneg_left hbound hwt_nn
        _ = T * (w i σ * ∫ s in (0 : ℝ)..T, f i s ^ 2) := by ring
        _ ≤ T * (T * B i) := mul_le_mul_of_nonneg_left hintegral_le hT
  | succ p ih =>
      intro hm σ hσ
      have hp_le_k : p ≤ k := by omega
      obtain ⟨Bf, hBf_sum, hBf_le⟩ := hmass p hp_le_k σ hσ
      obtain ⟨Cprev, hCprev_sum, hCprev_le⟩ := ih (by omega) (σ + 2) (by linarith)
      refine ⟨fun i => 2 * Bf i + 2 * Cprev i,
        (hBf_sum.mul_left 2).add (hCprev_sum.mul_left 2), ?_⟩
      intro i t ht
      let l : ℝ := lam i
      have hlam_nn : 0 ≤ l := hlam i
      have hwtσ_nn : 0 ≤ w i σ := hw0 i σ
      have hfp : ContDiff ℝ (p : ℕ) (f i) := (hf i).of_le (by exact_mod_cast hp_le_k)
      have hrec := perModeConvolution_iteratedDeriv_succ_of_contDiff l p hfp
      have hval : iteratedDeriv (p + 1) (perModeConvolution l (f i)) t
          = iteratedDeriv p (f i) t -
            l * iteratedDeriv p (perModeConvolution l (f i)) t := by
        rw [hrec]
      have hexpand_sq :
          (iteratedDeriv (p + 1) (perModeConvolution l (f i)) t) ^ 2
            ≤ 2 * (iteratedDeriv p (f i) t) ^ 2
              + 2 * (l * iteratedDeriv p (perModeConvolution l (f i)) t) ^ 2 := by
        rw [hval]
        nlinarith [sq_nonneg (iteratedDeriv p (f i) t
            + l * iteratedDeriv p (perModeConvolution l (f i)) t),
          sq_nonneg (iteratedDeriv p (f i) t
            - l * iteratedDeriv p (perModeConvolution l (f i)) t)]
      have hforce_term : w i σ * (iteratedDeriv p (f i) t) ^ 2 ≤ Bf i :=
        hBf_le i t ht
      have hphi_term : w i (σ + 2) *
          (iteratedDeriv p (perModeConvolution l (f i)) t) ^ 2 ≤ Cprev i :=
        hCprev_le i t ht
      have hweight_step : w i σ * l ^ 2 ≤ w i (σ + 2) := by
        have hlamsq_le : l ^ 2 ≤ (1 + l) ^ 2 := by nlinarith [hlam_nn]
        rw [hw i σ]
        exact mul_le_mul_of_nonneg_left hlamsq_le (hw0 i σ)
      have hlam_sq_term : w i σ *
          (l * iteratedDeriv p (perModeConvolution l (f i)) t) ^ 2 ≤ Cprev i := by
        have heq : (l * iteratedDeriv p (perModeConvolution l (f i)) t) ^ 2
            = l ^ 2 * (iteratedDeriv p (perModeConvolution l (f i)) t) ^ 2 := by ring
        calc w i σ * (l * iteratedDeriv p (perModeConvolution l (f i)) t) ^ 2
            = (w i σ * l ^ 2) *
                (iteratedDeriv p (perModeConvolution l (f i)) t) ^ 2 := by
              rw [heq]; ring
          _ ≤ w i (σ + 2) *
                (iteratedDeriv p (perModeConvolution l (f i)) t) ^ 2 :=
              mul_le_mul_of_nonneg_right hweight_step (sq_nonneg _)
          _ ≤ Cprev i := hphi_term
      calc w i σ * (iteratedDeriv (p + 1) (perModeConvolution l (f i)) t) ^ 2
          ≤ w i σ * (2 * (iteratedDeriv p (f i) t) ^ 2
              + 2 * (l * iteratedDeriv p (perModeConvolution l (f i)) t) ^ 2) :=
            mul_le_mul_of_nonneg_left hexpand_sq hwtσ_nn
        _ = 2 * (w i σ * (iteratedDeriv p (f i) t) ^ 2)
              + 2 * (w i σ *
                (l * iteratedDeriv p (perModeConvolution l (f i)) t) ^ 2) := by ring
        _ ≤ 2 * Bf i + 2 * Cprev i := by
            have h1 := mul_le_mul_of_nonneg_left hforce_term (by norm_num : (0 : ℝ) ≤ 2)
            have h2 := mul_le_mul_of_nonneg_left hlam_sq_term (by norm_num : (0 : ℝ) ≤ 2)
            linarith

end MaximalRegularity
end Parabolic
end Analysis
end DifferentialGeometry
