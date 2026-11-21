module

public import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.PerMode.Endpoint

@[expose] public section

section

noncomputable section

open Set MeasureTheory Filter intervalIntegral
open scoped Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic

open MaximalRegularity

theorem perModeConvolution_contDiff_succ_of_contDiff (lam : ℝ) (k : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (k : ℕ) f) : ContDiff ℝ ((k + 1 : ℕ)) (perModeConvolution lam f) := by
  have hfcont : Continuous f := hf.continuous
  have hphi_low : ContDiff ℝ (k : ℕ) (perModeConvolution lam f) :=
    perModeConvolution_contDiff_of_contDiff (k : ℕ∞) lam f hf
  have hderiv_eq : deriv (perModeConvolution lam f)
      = fun t => f t - lam * perModeConvolution lam f t :=
    deriv_eq (fun t => perModeConvolution_hasDerivAt lam hfcont t)
  have hdiff : Differentiable ℝ (perModeConvolution lam f) :=
    fun t => (perModeConvolution_hasDerivAt lam hfcont t).differentiableAt
  rw [Nat.cast_succ, contDiff_succ_iff_deriv]
  refine ⟨hdiff, fun hω => absurd hω (by simp), ?_⟩
  rw [hderiv_eq]
  exact hf.sub (contDiff_const.mul hphi_low)

theorem perModeConvolution_iteratedDeriv_succ_of_contDiff (lam : ℝ) {f : ℝ → ℝ}
    (p : ℕ) (hf : ContDiff ℝ (p : ℕ) f) :
    iteratedDeriv (p + 1) (perModeConvolution lam f)
      = fun t => iteratedDeriv p f t - lam * iteratedDeriv p (perModeConvolution lam f) t := by
  have hfcont : Continuous f := hf.continuous
  have hphi_smooth : ContDiff ℝ (p : ℕ) (perModeConvolution lam f) :=
    perModeConvolution_contDiff_of_contDiff (p : ℕ∞) lam f hf
  have hderiv_eq : deriv (perModeConvolution lam f)
      = fun t => f t - lam * perModeConvolution lam f t :=
    deriv_eq (fun t => perModeConvolution_hasDerivAt lam hfcont t)
  rw [iteratedDeriv_succ', hderiv_eq]
  funext t
  have hcd_f : ContDiffAt ℝ (p : WithTop ℕ∞) f t := hf.contDiffAt
  have hcd_phi : ContDiffAt ℝ (p : WithTop ℕ∞) (perModeConvolution lam f) t :=
    hphi_smooth.contDiffAt
  have hcd_lp : ContDiffAt ℝ (p : WithTop ℕ∞)
      (fun t => lam * perModeConvolution lam f t) t :=
    hcd_phi.const_smul lam
  have hsub :
      iteratedDeriv p (fun t => f t - lam * perModeConvolution lam f t) t
        = iteratedDeriv p f t
          - iteratedDeriv p (fun t => lam * perModeConvolution lam f t) t := by
    have hshow :
        (fun t => f t - lam * perModeConvolution lam f t)
          = f - fun t => lam * perModeConvolution lam f t := by
      funext u; simp
    rw [hshow, iteratedDeriv_sub hcd_f hcd_lp]
  rw [hsub]
  have hconst :
      iteratedDeriv p (fun t => lam * perModeConvolution lam f t) t
        = lam * iteratedDeriv p (perModeConvolution lam f) t := by
    have hsmul := iteratedDeriv_const_smul (𝕜 := ℝ) (F := ℝ) (R := ℝ)
      (n := p) (f := perModeConvolution lam f) hcd_phi lam
    simp only [smul_eq_mul] at hsmul
    exact hsmul
  rw [hconst]

theorem perModeConvolution_iteratedDeriv_succ (lam : ℝ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    iteratedDeriv (k + 1) (perModeConvolution lam f)
      = fun t => iteratedDeriv k f t - lam * iteratedDeriv k (perModeConvolution lam f) t :=
  perModeConvolution_iteratedDeriv_succ_of_contDiff lam k
    (hf.of_le (by exact_mod_cast le_top))

theorem perModeConvolution_sq_le_T_mul_integral (lam : ℝ) (hlam : 0 ≤ lam) {T : ℝ}
    {c : ℝ → ℝ} (hc : Continuous c) (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    (perModeConvolution lam c t) ^ 2 ≤ T * ∫ s in (0 : ℝ)..T, (c s) ^ 2 := by
  obtain ⟨ht0, htT⟩ := ht
  have hkernel : (perModeConvolution lam c t) ^ 2
      ≤ duhamelKernelSqIntegral lam t * ∫ s in (0 : ℝ)..t, (c s) ^ 2 :=
    perModeConvolution_endpoint_sq_le lam hc ht0
  have hmass_le : duhamelKernelSqIntegral lam t ≤ T :=
    le_trans (duhamelKernelSqIntegral_le_t hlam ht0) htT
  have hintegral_t_nn : 0 ≤ ∫ s in (0 : ℝ)..t, (c s) ^ 2 :=
    intervalIntegral.integral_nonneg ht0 (fun s _ => sq_nonneg _)
  have hintegral_le : (∫ s in (0 : ℝ)..t, (c s) ^ 2) ≤ ∫ s in (0 : ℝ)..T, (c s) ^ 2 := by
    have hpow : Continuous (fun s : ℝ => c s ^ 2) := hc.pow 2
    have hzeroT : IntervalIntegrable (fun s : ℝ => c s ^ 2) volume 0 t :=
      hpow.intervalIntegrable 0 t
    have hInttT : IntervalIntegrable (fun s : ℝ => c s ^ 2) volume t T :=
      hpow.intervalIntegrable t T
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (b := t) (c := T) hzeroT hInttT
    have heq : (∫ s in (0 : ℝ)..T, c s ^ 2) =
        (∫ s in (0 : ℝ)..t, c s ^ 2) + ∫ s in t..T, c s ^ 2 := by
      simpa only [Pi.pow_apply] using hadd.symm
    rw [heq]
    have htail : 0 ≤ ∫ s in t..T, c s ^ 2 :=
      intervalIntegral.integral_nonneg htT (fun s _ => sq_nonneg _)
    linarith
  calc (perModeConvolution lam c t) ^ 2
      ≤ duhamelKernelSqIntegral lam t * ∫ s in (0 : ℝ)..t, (c s) ^ 2 := hkernel
    _ ≤ T * ∫ s in (0 : ℝ)..T, (c s) ^ 2 := by
        apply mul_le_mul hmass_le hintegral_le hintegral_t_nn hT

end Parabolic
end Analysis
end DifferentialGeometry
end
end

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
