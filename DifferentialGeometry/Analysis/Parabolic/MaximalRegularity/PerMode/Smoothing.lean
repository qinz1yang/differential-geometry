module

public import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.PerMode.Endpoint

@[expose] public section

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
