module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Order.Filter.Finite
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.TietzeExtension
public import DifferentialGeometry.Analysis.Order.FinitePositive
public import DifferentialGeometry.Analysis.Complex.FirstOrderSystems.FiniteOrder
public import DifferentialGeometry.Analysis.Elliptic.Planar.FirstOrderReduction
public import DifferentialGeometry.Analysis.Elliptic.Planar.PolarRoot
public import DifferentialGeometry.Analysis.Elliptic.Planar.PolarZeroLocalization

@[expose] public section

section
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace DifferentialGeometry.Analysis

private theorem hasDerivAt_angular_monomial (c : ℂ) (n : ℕ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => (c * (Complex.exp ((t : ℂ) * Complex.I)) ^ n).re)
      ((c * (Complex.exp ((θ : ℂ) * Complex.I)) ^ n * (n : ℂ) * Complex.I).re) θ := by
  have hd := ((((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).const_mul
    (n : ℂ)).cexp.const_mul c)
  have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hd
  simpa only [Function.comp_def, id_eq, Complex.ofReal_one, one_mul, Complex.reCLM_apply,
    Complex.exp_nat_mul, mul_assoc] using hreal

theorem finite_simple_zeros_real_monomial_on_circle
    {c : ℂ} (hc : c ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    Set.Finite {θ : ℝ | θ ∈ Icc 0 (2 * Real.pi) ∧
      (c * (Complex.exp ((θ : ℂ) * Complex.I)) ^ n).re = 0} ∧
    ∀ θ : ℝ, (c * (Complex.exp ((θ : ℂ) * Complex.I)) ^ n).re = 0 →
      deriv (fun t : ℝ => (c * (Complex.exp ((t : ℂ) * Complex.I)) ^ n).re) θ ≠ 0 := by
  let h : ℝ → ℝ := fun θ => (c * (Complex.exp ((θ : ℂ) * Complex.I)) ^ n).re
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (by decide : 0 < 2) hn).ne'
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have hsimple (θ : ℝ) (hz : h θ = 0) : deriv h θ ≠ 0 := by
    intro hd
    rw [(hasDerivAt_angular_monomial c n θ).deriv] at hd
    have himmul :
        -((c * (Complex.exp ((θ : ℂ) * Complex.I)) ^ n).im * (n : ℝ)) = 0 := by
      simpa only [Complex.mul_I_re, Complex.mul_im, Complex.natCast_re,
        Complex.natCast_im, mul_zero, zero_add] using hd
    have him : (c * (Complex.exp ((θ : ℂ) * Complex.I)) ^ n).im = 0 :=
      (mul_eq_zero.mp (neg_eq_zero.mp himmul)).resolve_right hnR
    have hw : c * (Complex.exp ((θ : ℂ) * Complex.I)) ^ n = 0 :=
      Complex.ext hz him
    exact (mul_ne_zero hc (pow_ne_zero n (Complex.exp_ne_zero _))) hw
  have han : AnalyticOnNhd ℝ h univ := by
    intro θ _
    have hcomplex : AnalyticAt ℂ
        (fun z : ℂ => c * (Complex.exp (z * Complex.I)) ^ n) (θ : ℂ) :=
      analyticAt_const.mul ((analyticAt_id.mul analyticAt_const).cexp'.pow n)
    have hreal : AnalyticAt ℝ
        (fun z : ℂ => c * (Complex.exp (z * Complex.I)) ^ n) (θ : ℂ) :=
      hcomplex.restrictScalars
    exact (Complex.reCLM.analyticAt _).comp
      (hreal.comp (Complex.ofRealCLM.analyticAt θ))
  have hfinite : Set.Finite {θ : ℝ | θ ∈ Icc 0 (2 * Real.pi) ∧ h θ = 0} := by
    rcases han.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with
      hzero | hdiscrete
    · have heq : h = fun _ => 0 := funext fun θ => hzero (mem_univ θ)
      have hcontra := hsimple 0 (congrFun heq 0)
      rw [heq, deriv_const] at hcontra
      exact False.elim (hcontra rfl)
    · have hwithin : {θ : ℝ | h θ ≠ 0} ∈ codiscreteWithin (Icc 0 (2 * Real.pi)) :=
        Filter.codiscreteWithin_mono (subset_univ _) hdiscrete
      apply ((isCompact_Icc : IsCompact (Icc (0 : ℝ) (2 * Real.pi))).finite_sdiff_of_mem_codiscreteWithin
        hwithin).subset
      rintro θ ⟨hθ, hzero⟩
      exact ⟨hθ, fun hne => hne hzero⟩
  exact ⟨hfinite, hsimple⟩

end DifferentialGeometry.Analysis
end
end

section
set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology
namespace DifferentialGeometry.Analysis

private theorem complex_power_real_factor_zero
    {a : ℂ} {k : ℕ} (hk : 0 < k) {K : ℂ → ℂ}
    (hK : ContinuousAt K a)
    (hreal : ∀ᶠ z in 𝓝 a, ((z - a) ^ k * K z).im = 0) :
    K a = 0 := by
  have hdir (u : ℂ) : (u ^ k * K a).im = 0 := by
    have ht : Tendsto (fun t : ℝ => a + (t : ℂ) * u)
        (𝓝[>] (0 : ℝ)) (𝓝 a) := by
      have hc : Continuous (fun t : ℝ => a + (t : ℂ) * u) := by fun_prop
      simpa only [Complex.ofReal_zero, zero_mul, add_zero] using
        (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun t : ℝ => (u ^ k * K (a + (t : ℂ) * u)).im)
        (𝓝[>] (0 : ℝ)) (𝓝 ((u ^ k * K a).im)) :=
      Complex.continuous_im.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (hK.tendsto.comp ht))
    have heq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (u ^ k * K (a + (t : ℂ) * u)).im = 0 := by
      filter_upwards [ht.eventually hreal, self_mem_nhdsWithin] with t hz htpos
      have htpos' : 0 < t := htpos
      rw [add_sub_cancel_left, mul_pow, mul_assoc] at hz
      have hz' : t ^ k * (u ^ k * K (a + (t : ℂ) * u)).im = 0 := by
        simpa only [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero] using hz
      exact (mul_eq_zero.mp hz').resolve_left (pow_ne_zero _ (ne_of_gt htpos'))
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (heq.mono fun _ h => h.symm))
  have him : (K a).im = 0 := by simpa using hdir 1
  have hroot : (Complex.I ^ (k⁻¹ : ℂ)) ^ k = Complex.I :=
    Complex.cpow_nat_inv_pow _ (ne_of_gt hk)
  have hre : (K a).re = 0 := by
    simpa only [hroot, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add] using hdir (Complex.I ^ (k⁻¹ : ℂ))
  exact Complex.ext hre him

private theorem exists_first_component_factor_of_real_second
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {a : ℂ} (ha : a ∈ Ω)
    {ξ : ℂ → ℂ × ℂ} {P : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    (hP : ContinuousOn P Ω) (hunit : IsUnit (P a))
    (hF : AnalyticAt ℂ (fun z => Ring.inverse (P z) (ξ z)) a)
    (hgerm : ¬ ∀ᶠ z in 𝓝 a, ξ z = 0)
    (hzero : ξ a = 0) (hreal : ∀ z, (ξ z).2.im = 0) :
    ∃ U : Set ℂ, IsOpen U ∧ a ∈ U ∧ U ⊆ Ω ∧
      ∃ k : ℕ, k = analyticOrderNatAt (fun z => Ring.inverse (P z) (ξ z)) a ∧
        1 ≤ k ∧ ∃ b : ℂ → ℂ, ContinuousOn b U ∧ b a ≠ 0 ∧
          ∀ z ∈ U, (ξ z).1 = (z - a) ^ k * b z := by
  have hP0 : ContDiffAt ℝ 0 P a :=
    contDiffAt_zero.mpr ⟨Ω, hΩ.mem_nhds ha, hP⟩
  obtain ⟨_, G, _, _, hK, hKne, hfactor⟩ :=
    exists_finite_order_factor_of_analytic_inverse_gauge hP0 hunit hF hgerm
  let K : ℂ → ℂ × ℂ := fun z => P z (G z)
  let k := analyticOrderNatAt (fun z => Ring.inverse (P z) (ξ z)) a
  change ContDiffAt ℝ 0 K a at hK
  change K a ≠ 0 at hKne
  change ∀ᶠ z in 𝓝 a, ξ z = (z - a) ^ k • K z at hfactor
  have hk : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro hk0
    have hh := hfactor.self_of_nhds
    rw [hk0, pow_zero, one_smul, hzero] at hh
    exact hKne hh.symm
  have hKr : ∀ᶠ z in 𝓝 a, ((z - a) ^ k * (K z).2).im = 0 := by
    filter_upwards [hfactor] with z hz
    have hr := hreal z
    rw [hz] at hr
    simpa only [Prod.smul_snd, smul_eq_mul] using hr
  have hK2 : (K a).2 = 0 :=
    complex_power_real_factor_zero hk hK.continuousAt.snd hKr
  have hK1 : (K a).1 ≠ 0 := by
    intro hh
    apply hKne
    exact Prod.ext hh hK2
  obtain ⟨s, hs, hKs⟩ := contDiffAt_zero.mp hK
  have hN : s ∩ Ω ∩ {z | ξ z = (z - a) ^ k • K z} ∈ 𝓝 a :=
    inter_mem (inter_mem hs (hΩ.mem_nhds ha)) hfactor
  obtain ⟨U, hUs, hUo, haU⟩ := mem_nhds_iff.mp hN
  refine ⟨U, hUo, haU, fun z hz => (hUs hz).1.2, k, rfl, hk,
    fun z => (K z).1, (hKs.mono (fun z hz => (hUs hz).1.1)).fst, hK1, ?_⟩
  intro z hz
  have hh := congrArg Prod.fst (hUs hz).2
  simpa only [Prod.smul_fst, smul_eq_mul] using hh

theorem exists_planar_gradient_factor_of_analytic_inverse_gauge
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {a : ℂ} (ha : a ∈ Ω)
    {v : ℂ → ℝ} {P : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    (hP : ContinuousOn P Ω) (hunit : IsUnit (P a))
    (hF : AnalyticAt ℂ (fun z => Ring.inverse (P z) (planarGradientSection v z)) a)
    (hgerm : ¬ ∀ᶠ z in 𝓝 a, v z = 0)
    (hvalue : v a = 0) (hgradient : fderiv ℝ v a = 0) :
    ∃ U : Set ℂ, IsOpen U ∧ a ∈ U ∧ U ⊆ Ω ∧
      ∃ k : ℕ,
        k = analyticOrderNatAt
          (fun z => Ring.inverse (P z) (planarGradientSection v z)) a ∧
        1 ≤ k ∧ ∃ b : ℂ → ℂ, ContinuousOn b U ∧ b a ≠ 0 ∧
          ∀ z ∈ U, planarComplexGradient v z = (z - a) ^ k * b z := by
  have hsection : ¬ ∀ᶠ z in 𝓝 a, planarGradientSection v z = 0 := by
    intro hz
    apply hgerm
    filter_upwards [hz] with z hzz
    exact ((planarGradientSection_eq_zero_iff v z).mp hzz).1
  have hzero : planarGradientSection v a = 0 :=
    (planarGradientSection_eq_zero_iff v a).mpr ⟨hvalue, hgradient⟩
  have hreal : ∀ z, (planarGradientSection v z).2.im = 0 := by
    intro z
    simp only [planarGradientSection, Complex.ofReal_im]
  exact exists_first_component_factor_of_real_second hΩ ha hP hunit hF
    hsection hzero hreal

theorem planar_scalar_zero_germ_or_gradient_factor_of_critical_zero
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {a : ℂ} (ha : a ∈ Ω)
    {v : ℂ → ℝ} {P : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    (hP : ContinuousOn P Ω) (hunit : IsUnit (P a))
    (hF : AnalyticAt ℂ (fun z => Ring.inverse (P z) (planarGradientSection v z)) a)
    (hvalue : v a = 0) (hgradient : fderiv ℝ v a = 0) :
    (∀ᶠ z in 𝓝 a, v z = 0) ∨
      ∃ U : Set ℂ, IsOpen U ∧ a ∈ U ∧ U ⊆ Ω ∧
        ∃ k : ℕ,
          k = analyticOrderNatAt
            (fun z => Ring.inverse (P z) (planarGradientSection v z)) a ∧
          1 ≤ k ∧ ∃ b : ℂ → ℂ, ContinuousOn b U ∧ b a ≠ 0 ∧
            ∀ z ∈ U, planarComplexGradient v z = (z - a) ^ k * b z := by
  by_cases hgerm : ∀ᶠ z in 𝓝 a, v z = 0
  · exact Or.inl hgerm
  · exact Or.inr (exists_planar_gradient_factor_of_analytic_inverse_gauge
      hΩ ha hP hunit hF hgerm hvalue hgradient)

end DifferentialGeometry.Analysis
end
end

section
set_option autoImplicit false
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Interval
namespace DifferentialGeometry.Analysis

private def polarCircle (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

private theorem smooth_polarCircle : ContDiff ℝ ∞ polarCircle :=
  Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)

private theorem deriv_polarCircle (θ : ℝ) :
    HasDerivAt polarCircle (Complex.I * polarCircle θ) θ := by
  change HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) _ θ
  simpa [polarCircle, mul_comm] using
    (((hasDerivAt_id θ).ofReal_comp).mul_const Complex.I).cexp

private theorem norm_polarCircle (θ : ℝ) : ‖polarCircle θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

private theorem polarCircle_periodic : Function.Periodic polarCircle (2 * Real.pi) := by
  intro θ
  simpa only [polarCircle, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.exp_mul_I_periodic (θ : ℂ)

private theorem exists_continuous_extension_complex {s : Set ℂ} (hs : IsClosed s)
    {b : ℂ → ℂ} (hb : ContinuousOn b s) :
    ∃ B : ℂ → ℂ, Continuous B ∧ EqOn B b s := by
  let : TietzeExtension ℂ :=
    TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  obtain ⟨B, hB⟩ :=
    (⟨fun z : s => b z, hb.domRestrict⟩ : C(s, ℂ)).exists_restrict_eq hs
  refine ⟨B, B.continuous, ?_⟩
  intro z hz
  exact congrArg (fun f : C(s, ℂ) => f ⟨z, hz⟩) hB

private def polarIntegral (a : ℂ) (k : ℕ) (B : ℂ → ℂ) (p : ℝ × ℝ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..1,
    t ^ k * (polarCircle p.2 ^ (k + 1) * B (a + (t * p.1) • polarCircle p.2)).re

private theorem continuous_polarIntegral (a : ℂ) (k : ℕ) {B : ℂ → ℂ}
    (hB : Continuous B) : Continuous (polarIntegral a k B) := by
  have hc := smooth_polarCircle.continuous
  apply continuous_const.mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun p : (ℝ × ℝ) × ℝ =>
    p.2 ^ k * (polarCircle p.1.2 ^ (k + 1) *
      B (a + (p.2 * p.1.1) • polarCircle p.1.2)).re)
  fun_prop

private theorem polarIntegral_zero (a : ℂ) (k : ℕ) (B : ℂ → ℂ) (θ : ℝ) :
    polarIntegral a k B (0, θ) =
      (2 / ((k + 1 : ℕ) : ℝ)) * (B a * polarCircle θ ^ (k + 1)).re := by
  simp only [polarIntegral, mul_zero, zero_smul, add_zero]
  rw [intervalIntegral.integral_mul_const, integral_pow]
  simp only [one_pow, Nat.cast_add, Nat.cast_one, zero_pow (Nat.succ_ne_zero k), sub_zero]
  rw [mul_comm (polarCircle θ ^ (k + 1)) (B a)]
  ring

private theorem polarIntegral_periodic (a : ℂ) (k : ℕ) (B : ℂ → ℂ) (r : ℝ) :
    Function.Periodic (fun θ => polarIntegral a k B (r, θ)) (2 * Real.pi) := by
  intro θ
  simp only [polarIntegral, polarCircle_periodic θ]

private theorem polar_segment_mem {a : ℂ} {ε r t : ℝ} (hr : r ∈ Ico 0 ε) (ht : t ∈ Icc 0 1) (θ : ℝ) :
    a + (t * r) • polarCircle θ ∈ closedBall a ε := by
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    norm_polarCircle, mul_one, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1 hr.1)]
  calc t * r ≤ 1 * r := mul_le_mul_of_nonneg_right ht.2 hr.1
    _ ≤ ε := by simpa using hr.2.le

private theorem polar_radial_identity {Ω : Set ℂ} (hΩ : IsOpen Ω) {a : ℂ}
    {v : ℂ → ℝ} (hv : ContDiffOn ℝ 1 v Ω) (hva : v a = 0)
    (k : ℕ) {B : ℂ → ℂ} (hB : Continuous B)
    {ε : ℝ} (hball : closedBall a ε ⊆ Ω)
    (hDv : ∀ z ∈ closedBall a ε, ∀ w : ℂ,
      fderiv ℝ v z w = 2 * (w * ((z - a) ^ k * B z)).re)
    {r : ℝ} (hr : r ∈ Ico 0 ε) (θ : ℝ) :
    v (a + r • polarCircle θ) = r ^ (k + 1) * polarIntegral a k B (r, θ) := by
  have hderiv (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt (fun s : ℝ => v (a + (s * r) • polarCircle θ))
        (r ^ (k + 1) * (2 * (t ^ k *
          (polarCircle θ ^ (k + 1) * B (a + (t * r) • polarCircle θ)).re))) t := by
    have hz := polar_segment_mem (a := a) hr ht θ
    have hd := ((hv _ (hball hz)).contDiffAt (hΩ.mem_nhds (hball hz))).differentiableAt
      (by norm_num)
    have hp : HasDerivAt (fun s : ℝ => a + (s * r) • polarCircle θ)
        (r • polarCircle θ) t := by
      simpa using (((hasDerivAt_id t).mul_const r).smul_const (polarCircle θ)).const_add a
    convert hd.hasFDerivAt.comp_hasDerivAt t hp using 1 <;> try rfl
    rw [hDv _ hz]
    simp [add_sub_cancel_left, Complex.real_smul, mul_pow, ← Complex.ofReal_pow, pow_succ,
      Complex.mul_re, Complex.mul_im]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => r ^ (k + 1) * (2 *
      (t ^ k * (polarCircle θ ^ (k + 1) * B (a + (t * r) • polarCircle θ)).re))) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hderiv t (by simpa using ht)) hint
  simp only [one_mul, zero_mul, zero_smul, add_zero, hva, sub_zero] at hh
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hh
  exact hh.symm

private theorem polar_data_on_ball {Ω : Set ℂ} (hΩ : IsOpen Ω) {a : ℂ}
    {v : ℂ → ℝ} (hv : ContDiffOn ℝ 1 v Ω) (hva : v a = 0)
    (k : ℕ) {B : ℂ → ℂ} (hB : Continuous B)
    {ε : ℝ} (hball : closedBall a ε ⊆ Ω)
    (hDv : ∀ z ∈ closedBall a ε, ∀ w : ℂ,
      fderiv ℝ v z w = 2 * (w * ((z - a) ^ k * B z)).re) :
    ∃ W A R : (ℝ × ℝ) → ℝ,
      ContinuousOn W (Ico 0 ε ×ˢ univ) ∧
      ContDiffOn ℝ 1 W (Ioo 0 ε ×ˢ univ) ∧
      (∀ r ∈ Ico 0 ε, ∀ θ, v (a + r • polarCircle θ) = r ^ (k + 1) * W (r, θ)) ∧
      (∀ θ, W (0, θ) = (2 / ((k + 1 : ℕ) : ℝ)) * (B a * polarCircle θ ^ (k + 1)).re) ∧
      ContinuousOn A (Ico 0 ε ×ˢ univ) ∧
      (∀ r ∈ Ico 0 ε, ∀ θ, HasDerivAt (fun t => W (r, t)) (A (r, θ)) θ) ∧
      (∀ θ, A (0, θ) = 2 * (Complex.I * B a * polarCircle θ ^ (k + 1)).re) ∧
      (∀ r ∈ Ioo 0 ε, ∀ θ, A (r, θ) =
        2 * ((Complex.I * polarCircle θ ^ (k + 1)) * B (a + r • polarCircle θ)).re) ∧
      ContinuousOn R (Ico 0 ε ×ˢ univ) ∧
      (∀ θ, R (0, θ) = 0) ∧
      (∀ r ∈ Ioo 0 ε, ∀ θ, R (r, θ) = r * fderiv ℝ W (r, θ) (1, 0)) ∧
      (∀ r ∈ Ico 0 ε, Function.Periodic (fun θ => W (r, θ)) (2 * Real.pi)) := by
  let W := polarIntegral a k B
  let A : (ℝ × ℝ) → ℝ := fun p =>
    2 * ((Complex.I * polarCircle p.2 ^ (k + 1)) * B (a + p.1 • polarCircle p.2)).re
  let R : (ℝ × ℝ) → ℝ := fun p =>
    2 * (polarCircle p.2 ^ (k + 1) * B (a + p.1 • polarCircle p.2)).re -
      ((k + 1 : ℕ) : ℝ) * W p
  have hc := smooth_polarCircle
  have hmap : ContDiff ℝ ∞ (fun p : ℝ × ℝ => a + p.1 • polarCircle p.2) := by fun_prop
  have hmem {r : ℝ} (hr : r ∈ Ico 0 ε) (θ : ℝ) :
      a + r • polarCircle θ ∈ closedBall a ε := by
    simpa using polar_segment_mem (a := a) hr (show (1 : ℝ) ∈ Icc 0 1 by simp) θ
  have hfactor {r : ℝ} (hr : r ∈ Ico 0 ε) (θ : ℝ) :=
    polar_radial_identity hΩ hv hva k hB hball hDv hr θ
  have hWq (p : ℝ × ℝ) (hp : p ∈ Ioo 0 ε ×ˢ (univ : Set ℝ)) :
      W p = v (a + p.1 • polarCircle p.2) / p.1 ^ (k + 1) := by
    apply (eq_div_iff (pow_ne_zero _ hp.1.1.ne')).2
    simpa only [mul_comm] using (hfactor ⟨hp.1.1.le, hp.1.2⟩ p.2).symm
  have hW : ContDiffOn ℝ 1 W (Ioo 0 ε ×ˢ (univ : Set ℝ)) := by
    have hcomp : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => v (a + p.1 • polarCircle p.2))
        (Ioo 0 ε ×ˢ (univ : Set ℝ)) := hv.comp (hmap.of_le (by simp)).contDiffOn
      (fun p hp => hball (hmem ⟨hp.1.1.le, hp.1.2⟩ p.2))
    have hh := hcomp.div (contDiffOn_fst.pow (k + 1))
      (fun p hp => pow_ne_zero _ hp.1.1.ne')
    exact hh.congr (fun p hp => hWq p hp)
  have hWc : Continuous W := continuous_polarIntegral a k hB
  have hAc : Continuous A := by dsimp [A]; fun_prop
  have hRc : Continuous R := by dsimp [R]; fun_prop
  have hzero (θ : ℝ) : W (0, θ) =
      (2 / ((k + 1 : ℕ) : ℝ)) * (B a * polarCircle θ ^ (k + 1)).re :=
    polarIntegral_zero a k B θ
  have hn : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hangular (r : ℝ) (hr : r ∈ Ico 0 ε) (θ : ℝ) :
      HasDerivAt (fun t => W (r, t)) (A (r, θ)) θ := by
    by_cases hr0 : r = 0
    · subst r
      have hd := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ
        (((deriv_polarCircle θ).pow (k + 1)).const_mul (B a))).const_mul
          (2 / ((k + 1 : ℕ) : ℝ))
      have heq : (fun t => W (0, t)) =
          (fun t => (2 / ((k + 1 : ℕ) : ℝ)) * (B a * polarCircle t ^ (k + 1)).re) :=
        funext hzero
      rw [heq]
      convert hd using 1 <;> try rfl
      simp [A, pow_succ, Complex.mul_re, Complex.mul_im]
      field_simp
      ring
    · have hp : (r, θ) ∈ Ioo 0 ε ×ˢ (univ : Set ℝ) :=
        ⟨⟨lt_of_le_of_ne hr.1 (Ne.symm hr0), hr.2⟩, mem_univ θ⟩
      have hdv := ((hv _ (hball (hmem hr θ))).contDiffAt
        (hΩ.mem_nhds (hball (hmem hr θ)))).differentiableAt (by norm_num)
      have harg : HasDerivAt (fun t : ℝ => a + r • polarCircle t)
          (r • (Complex.I * polarCircle θ)) θ :=
        ((deriv_polarCircle θ).const_smul r).const_add a
      have hd := (hdv.hasFDerivAt.comp_hasDerivAt θ harg).div_const (r ^ (k + 1))
      have hdeq : fderiv ℝ v (a + r • polarCircle θ)
          (r • (Complex.I * polarCircle θ)) / r ^ (k + 1) = A (r, θ) := by
        apply (div_eq_iff (pow_ne_zero _ hr0)).2
        rw [hDv _ (hmem hr θ)]
        dsimp [A]
        simp [add_sub_cancel_left, mul_pow, ← Complex.ofReal_pow,
          pow_succ, Complex.mul_re, Complex.mul_im]
        ring
      rw [hdeq] at hd
      exact hd.congr_of_eventuallyEq (Eventually.of_forall
        (fun t => hWq (r, t) ⟨hp.1, mem_univ t⟩))
  have hRzero (θ : ℝ) : R (0, θ) = 0 := by
    simp only [R, zero_smul, add_zero]
    rw [hzero]
    rw [mul_comm (polarCircle θ ^ (k + 1)) (B a)]
    field_simp
    ring
  have hradial (r : ℝ) (hr : r ∈ Ioo 0 ε) (θ : ℝ) :
      R (r, θ) = r * fderiv ℝ W (r, θ) (1, 0) := by
    have hp : (r, θ) ∈ Ioo 0 ε ×ˢ (univ : Set ℝ) := ⟨hr, mem_univ θ⟩
    have hWd := ((hW _ hp).contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)).differentiableAt
      (by norm_num)
    have hpair : HasDerivAt (fun s : ℝ => (s, θ)) (1, 0) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r θ)
    have hdW := hWd.hasFDerivAt.comp_hasDerivAt r hpair
    have hdprod := ((hasDerivAt_id r).pow (k + 1)).mul hdW
    have hdv := ((hv _ (hball (hmem ⟨hr.1.le, hr.2⟩ θ))).contDiffAt
      (hΩ.mem_nhds (hball (hmem ⟨hr.1.le, hr.2⟩ θ)))).differentiableAt (by norm_num)
    have hd := hdv.hasFDerivAt.comp_hasDerivAt r
      (((hasDerivAt_id r).smul_const (polarCircle θ)).const_add a)
    have hevent : (fun s : ℝ => v (a + s • polarCircle θ)) =ᶠ[𝓝 r]
        (fun s : ℝ => s ^ (k + 1) * W (s, θ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
      exact hfactor ⟨hs.1.le, hs.2⟩ θ
    have heq := hd.unique (hdprod.congr_of_eventuallyEq hevent)
    simp only [Nat.add_sub_cancel, mul_one, one_smul, Function.comp_apply,
      id_eq, Pi.pow_apply] at heq
    rw [hDv _ (hmem ⟨hr.1.le, hr.2⟩ θ)] at heq
    have halg : 2 * (polarCircle θ *
        ((a + r • polarCircle θ - a) ^ k * B (a + r • polarCircle θ))).re =
        r ^ k * (2 * (polarCircle θ ^ (k + 1) * B (a + r • polarCircle θ)).re) := by
      simp [add_sub_cancel_left, Complex.real_smul, mul_pow, ← Complex.ofReal_pow,
        pow_succ, Complex.mul_re, Complex.mul_im]
      ring
    rw [halg, show r ^ (k + 1) = r ^ k * r from pow_succ r k] at heq
    have heq' : 2 * (polarCircle θ ^ (k + 1) * B (a + r • polarCircle θ)).re =
        ((k + 1 : ℕ) : ℝ) * W (r, θ) + r * fderiv ℝ W (r, θ) (1, 0) := by
      apply (mul_left_cancel₀ (pow_ne_zero k hr.1.ne'))
      convert heq using 1
      ring
    change 2 * (polarCircle θ ^ (k + 1) * B (a + r • polarCircle θ)).re -
      ((k + 1 : ℕ) : ℝ) * W (r, θ) = r * fderiv ℝ W (r, θ) (1, 0)
    linarith
  refine ⟨W, A, R, hWc.continuousOn, hW, (fun r hr θ => hfactor hr θ), hzero, hAc.continuousOn,
    hangular, ?_, ?_, hRc.continuousOn, hRzero, hradial, ?_⟩
  · intro θ
    simp [A, mul_comm, mul_left_comm, mul_assoc]
  · intro r _ θ
    rfl
  · intro r _
    exact polarIntegral_periodic a k B r

private theorem exists_polar_data_of_fderiv_factor {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {a : ℂ} (ha : a ∈ Ω) {v : ℂ → ℝ} (hv : ContDiffOn ℝ 1 v Ω)
    (hva : v a = 0) (k : ℕ) {b : ℂ → ℂ} (hb : ContinuousOn b Ω)
    (hDv : ∀ z ∈ Ω, ∀ w : ℂ,
      fderiv ℝ v z w = 2 * (w * ((z - a) ^ k * b z)).re) :
    ∃ ε > 0, closedBall a ε ⊆ Ω ∧ ∃ W A R : (ℝ × ℝ) → ℝ,
      ContinuousOn W (Ico 0 ε ×ˢ univ) ∧
      ContDiffOn ℝ 1 W (Ioo 0 ε ×ˢ univ) ∧
      (∀ r ∈ Ico 0 ε, ∀ θ : ℝ, v (a + r • Complex.exp ((θ : ℂ) * Complex.I)) = r ^ (k + 1) * W (r, θ)) ∧
      (∀ θ : ℝ, W (0, θ) = (2 / ((k + 1 : ℕ) : ℝ)) * (b a * Complex.exp ((θ : ℂ) * Complex.I) ^ (k + 1)).re) ∧
      ContinuousOn A (Ico 0 ε ×ˢ univ) ∧
      (∀ r ∈ Ico 0 ε, ∀ θ : ℝ, HasDerivAt (fun t => W (r, t)) (A (r, θ)) θ) ∧
      (∀ θ : ℝ, A (0, θ) = 2 * (Complex.I * b a * Complex.exp ((θ : ℂ) * Complex.I) ^ (k + 1)).re) ∧
      (∀ r ∈ Ioo 0 ε, ∀ θ : ℝ, A (r, θ) =
        2 * ((Complex.I * Complex.exp ((θ : ℂ) * Complex.I) ^ (k + 1)) * b (a + r • Complex.exp ((θ : ℂ) * Complex.I))).re) ∧
      ContinuousOn R (Ico 0 ε ×ˢ univ) ∧
      (∀ θ : ℝ, R (0, θ) = 0) ∧
      (∀ r ∈ Ioo 0 ε, ∀ θ : ℝ, R (r, θ) = r * fderiv ℝ W (r, θ) (1, 0)) ∧
      (∀ r ∈ Ico 0 ε, Function.Periodic (fun θ => W (r, θ)) (2 * Real.pi)) := by
  obtain ⟨η, hη, hηΩ⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds ha)
  let ε := η / 2
  have hε : 0 < ε := half_pos hη
  have hball : closedBall a ε ⊆ Ω :=
    (closedBall_subset_ball (half_lt_self hη)).trans hηΩ
  obtain ⟨B, hB, hBb⟩ := exists_continuous_extension_complex isClosed_closedBall (hb.mono hball)
  have hBa : B a = b a := hBb (mem_closedBall_self hε.le)
  have hdB (z : ℂ) (hz : z ∈ closedBall a ε) (w : ℂ) :
      fderiv ℝ v z w = 2 * (w * ((z - a) ^ k * B z)).re := by
    rw [hBb hz]
    exact hDv z (hball hz) w
  obtain ⟨W, A, R, hWc, hW, hfactor, hzero, hAc, hangular, hA0, hA,
    hRc, hR0, hR, hperiod⟩ := polar_data_on_ball hΩ hv hva k hB hball hdB
  refine ⟨ε, hε, hball, W, A, R, hWc, hW, hfactor, ?_, hAc, hangular,
    ?_, ?_, hRc, hR0, hR, hperiod⟩
  · intro θ
    simpa only [hBa, polarCircle] using hzero θ
  · intro θ
    simpa only [hBa, polarCircle] using hA0 θ
  · intro r hr θ
    have hm : a + r • polarCircle θ ∈ closedBall a ε := by
      simpa using polar_segment_mem (a := a) ⟨hr.1.le, hr.2⟩
        (show (1 : ℝ) ∈ Icc 0 1 by simp) θ
    have hh := hA r hr θ
    rw [hBb hm] at hh
    simpa only [polarCircle] using hh

private theorem realLinearMap_eq_twice_re (L : ℂ →L[ℝ] ℝ) (w : ℂ) :
    L w = 2 * (w * (⟨L 1 / 2, -L Complex.I / 2⟩ : ℂ)).re := by
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hw, map_add, map_smul, map_smul]
  simp only [Complex.mul_re, smul_eq_mul]
  ring

theorem exists_polar_data_of_complex_gradient_factor {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {a : ℂ} (ha : a ∈ Ω) {v : ℂ → ℝ} (hv : ContDiffOn ℝ 1 v Ω)
    (hva : v a = 0) (k : ℕ) {b : ℂ → ℂ} (hb : ContinuousOn b Ω)
    (hfactor : ∀ z ∈ Ω, planarComplexGradient v z = (z - a) ^ k * b z) :
    ∃ ε > 0, closedBall a ε ⊆ Ω ∧ ∃ W A R : (ℝ × ℝ) → ℝ,
      ContinuousOn W (Ico 0 ε ×ˢ univ) ∧
      ContDiffOn ℝ 1 W (Ioo 0 ε ×ˢ univ) ∧
      (∀ r ∈ Ico 0 ε, ∀ θ : ℝ, v (a + r • Complex.exp ((θ : ℂ) * Complex.I)) = r ^ (k + 1) * W (r, θ)) ∧
      (∀ θ : ℝ, W (0, θ) = (2 / ((k + 1 : ℕ) : ℝ)) * (b a * Complex.exp ((θ : ℂ) * Complex.I) ^ (k + 1)).re) ∧
      ContinuousOn A (Ico 0 ε ×ˢ univ) ∧
      (∀ r ∈ Ico 0 ε, ∀ θ : ℝ, HasDerivAt (fun t => W (r, t)) (A (r, θ)) θ) ∧
      (∀ θ : ℝ, A (0, θ) = 2 * (Complex.I * b a * Complex.exp ((θ : ℂ) * Complex.I) ^ (k + 1)).re) ∧
      (∀ r ∈ Ioo 0 ε, ∀ θ : ℝ, A (r, θ) =
        2 * ((Complex.I * Complex.exp ((θ : ℂ) * Complex.I) ^ (k + 1)) * b (a + r • Complex.exp ((θ : ℂ) * Complex.I))).re) ∧
      ContinuousOn R (Ico 0 ε ×ˢ univ) ∧
      (∀ θ : ℝ, R (0, θ) = 0) ∧
      (∀ r ∈ Ioo 0 ε, ∀ θ : ℝ, R (r, θ) = r * fderiv ℝ W (r, θ) (1, 0)) ∧
      (∀ r ∈ Ico 0 ε, Function.Periodic (fun θ => W (r, θ)) (2 * Real.pi)) := by
  apply exists_polar_data_of_fderiv_factor hΩ ha hv hva k hb
  intro z hz w
  rw [realLinearMap_eq_twice_re (fderiv ℝ v z) w]
  change 2 * (w * planarComplexGradient v z).re = _
  rw [hfactor z hz]

end DifferentialGeometry.Analysis
end
end

set_option autoImplicit false
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

theorem exists_polar_angle_in_Icc (z : ℂ) :
    ∃ θ ∈ Icc 0 (2 * Real.pi),
      (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = z := by
  by_cases harg : 0 ≤ z.arg
  · refine ⟨z.arg, ⟨harg, ?_⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    linarith [Complex.arg_le_pi z, Real.pi_pos]
  · have hn : z.arg < 0 := lt_of_not_ge harg
    refine ⟨z.arg + 2 * Real.pi, ⟨?_, ?_⟩, ?_⟩
    · linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
    · linarith
    · have hp : Complex.exp (((z.arg + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((z.arg : ℂ) * Complex.I) := by
        simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
          using Complex.exp_mul_I_periodic (z.arg : ℂ)
      rw [hp]
      exact Complex.norm_mul_exp_arg_mul_I z

private theorem exists_finite_polar_arcs
    {ε : ℝ} (hε : 0 < ε) {W A R : ℝ × ℝ → ℝ}
    (hWc : ContinuousOn W (Ico 0 ε ×ˢ (univ : Set ℝ)))
    (hAc : ContinuousOn A (Ico 0 ε ×ˢ (univ : Set ℝ)))
    (hRc : ContinuousOn R (Ico 0 ε ×ˢ (univ : Set ℝ)))
    (hWd : ContDiffOn ℝ 1 W (Ioo 0 ε ×ˢ (univ : Set ℝ)))
    (hd : ∀ r ∈ Ico 0 ε, ∀ t, HasDerivAt (fun s => W (r, s)) (A (r, t)) t)
    (hRzero : ∀ t, R (0, t) = 0)
    (hReq : ∀ r ∈ Ioo 0 ε, ∀ t, R (r, t) = r * fderiv ℝ W (r, t) (1, 0))
    {J : Set ℝ} (hJ : IsCompact J)
    (hfinite : Set.Finite {t : ℝ | t ∈ J ∧ W (0, t) = 0})
    (hsimple : ∀ t ∈ J, W (0, t) = 0 → A (0, t) ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ε ∧
      ∃ Γ : {t : ℝ // t ∈ J ∧ W (0, t) = 0} → ℝ → ℂ,
        (∀ s, Γ s 0 = 0 ∧ ContDiffOn ℝ 1 (Γ s) (Ioo (-ρ) ρ) ∧
          HasDerivAt (Γ s) (Complex.exp (((s : ℝ) : ℂ) * Complex.I)) 0 ∧
          ∀ r ∈ Ico 0 ρ, ∃ t : ℝ,
            Γ s r = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∧ W (r, t) = 0) ∧
        ∀ r ∈ Ico 0 ρ, ∀ t ∈ J, W (r, t) = 0 →
          ∃ s, Γ s r = (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
  classical
  let Z : Set ℝ := {t | t ∈ J ∧ W (0, t) = 0}
  let : Fintype Z := hfinite.fintype
  have hroots (s : Z) := exists_polar_root_arc_of_simple_angular_zero
    hε hWc hAc hRc hWd hd hRzero hReq s.property.2
      (hsimple s s.property.1 s.property.2)
  choose rad δ θ Γ hrad hradε hδ hθzero hθc hθd hroot huniq hweighted
    hΓzero hΓeq hΓd hΓderiv using hroots
  let O : Set ℝ := ⋃ s : Z, Metric.ball (s : ℝ) (δ s)
  have hOo : IsOpen O := isOpen_iUnion (fun _ => isOpen_ball)
  have hOzero (t : ℝ) (ht : t ∈ J) (hz : W (0, t) = 0) : t ∈ O := by
    exact mem_iUnion.mpr ⟨(⟨t, ht, hz⟩ : Z), mem_ball_self (hδ _)⟩
  obtain ⟨κ, hκ, hκε, hlocal⟩ :=
    exists_pos_radius_zero_mem_open_of_isCompact hε hWc hJ hOo hOzero
  obtain ⟨σ, hσ, hσrad⟩ := Order.exists_pos_forall_le_of_finite _ hrad
  let ρ := min κ σ
  have hρ : 0 < ρ := lt_min hκ hσ
  have hρrad (s : Z) : ρ ≤ rad s := (min_le_right _ _).trans (hσrad s)
  have hsub (s : Z) : Ico (0 : ℝ) ρ ⊆ Ico 0 (rad s) :=
    fun r hr => ⟨hr.1, hr.2.trans_le (hρrad s)⟩
  refine ⟨ρ, hρ, (min_le_left _ _).trans hκε, Γ, ?_, ?_⟩
  · intro s
    refine ⟨hΓzero s, (hΓd s).mono
      (Ioo_subset_Ioo (neg_le_neg (hρrad s)) (hρrad s)), hΓderiv s, ?_⟩
    intro r hr
    exact ⟨θ s r, hΓeq s r (hsub s hr), (hroot s r (hsub s hr)).2⟩
  · intro r hr t ht hz
    have htO := hlocal r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩ t ht hz
    obtain ⟨s, hs⟩ := mem_iUnion.mp htO
    have hangle : |t - (s : ℝ)| < δ s := by
      simpa only [Metric.mem_ball, Real.dist_eq] using hs
    have heq := (huniq s r (hsub s hr) t hangle).mp hz
    refine ⟨s, ?_⟩
    rw [hΓeq s r (hsub s hr), ← heq]

theorem exists_finite_nodal_arcs_of_analytic_inverse_gauge
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {a : ℂ} (ha : a ∈ Ω)
    {v : ℂ → ℝ} (hv : ContDiffOn ℝ 1 v Ω)
    {P : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    (hP : ContinuousOn P Ω) (hunit : IsUnit (P a))
    (hF : AnalyticAt ℂ (fun z => Ring.inverse (P z) (planarGradientSection v z)) a)
    (hgerm : ¬ ∀ᶠ z in 𝓝 a, v z = 0)
    (hvalue : v a = 0) (hgradient : fderiv ℝ v a = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball a ρ ⊆ Ω ∧
      (∀ z ∈ Metric.ball a ρ, z ≠ a → fderiv ℝ v z ≠ 0) ∧
      ∃ S : Set ℝ, S.Finite ∧ ∃ Γ : S → ℝ → ℂ,
        (∀ s, Γ s 0 = a ∧ ContDiffOn ℝ 1 (Γ s) (Ioo (-ρ) ρ) ∧
          HasDerivAt (Γ s) (Complex.exp (((s : ℝ) : ℂ) * Complex.I)) 0 ∧
          Set.InjOn (Γ s) (Ico 0 ρ) ∧
          ∀ r ∈ Ico 0 ρ, ‖Γ s r - a‖ = r ∧ v (Γ s r) = 0) ∧
        ∀ z ∈ Metric.ball a ρ,
          v z = 0 ↔ z = a ∨ ∃ s : S, ∃ r ∈ Ioo 0 ρ, z = Γ s r := by
  classical
  obtain ⟨U, hUo, haU, hUΩ, k, _, hk, b, hb, hbne, hgradfactor⟩ :=
    exists_planar_gradient_factor_of_analytic_inverse_gauge
      hΩ ha hP hunit hF hgerm hvalue hgradient
  have hbAt : ContinuousAt b a := (hb a haU).continuousAt (hUo.mem_nhds haU)
  have hVnhds : U ∩ {z | b z ≠ 0} ∈ 𝓝 a :=
    inter_mem (hUo.mem_nhds haU) (hbAt.eventually_ne hbne)
  obtain ⟨V, hVU, hVo, haV⟩ := _root_.mem_nhds_iff.mp hVnhds
  have hVU' : V ⊆ U := fun z hz => (hVU hz).1
  have hVΩ : V ⊆ Ω := hVU'.trans hUΩ
  obtain ⟨ε, hε, hεV, W, A, R, hWc, hWd, hpolar, hWzero, hAc, hangular,
    _, _, hRc, hRzero, hReq, _⟩ :=
    exists_polar_data_of_complex_gradient_factor hVo haV (hv.mono hVΩ)
      hvalue k (hb.mono hVU') (fun z hz => hgradfactor z (hVU' hz))
  let φ : ℝ → ℝ := fun t => (2 / ((k + 1 : ℕ) : ℝ)) *
    (b a * Complex.exp ((t : ℂ) * Complex.I) ^ (k + 1)).re
  have hφ : Set.Finite {t : ℝ | t ∈ Icc 0 (2 * Real.pi) ∧ φ t = 0} ∧
      ∀ t : ℝ, φ t = 0 → deriv φ t ≠ 0 := by
    let c : ℂ := ((2 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * b a
    have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (div_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)))) hbne
    have hh := finite_simple_zeros_real_monomial_on_circle hc (Nat.succ_le_succ hk)
    simpa only [c, φ, mul_assoc, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using hh
  have hfinite : Set.Finite {t : ℝ | t ∈ Icc 0 (2 * Real.pi) ∧ W (0, t) = 0} := by
    simpa only [hWzero, φ] using hφ.1
  have hsimple (t : ℝ) (_ht : t ∈ Icc 0 (2 * Real.pi))
      (hz : W (0, t) = 0) : A (0, t) ≠ 0 := by
    have hd0 := (hangular 0 ⟨le_rfl, hε⟩ t).deriv
    have hfun : (fun s => W (0, s)) = φ := funext hWzero
    rw [hfun] at hd0
    rw [← hd0]
    exact hφ.2 t (by simpa only [hWzero, φ] using hz)
  obtain ⟨ρ, hρ, hρε, γ, hγ, hcover⟩ :=
    exists_finite_polar_arcs hε hWc hAc hRc hWd hangular hRzero hReq
      isCompact_Icc hfinite hsimple
  let S : Set ℝ := {t | t ∈ Icc 0 (2 * Real.pi) ∧ W (0, t) = 0}
  let Γ : S → ℝ → ℂ := fun s r => a + γ s r
  have hρV : Metric.ball a ρ ⊆ V :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hρε)).trans hεV
  have hrε {r : ℝ} (hr : r ∈ Ico 0 ρ) : r ∈ Ico 0 ε :=
    ⟨hr.1, hr.2.trans_le hρε⟩
  have hbranch (s : S) (r : ℝ) (hr : r ∈ Ico 0 ρ) :
      ‖Γ s r - a‖ = r ∧ v (Γ s r) = 0 := by
    obtain ⟨t, hγeq, hWt⟩ := (hγ s).2.2.2 r hr
    have hf := hpolar r (hrε hr) t
    rw [hWt, mul_zero] at hf
    constructor
    · simp only [Γ, add_sub_cancel_left, hγeq, norm_mul, Complex.norm_exp,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero,
        Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr.1]
    · simpa only [Γ, hγeq, Complex.real_smul] using hf
  refine ⟨ρ, hρ, hρV.trans hVΩ, ?_, S, hfinite, Γ, ?_, ?_⟩
  · intro z hz hza hDz
    have hbz : b z ≠ 0 := (hVU (hρV hz)).2
    have hgn : planarComplexGradient v z ≠ 0 := by
      rw [hgradfactor z (hVU' (hρV hz))]
      exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hza)) hbz
    apply hgn
    apply Complex.ext <;> simp [planarComplexGradient, hDz]
  · intro s
    refine ⟨?_, contDiffOn_const.add (hγ s).2.1, ?_, ?_, hbranch s⟩
    · simp only [Γ, (hγ s).1, add_zero]
    · convert (hasDerivAt_const (0 : ℝ) a).add (hγ s).2.2.1 using 1
      simp only [zero_add]
    · intro r hr t ht heq
      have hn := congrArg (fun z : ℂ => ‖z - a‖) heq
      simpa only [(hbranch s r hr).1, (hbranch s t ht).1] using hn
  · intro z hz
    constructor
    · intro hvz
      by_cases hza : z = a
      · exact Or.inl hza
      · have hr : ‖z - a‖ ∈ Ioo (0 : ℝ) ρ :=
          ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hza), by
            simpa only [Metric.mem_ball, dist_eq_norm] using hz⟩
        obtain ⟨t, ht, htpolar⟩ := exists_polar_angle_in_Icc (z - a)
        have hzt : a + ‖z - a‖ • Complex.exp ((t : ℂ) * Complex.I) = z := by
          rw [Complex.real_smul, htpolar, add_comm a, sub_add_cancel]
        have hf := hpolar ‖z - a‖ (hrε (Ioo_subset_Ico_self hr)) t
        rw [hzt, hvz] at hf
        have hWt : W (‖z - a‖, t) = 0 :=
          (mul_eq_zero.mp hf.symm).resolve_left (pow_ne_zero _ (ne_of_gt hr.1))
        obtain ⟨s, hs⟩ := hcover ‖z - a‖ (Ioo_subset_Ico_self hr) t ht hWt
        refine Or.inr ⟨s, ‖z - a‖, hr, ?_⟩
        change z = a + γ s ‖z - a‖
        rw [hs]
        simpa only [Complex.real_smul] using hzt.symm
    · rintro (rfl | ⟨s, r, hr, rfl⟩)
      · exact hvalue
      · exact (hbranch s r (Ioo_subset_Ico_self hr)).2

theorem exists_finite_nodal_arcs_of_complex_gradient_factor
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {a : ℂ} (ha : a ∈ Ω)
    {v : ℂ → ℝ} (hv : ContDiffOn ℝ 1 v Ω) (hvalue : v a = 0)
    (k : ℕ) (hk : 1 ≤ k) {b : ℂ → ℂ} (hb : ContinuousOn b Ω)
    (hbne : b a ≠ 0)
    (hgradfactor : ∀ z ∈ Ω, planarComplexGradient v z = (z - a) ^ k * b z) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball a ρ ⊆ Ω ∧
      (∀ z ∈ Metric.ball a ρ, z ≠ a → fderiv ℝ v z ≠ 0) ∧
      ∃ S : Set ℝ, S.Finite ∧ ∃ Γ : S → ℝ → ℂ,
        (∀ s, Γ s 0 = a ∧ ContDiffOn ℝ 1 (Γ s) (Ioo (-ρ) ρ) ∧
          HasDerivAt (Γ s) (Complex.exp (((s : ℝ) : ℂ) * Complex.I)) 0 ∧
          Set.InjOn (Γ s) (Ico 0 ρ) ∧
          ∀ r ∈ Ico 0 ρ, ‖Γ s r - a‖ = r ∧ v (Γ s r) = 0) ∧
        ∀ z ∈ Metric.ball a ρ,
          v z = 0 ↔ z = a ∨ ∃ s : S, ∃ r ∈ Ioo 0 ρ, z = Γ s r := by
  classical
  have hbAt : ContinuousAt b a := (hb a ha).continuousAt (hΩ.mem_nhds ha)
  have hVnhds : Ω ∩ {z | b z ≠ 0} ∈ 𝓝 a :=
    inter_mem (hΩ.mem_nhds ha) (hbAt.eventually_ne hbne)
  obtain ⟨V, hVU, hVo, haV⟩ := _root_.mem_nhds_iff.mp hVnhds
  have hVU' : V ⊆ Ω := fun z hz => (hVU hz).1
  have hVΩ : V ⊆ Ω := hVU'
  obtain ⟨ε, hε, hεV, W, A, R, hWc, hWd, hpolar, hWzero, hAc, hangular,
    _, _, hRc, hRzero, hReq, _⟩ :=
    exists_polar_data_of_complex_gradient_factor hVo haV (hv.mono hVΩ)
      hvalue k (hb.mono hVU') (fun z hz => hgradfactor z (hVU' hz))
  let φ : ℝ → ℝ := fun t => (2 / ((k + 1 : ℕ) : ℝ)) *
    (b a * Complex.exp ((t : ℂ) * Complex.I) ^ (k + 1)).re
  have hφ : Set.Finite {t : ℝ | t ∈ Icc 0 (2 * Real.pi) ∧ φ t = 0} ∧
      ∀ t : ℝ, φ t = 0 → deriv φ t ≠ 0 := by
    let c : ℂ := ((2 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) * b a
    have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (div_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)))) hbne
    have hh := finite_simple_zeros_real_monomial_on_circle hc (Nat.succ_le_succ hk)
    simpa only [c, φ, mul_assoc, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using hh
  have hfinite : Set.Finite {t : ℝ | t ∈ Icc 0 (2 * Real.pi) ∧ W (0, t) = 0} := by
    simpa only [hWzero, φ] using hφ.1
  have hsimple (t : ℝ) (_ht : t ∈ Icc 0 (2 * Real.pi))
      (hz : W (0, t) = 0) : A (0, t) ≠ 0 := by
    have hd0 := (hangular 0 ⟨le_rfl, hε⟩ t).deriv
    have hfun : (fun s => W (0, s)) = φ := funext hWzero
    rw [hfun] at hd0
    rw [← hd0]
    exact hφ.2 t (by simpa only [hWzero, φ] using hz)
  obtain ⟨ρ, hρ, hρε, γ, hγ, hcover⟩ :=
    exists_finite_polar_arcs hε hWc hAc hRc hWd hangular hRzero hReq
      isCompact_Icc hfinite hsimple
  let S : Set ℝ := {t | t ∈ Icc 0 (2 * Real.pi) ∧ W (0, t) = 0}
  let Γ : S → ℝ → ℂ := fun s r => a + γ s r
  have hρV : Metric.ball a ρ ⊆ V :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hρε)).trans hεV
  have hrε {r : ℝ} (hr : r ∈ Ico 0 ρ) : r ∈ Ico 0 ε :=
    ⟨hr.1, hr.2.trans_le hρε⟩
  have hbranch (s : S) (r : ℝ) (hr : r ∈ Ico 0 ρ) :
      ‖Γ s r - a‖ = r ∧ v (Γ s r) = 0 := by
    obtain ⟨t, hγeq, hWt⟩ := (hγ s).2.2.2 r hr
    have hf := hpolar r (hrε hr) t
    rw [hWt, mul_zero] at hf
    constructor
    · simp only [Γ, add_sub_cancel_left, hγeq, norm_mul, Complex.norm_exp,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero,
        Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr.1]
    · simpa only [Γ, hγeq, Complex.real_smul] using hf
  refine ⟨ρ, hρ, hρV.trans hVΩ, ?_, S, hfinite, Γ, ?_, ?_⟩
  · intro z hz hza hDz
    have hbz : b z ≠ 0 := (hVU (hρV hz)).2
    have hgn : planarComplexGradient v z ≠ 0 := by
      rw [hgradfactor z (hVU' (hρV hz))]
      exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hza)) hbz
    apply hgn
    apply Complex.ext <;> simp [planarComplexGradient, hDz]
  · intro s
    refine ⟨?_, contDiffOn_const.add (hγ s).2.1, ?_, ?_, hbranch s⟩
    · simp only [Γ, (hγ s).1, add_zero]
    · convert (hasDerivAt_const (0 : ℝ) a).add (hγ s).2.2.1 using 1
      simp only [zero_add]
    · intro r hr t ht heq
      have hn := congrArg (fun z : ℂ => ‖z - a‖) heq
      simpa only [(hbranch s r hr).1, (hbranch s t ht).1] using hn
  · intro z hz
    constructor
    · intro hvz
      by_cases hza : z = a
      · exact Or.inl hza
      · have hr : ‖z - a‖ ∈ Ioo (0 : ℝ) ρ :=
          ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hza), by
            simpa only [Metric.mem_ball, dist_eq_norm] using hz⟩
        obtain ⟨t, ht, htpolar⟩ := exists_polar_angle_in_Icc (z - a)
        have hzt : a + ‖z - a‖ • Complex.exp ((t : ℂ) * Complex.I) = z := by
          rw [Complex.real_smul, htpolar, add_comm a, sub_add_cancel]
        have hf := hpolar ‖z - a‖ (hrε (Ioo_subset_Ico_self hr)) t
        rw [hzt, hvz] at hf
        have hWt : W (‖z - a‖, t) = 0 :=
          (mul_eq_zero.mp hf.symm).resolve_left (pow_ne_zero _ (ne_of_gt hr.1))
        obtain ⟨s, hs⟩ := hcover ‖z - a‖ (Ioo_subset_Ico_self hr) t ht hWt
        refine Or.inr ⟨s, ‖z - a‖, hr, ?_⟩
        change z = a + γ s ‖z - a‖
        rw [hs]
        simpa only [Complex.real_smul] using hzt.symm
    · rintro (rfl | ⟨s, r, hr, rfl⟩)
      · exact hvalue
      · exact (hbranch s r (Ioo_subset_Ico_self hr)).2

end DifferentialGeometry.Analysis
