module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import DifferentialGeometry.Analysis.Analytic.CompactlySupportedLaplaceTransform

@[expose] public section

section
set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Analytic

section Kernel

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def gaussConst : ℝ := (∫ v : E, Real.exp (-‖v‖ ^ 2))⁻¹

theorem integrable_exp_neg_sq_norm : Integrable (fun v : E => Real.exp (-‖v‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := 1)
    (by simp) 0 0).norm
  refine h.congr (Eventually.of_forall fun v => ?_)
  have hre : ((‖v‖ : ℂ) ^ 2).re = ‖v‖ ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  simp [Complex.norm_exp, hre]

theorem integral_exp_neg_sq_norm_pos : 0 < ∫ v : E, Real.exp (-‖v‖ ^ 2) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (b := 1) one_pos
  simp only [neg_mul, one_mul, div_one] at h
  rw [h]
  exact Real.rpow_pos_of_pos Real.pi_pos _

theorem gaussConst_pos : 0 < gaussConst E :=
  inv_pos.2 (integral_exp_neg_sq_norm_pos E)

variable {E}

def gaussProfile (w : E) : ℝ := gaussConst E * Real.exp (-‖w‖ ^ 2)

theorem gaussProfile_nonneg (w : E) : 0 ≤ gaussProfile w :=
  mul_nonneg (gaussConst_pos E).le (Real.exp_pos _).le

theorem continuous_gaussProfile : Continuous (gaussProfile (E := E)) := by
  unfold gaussProfile
  fun_prop

theorem integrable_gaussProfile : Integrable (gaussProfile (E := E)) :=
  (integrable_exp_neg_sq_norm E).const_mul _

theorem integral_gaussProfile : ∫ w : E, gaussProfile w = 1 := by
  unfold gaussProfile gaussConst
  rw [integral_const_mul, inv_mul_cancel₀ (integral_exp_neg_sq_norm_pos E).ne']

end Kernel

section Mollifier

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def gaussMollify (δ : ℝ) (f : E → F) (x : E) : F :=
  ∫ w, gaussProfile w • f (x - δ • w)

theorem gaussMollify_eq_integral_kernel {δ : ℝ} (hδ : δ ≠ 0) (f : E → F) (x : E) :
    gaussMollify δ f x =
      |(δ ^ Module.finrank ℝ E)⁻¹| • ∫ y, gaussProfile (δ⁻¹ • (x - y)) • f y := by
  unfold gaussMollify
  set H : E → F := fun v => gaussProfile (δ⁻¹ • v) • f (x - v) with hH
  have h1 : (fun w : E => gaussProfile w • f (x - δ • w)) = fun w => H (δ • w) := by
    funext w
    simp only [hH, inv_smul_smul₀ hδ]
  rw [h1, Measure.integral_comp_smul volume H δ]
  congr 1
  rw [← integral_sub_left_eq_self H volume x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [hH]

end Mollifier

section Factor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exp_neg_mul_sq_norm_sub (s : ℝ) (x y : E) :
    Real.exp (-s * ‖x - y‖ ^ 2) =
      Real.exp (-s * ‖x‖ ^ 2) * Real.exp (⟪(2 * s) • x, y⟫) * Real.exp (-s * ‖y‖ ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add, norm_sub_sq_real, real_inner_smul_left]
  congr 1
  ring

end Factor

section Analytic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem analyticOnNhd_gaussMollify {δ : ℝ} (hδ : δ ≠ 0) {f : E → F} (hf : Continuous f)
    (hc : HasCompactSupport f) : AnalyticOnNhd ℝ (gaussMollify δ f) univ := by
  set s : ℝ := (δ⁻¹) ^ 2 with hs
  set c : ℝ := gaussConst E with hcdef
  set g : E → F := fun y => Real.exp (-s * ‖y‖ ^ 2) • f y with hg
  have hgc : Continuous g := by
    refine Continuous.smul ?_ hf
    fun_prop
  have hgs : HasCompactSupport g := hc.smul_left
  have hL := analyticOnNhd_integral_exp_inner_smul (volume : Measure E) hgc hgs
  have hkey : ∀ x, gaussMollify δ f x =
      (|(δ ^ Module.finrank ℝ E)⁻¹| * (c * Real.exp (-s * ‖x‖ ^ 2))) •
        ∫ y, Real.exp (⟪(2 * s) • x, y⟫) • g y := by
    intro x
    have hpt : ∀ y : E, gaussProfile (δ⁻¹ • (x - y)) • f y =
        (c * Real.exp (-s * ‖x‖ ^ 2)) • (Real.exp (⟪(2 * s) • x, y⟫) • g y) := by
      intro y
      have hn : ‖δ⁻¹ • (x - y)‖ ^ 2 = s * ‖x - y‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have e1 : gaussProfile (δ⁻¹ • (x - y)) =
          c * (Real.exp (-s * ‖x‖ ^ 2) * Real.exp (⟪(2 * s) • x, y⟫) *
            Real.exp (-s * ‖y‖ ^ 2)) := by
        rw [← exp_neg_mul_sq_norm_sub, gaussProfile, hn, neg_mul]
      rw [e1, hg]
      simp only [smul_smul]
      congr 1
      ring
    rw [gaussMollify_eq_integral_kernel hδ f x]
    simp_rw [hpt]
    rw [integral_smul, smul_smul]
  have hfun : gaussMollify δ f = fun x =>
      (|(δ ^ Module.finrank ℝ E)⁻¹| * (c * Real.exp (-s * ‖x‖ ^ 2))) •
        ∫ y, Real.exp (⟪(2 * s) • x, y⟫) • g y := funext hkey
  rw [hfun]
  intro x _
  have hA : AnalyticAt ℝ (fun x : E => |(δ ^ Module.finrank ℝ E)⁻¹| * (c * Real.exp (-s * ‖x‖ ^ 2)))
      x := by
    refine analyticAt_const.mul (analyticAt_const.mul ?_)
    have hn : AnalyticAt ℝ (fun x : E => ‖x‖ ^ 2) x := by
      have : (fun x : E => ‖x‖ ^ 2) = fun x => ⟪x, x⟫ := by
        funext x
        rw [real_inner_self_eq_norm_sq]
      rw [this]
      exact (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).analyticAt_bilinear (x, x) |>.comp
        (f := fun x : E => (x, x)) (analyticAt_id.prod analyticAt_id)
    exact (analyticAt_const.mul hn).rexp'
  have hB : AnalyticAt ℝ (fun x : E => ∫ y, Real.exp (⟪(2 * s) • x, y⟫) • g y) x :=
    (hL ((2 * s) • x) (mem_univ _)).comp (f := fun x : E => (2 * s) • x)
      (analyticAt_const.smul analyticAt_id)
  exact hA.smul hB

end Analytic

end DifferentialGeometry.Analysis.Analytic
end
end

section
set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.Analytic

section Tail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def gaussTail (ρ : ℝ) : ℝ := ∫ w : E, {w : E | ρ < ‖w‖}.indicator gaussProfile w

theorem gaussTail_eq_integral (ρ : ℝ) :
    (∫ w : E, {w : E | ρ < ‖w‖}.indicator gaussProfile w) = gaussTail (E := E) ρ := rfl

theorem gaussTail_nonneg (ρ : ℝ) : 0 ≤ gaussTail (E := E) ρ :=
  integral_nonneg fun w => Set.indicator_nonneg (fun w _ => gaussProfile_nonneg w) w

theorem tendsto_gaussTail : Tendsto (gaussTail (E := E)) atTop (𝓝 0) := by
  have hmeas : ∀ ρ : ℝ, MeasurableSet {w : E | ρ < ‖w‖} := fun ρ =>
    measurableSet_lt measurable_const measurable_norm
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
    (F := fun (ρ : ℝ) (w : E) => {w : E | ρ < ‖w‖}.indicator gaussProfile w)
    (f := fun _ => (0 : ℝ)) gaussProfile
    (Eventually.of_forall fun ρ =>
      (continuous_gaussProfile.aestronglyMeasurable).indicator (hmeas ρ))
    (Eventually.of_forall fun ρ => Eventually.of_forall fun w => by
      refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [Real.norm_of_nonneg (gaussProfile_nonneg w)])
    integrable_gaussProfile
    (Eventually.of_forall fun w => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ‖w‖] with ρ hρ
      exact (Set.indicator_of_notMem (by simpa using hρ) _).symm)
  have h0 : (∫ w : E, (0 : ℝ)) = 0 := by simp
  rw [h0] at h
  exact h

end Tail

end DifferentialGeometry.Analysis.Analytic
end
end

section
set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis.Analytic

section Approx

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [CompleteSpace G] in
theorem integrable_gaussProfile_smul {k : E → G} (hk : Continuous k) {C : ℝ}
    (hC : ∀ w, ‖k w‖ ≤ C) : Integrable (fun w => gaussProfile w • k w) :=
  integrable_gaussProfile.smul_bdd C hk.aestronglyMeasurable (Eventually.of_forall hC)

theorem tendstoUniformly_gaussMollify {h : E → G} (hc : Continuous h)
    (hs : HasCompactSupport h) :
    TendstoUniformly (fun δ : ℝ => gaussMollify δ h) h (𝓝[>] (0 : ℝ)) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hunif := hs.uniformContinuous_of_continuous hc
  obtain ⟨ρ, hρpos, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ gaussTail (E := E) ρ < ε / (4 * (B + 1)) := by
    have h1 : ∀ᶠ ρ : ℝ in atTop, gaussTail (E := E) ρ < ε / (4 * (B + 1)) :=
      (tendsto_gaussTail (E := E)).eventually (gt_mem_nhds (by positivity))
    exact ((eventually_gt_atTop (0 : ℝ)).and h1).exists
  obtain ⟨η, hη, hηh⟩ := Metric.uniformContinuous_iff.1 hunif (ε / 4) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < η / ρ by positivity)] with δ hδ x
  have hδ0 : 0 < δ := hδ.1
  have hδρ : δ * ρ < η := by
    have := hδ.2
    rwa [lt_div_iff₀ hρpos] at this
  have hshift : Continuous fun w : E => h (x - δ • w) :=
    hc.comp (continuous_const.sub (continuous_const.smul continuous_id))
  have hint1 : Integrable (fun w : E => gaussProfile w • h (x - δ • w)) :=
    integrable_gaussProfile_smul hshift fun w => hB _
  have hint2 : Integrable (fun w : E => gaussProfile w • h x) :=
    integrable_gaussProfile.smul_const _
  have h2 : ∫ w : E, gaussProfile w • h x = h x := by
    rw [integral_smul_const, integral_gaussProfile, one_smul]
  have hdiff : gaussMollify δ h x - h x =
      ∫ w : E, gaussProfile w • (h (x - δ • w) - h x) := by
    simp_rw [smul_sub]
    rw [integral_sub hint1 hint2, h2]
    rfl
  set b : E → ℝ := fun w => gaussProfile w * (ε / 4) +
    2 * B * {w : E | ρ < ‖w‖}.indicator gaussProfile w with hb
  have hind : Integrable ({w : E | ρ < ‖w‖}.indicator gaussProfile) :=
    integrable_gaussProfile.indicator (measurableSet_lt measurable_const measurable_norm)
  have hbint : Integrable b :=
    (integrable_gaussProfile.mul_const _).add (hind.const_mul _)
  have hbval : ∫ w, b w = ε / 4 + 2 * B * gaussTail (E := E) ρ := by
    rw [hb, integral_add (integrable_gaussProfile.mul_const _) (hind.const_mul _),
      integral_mul_const, integral_gaussProfile, integral_const_mul]
    rw [one_mul]
    rfl
  have hle : ∀ w : E, ‖gaussProfile w • (h (x - δ • w) - h x)‖ ≤ b w := by
    intro w
    rw [norm_smul, Real.norm_of_nonneg (gaussProfile_nonneg w)]
    have hφ := gaussProfile_nonneg (E := E) w
    by_cases hw : ρ < ‖w‖
    · rw [hb]
      simp only [Set.indicator_of_mem (show w ∈ {w : E | ρ < ‖w‖} from hw)]
      have : ‖h (x - δ • w) - h x‖ ≤ 2 * B := by
        calc ‖h (x - δ • w) - h x‖ ≤ ‖h (x - δ • w)‖ + ‖h x‖ := norm_sub_le _ _
          _ ≤ 2 * B := by linarith [hB (x - δ • w), hB x]
      nlinarith [mul_le_mul_of_nonneg_left this hφ]
    · rw [hb]
      simp only [Set.indicator_of_notMem (show w ∉ {w : E | ρ < ‖w‖} from hw)]
      have hwρ : ‖w‖ ≤ ρ := not_lt.1 hw
      have hd : dist (x - δ • w) x < η := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hδ0.le]
        calc δ * ‖w‖ ≤ δ * ρ := mul_le_mul_of_nonneg_left hwρ hδ0.le
          _ < η := hδρ
      have := hηh hd
      rw [dist_eq_norm] at this
      nlinarith [mul_le_mul_of_nonneg_left this.le hφ]
  have hbound : ‖gaussMollify δ h x - h x‖ ≤ ε / 4 + 2 * B * gaussTail (E := E) ρ := by
    rw [hdiff, ← hbval]
    exact norm_integral_le_of_norm_le hbint (Eventually.of_forall hle)
  have htail : 2 * B * gaussTail (E := E) ρ < ε / 2 := by
    have h4 : 0 < 4 * (B + 1) := by positivity
    have : gaussTail (E := E) ρ * (4 * (B + 1)) < ε := by
      rwa [lt_div_iff₀ h4] at hρ
    nlinarith [gaussTail_nonneg (E := E) ρ]
  rw [dist_comm, dist_eq_norm]
  linarith

end Approx

section Derivative

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [CompleteSpace G] in
theorem hasFDerivAt_gaussMollify (δ : ℝ) {h : E → G} (hd : ContDiff ℝ 1 h)
    (hs : HasCompactSupport h) (x : E) :
    HasFDerivAt (gaussMollify δ h) (gaussMollify δ (fun y => fderiv ℝ h y) x) x := by
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hd.continuous
  have hcd : Continuous (fun y => fderiv ℝ h y) := hd.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (hs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous hcd
  have hshift : ∀ z : E, Continuous fun w : E => h (z - δ • w) := fun z =>
    hd.continuous.comp (continuous_const.sub (continuous_const.smul continuous_id))
  have hshift' : ∀ z : E, Continuous fun w : E => fderiv ℝ h (z - δ • w) := fun z =>
    hcd.comp (continuous_const.sub (continuous_const.smul continuous_id))
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (𝕜 := ℝ)
    (F := fun z w => gaussProfile w • h (z - δ • w))
    (F' := fun z w => gaussProfile w • fderiv ℝ h (z - δ • w)) (x₀ := x) (s := univ)
    (bound := fun w => gaussProfile w * C) Filter.univ_mem
    (Eventually.of_forall fun z =>
      (continuous_gaussProfile.smul (hshift z)).aestronglyMeasurable)
    (integrable_gaussProfile_smul (hshift x) fun w => hB _)
    ((continuous_gaussProfile.smul (hshift' x)).aestronglyMeasurable)
    (Eventually.of_forall fun w z _ => by
      rw [norm_smul, Real.norm_of_nonneg (gaussProfile_nonneg w)]
      exact mul_le_mul_of_nonneg_left (hC _) (gaussProfile_nonneg w))
    (integrable_gaussProfile.mul_const C)
    (Eventually.of_forall fun w z _ => by
      have h1 : HasFDerivAt (fun z : E => z - δ • w) (ContinuousLinearMap.id ℝ E) z :=
        (hasFDerivAt_id z).sub_const _
      have h2 : HasFDerivAt h (fderiv ℝ h (z - δ • w)) (z - δ • w) :=
        (hd.differentiable one_ne_zero (z - δ • w)).hasFDerivAt
      have h3 := h2.comp z h1
      rw [ContinuousLinearMap.comp_id] at h3
      exact h3.const_smul (gaussProfile w))
  exact hmain

end Derivative

section Iterated

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem gaussMollify_comp_linearIsometryEquiv {G G' : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup G'] [NormedSpace ℝ G']
    [CompleteSpace G'] (e : G ≃ₗᵢ[ℝ] G') (δ : ℝ)
    (f : E → G) (x : E) :
    gaussMollify δ (fun y => e (f y)) x = e (gaussMollify δ f x) := by
  unfold gaussMollify
  have h := e.toLinearIsometry.integral_comp_comm (μ := volume)
    (fun w : E => gaussProfile w • f (x - δ • w))
  simp only [LinearIsometryEquiv.coe_toLinearIsometry] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp [map_smul]

theorem iteratedFDeriv_gaussMollify (δ : ℝ) {f : E → F} (hd : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (k : ℕ) :
    iteratedFDeriv ℝ k (gaussMollify δ f) = gaussMollify δ (iteratedFDeriv ℝ k f) := by
  induction k with
  | zero =>
    funext x
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp]
    exact (gaussMollify_comp_linearIsometryEquiv
      (continuousMultilinearCurryFin0 ℝ E F).symm δ f x).symm
  | succ k ih =>
    funext x
    have hk1 : ContDiff ℝ 1 (iteratedFDeriv ℝ k f) :=
      hd.iteratedFDeriv_right (m := 1) (i := k) (by exact_mod_cast le_top)
    have hks : HasCompactSupport (iteratedFDeriv ℝ k f) := hs.iteratedFDeriv k
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    rw [ih, (hasFDerivAt_gaussMollify δ hk1 hks x).fderiv]
    exact (gaussMollify_comp_linearIsometryEquiv
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F).symm δ
      (fun y => fderiv ℝ (iteratedFDeriv ℝ k f) y) x).symm

theorem tendstoUniformly_iteratedFDeriv_gaussMollify {f : E → F} (hd : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (k : ℕ) :
    TendstoUniformly (fun δ : ℝ => iteratedFDeriv ℝ k (gaussMollify δ f))
      (iteratedFDeriv ℝ k f) (𝓝[>] (0 : ℝ)) := by
  have h := tendstoUniformly_gaussMollify
    (hd.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)) (hs.iteratedFDeriv k)
  have e : (fun δ : ℝ => iteratedFDeriv ℝ k (gaussMollify δ f)) =
      fun δ => gaussMollify δ (iteratedFDeriv ℝ k f) :=
    funext fun δ => iteratedFDeriv_gaussMollify δ hd hs k
  rw [e]
  exact h

theorem tendstoUniformly_iteratedFDeriv_gaussMollify_seq {f : E → F} (hd : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (k : ℕ) :
    TendstoUniformly (fun n : ℕ => iteratedFDeriv ℝ k (gaussMollify (1 / ((n : ℝ) + 1)) f))
      (iteratedFDeriv ℝ k f) atTop := by
  have hδ : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => Set.mem_Ioi.2 (by positivity)⟩
  have h := tendstoUniformly_iteratedFDeriv_gaussMollify hd hs k
  rw [Metric.tendstoUniformly_iff] at h ⊢
  exact fun ε hε => hδ.eventually (h ε hε)

end Iterated

end DifferentialGeometry.Analysis.Analytic
end
end

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis.Analytic

section Cutoff

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_smooth_cutoff_extension {U : Set E} (hU : IsOpen U) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U) {g : E → F} (hg : ContDiffOn ℝ ∞ g U) :
    ∃ (f : E → F) (χ : E → ℝ), ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∃ W : Set E, IsOpen W ∧ K ⊆ W ∧ ∀ x ∈ W, f x = g x) ∧ (∀ x, x ∉ U → f x = 0) ∧
      ∀ x, f x = χ x • g x := by
  obtain ⟨V, hVo, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨W, hWo, hKW, hWV, -⟩ := exists_open_between_and_isCompact_closure hK hVo hKV
  obtain ⟨χ, hχ, -, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hVo
    isClosed_closure hWV
  have htsupp : tsupport χ = closure V := by
    rw [tsupport, hχs]
  have hχc : HasCompactSupport χ := by
    unfold HasCompactSupport
    rw [htsupp]
    exact hVc
  have hχU : tsupport χ ⊆ U := htsupp ▸ hVU
  refine ⟨fun z => χ z • g z, χ, ?_, hχc.smul_right, ⟨W, hWo, hKW, fun x hx => ?_⟩,
    fun x hx => ?_, fun x => rfl⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact hχ.contDiffAt.smul (hg.contDiffAt (hU.mem_nhds hz))
    · have h0 : χ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hz (hχU h)
      refine contDiffAt_const (c := (0 : F)).congr_of_eventuallyEq ?_
      filter_upwards [h0] with w hw
      simp only [hw, Pi.zero_apply, zero_smul]
  · have : χ x = 1 := (hχ1 x).1 (subset_closure hx)
    simp [this]
  · have : χ x = 0 := by
      by_contra hne
      exact hx (hVU (subset_closure (hχs ▸ hne)))
    simp [this]

end Cutoff

section Main

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem tendstoUniformly_gaussMollify_seq {h : E → F} (hc : Continuous h)
    (hs : HasCompactSupport h) :
    TendstoUniformly (fun n : ℕ => gaussMollify (1 / ((n : ℝ) + 1)) h) h atTop := by
  have hδ : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => Set.mem_Ioi.2 (by positivity)⟩
  have h := tendstoUniformly_gaussMollify hc hs
  rw [Metric.tendstoUniformly_iff] at h ⊢
  exact fun ε hε => hδ.eventually (h ε hε)

theorem functional_gaussMollify (δ : ℝ) {f : E → F} (hf : Continuous f)
    (hs : HasCompactSupport f) (L : F →L[ℝ] ℝ) (hL : ∀ y, L (f y) = 0) (x : E) :
    L (gaussMollify δ f x) = 0 := by
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuous hf
  have hint : Integrable (fun w : E => gaussProfile w • f (x - δ • w)) :=
    integrable_gaussProfile_smul
      (hf.comp (continuous_const.sub (continuous_const.smul continuous_id))) fun w => hB _
  unfold gaussMollify
  rw [← L.integral_comp_comm hint]
  simp [hL]

theorem exists_analytic_approx_on_compact {U : Set E} (hU : IsOpen U) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U) {g : E → F} (hg : ContDiffOn ℝ ∞ g U) :
    ∃ gn : ℕ → E → F, (∀ n, AnalyticOnNhd ℝ (gn n) univ) ∧
      TendstoUniformlyOn gn g atTop K ∧
      (∀ k : ℕ, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ k (gn n))
        (iteratedFDeriv ℝ k g) atTop K) ∧
      ∀ L : F →L[ℝ] ℝ, (∀ x ∈ U, L (g x) = 0) → ∀ n x, L (gn n x) = 0 := by
  obtain ⟨f, χ, hfd, hfs, ⟨W, hWo, hKW, hfW⟩, hf0, hfχ⟩ :=
    exists_smooth_cutoff_extension hU hK hKU hg
  have hfc : Continuous f := hfd.continuous
  refine ⟨fun n => gaussMollify (1 / ((n : ℝ) + 1)) f, fun n => ?_, ?_, fun k => ?_,
    fun L hL n x => ?_⟩
  · exact analyticOnNhd_gaussMollify (by positivity) hfc hfs
  · refine ((tendstoUniformly_gaussMollify_seq hfc hfs).tendstoUniformlyOn
      (s := K)).congr_right fun x hx => (hfW x (hKW hx))
  · have h0 := (tendstoUniformly_iteratedFDeriv_gaussMollify_seq hfd hfs k).tendstoUniformlyOn
      (s := K)
    refine h0.congr_right fun x hx => ?_
    have hev : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_of_mem (hWo.mem_nhds (hKW hx)) hfW
    exact ((hev.iteratedFDeriv ℝ k).self_of_nhds)
  · refine functional_gaussMollify _ hfc hfs L (fun y => ?_) x
    by_cases hy : y ∈ U
    · rw [hfχ y, map_smul, hL y hy, smul_zero]
    · rw [hf0 y hy, map_zero]

theorem exists_analytic_approx_eps {U : Set E} (hU : IsOpen U) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U) {g : E → F} (hg : ContDiffOn ℝ ∞ g U) (ε : ℝ)
    (hε : 0 < ε) (k : ℕ) :
    ∃ g' : E → F, AnalyticOnNhd ℝ g' univ ∧
      ∀ j ≤ k, ∀ x ∈ K, ‖iteratedFDeriv ℝ j g' x - iteratedFDeriv ℝ j g x‖ < ε := by
  obtain ⟨gn, hga, -, hgk, -⟩ := exists_analytic_approx_on_compact hU hK hKU hg
  have h : ∀ j ∈ Finset.range (k + 1), ∀ᶠ n in atTop, ∀ x ∈ K,
      dist (iteratedFDeriv ℝ j g x) (iteratedFDeriv ℝ j (gn n) x) < ε :=
    fun j _ => (Metric.tendstoUniformlyOn_iff.1 (hgk j)) ε hε
  obtain ⟨n, hn⟩ := ((Filter.eventually_all_finset _).2 h).exists
  refine ⟨gn n, hga n, fun j hj x hx => ?_⟩
  have := hn j (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) x hx
  rwa [dist_comm, dist_eq_norm] at this

theorem exists_analytic_approx_of_contDiff {K : Set E} (hK : IsCompact K) {g : E → F}
    (hg : ContDiff ℝ ∞ g) :
    ∃ gn : ℕ → E → F, (∀ n, AnalyticOnNhd ℝ (gn n) univ) ∧
      TendstoUniformlyOn gn g atTop K ∧
      (∀ k : ℕ, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ k (gn n))
        (iteratedFDeriv ℝ k g) atTop K) ∧
      ∀ L : F →L[ℝ] ℝ, (∀ x, L (g x) = 0) → ∀ n x, L (gn n x) = 0 := by
  obtain ⟨gn, h1, h2, h3, h4⟩ := exists_analytic_approx_on_compact isOpen_univ hK
    (subset_univ K) hg.contDiffOn
  exact ⟨gn, h1, h2, h3, fun L hL => h4 L fun x _ => hL x⟩

end Main

section PosBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_pos_lower_bound {K : Set E} (hK : IsCompact K)
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ContinuousOn g K)
    (hpos : ∀ x ∈ K, ∀ v : E, v ≠ 0 → 0 < g x v v) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v : E, c * ‖v‖ ^ 2 ≤ g x v v := by
  have hS : IsCompact (K ×ˢ Metric.sphere (0 : E) 1) := hK.prod (isCompact_sphere 0 1)
  have hu : ∀ v : E, v ≠ 0 → ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := fun v hv => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  by_cases hne : (K ×ˢ Metric.sphere (0 : E) 1).Nonempty
  · have hcont : ContinuousOn (fun p : E × E => g p.1 p.2 p.2) (K ×ˢ Metric.sphere (0 : E) 1) :=
      ((hg.comp continuousOn_fst Set.mapsTo_fst_prod).clm_apply continuousOn_snd).clm_apply
        continuousOn_snd
    obtain ⟨p₀, hp₀, hmin⟩ := hS.exists_isMinOn hne hcont
    have hp₀n : p₀.2 ≠ 0 := by
      intro h0
      have := hp₀.2
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at this
      exact zero_ne_one this
    refine ⟨g p₀.1 p₀.2 p₀.2, hpos p₀.1 hp₀.1 p₀.2 hp₀n, fun x hx v => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hle : g p₀.1 p₀.2 p₀.2 ≤ g x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) :=
        hmin (show (x, ‖v‖⁻¹ • v) ∈ K ×ˢ Metric.sphere (0 : E) 1 from ⟨hx, hu v hv⟩)
      have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
      have e : g x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = (‖v‖⁻¹) ^ 2 * g x v v := by
        simp [map_smul]
        ring
      rw [e] at hle
      have h2 : g p₀.1 p₀.2 p₀.2 * ‖v‖ ^ 2 ≤ g x v v := by
        have := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖v‖)
        have h3 : ‖v‖ ^ 2 * ((‖v‖⁻¹) ^ 2 * g x v v) = g x v v := by
          field_simp
        rw [h3] at this
        linarith
      linarith
  · refine ⟨1, one_pos, fun x hx v => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · exact absurd ⟨(x, ‖v‖⁻¹ • v), hx, hu v hv⟩ hne

end PosBound

section Bilinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem exists_analytic_approx_bilinear {U : Set E} (hU : IsOpen U) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U) {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hg : ContDiffOn ℝ ∞ g U) :
    ∃ gn : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ, (∀ n, AnalyticOnNhd ℝ (gn n) univ) ∧
      (∀ k : ℕ, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ k (gn n))
        (iteratedFDeriv ℝ k g) atTop K) ∧
      ((∀ x ∈ U, ∀ v w : E, g x v w = g x w v) → ∀ n x (v w : E), gn n x v w = gn n x w v) ∧
      ((∀ x ∈ K, ∀ v : E, v ≠ 0 → 0 < g x v v) →
        ∀ᶠ n in atTop, ∀ x ∈ K, ∀ v : E, v ≠ 0 → 0 < gn n x v v) := by
  obtain ⟨gn, hga, hC0, hCk, hL⟩ := exists_analytic_approx_on_compact hU hK hKU hg
  refine ⟨gn, hga, hCk, fun hsymm n x v w => ?_, fun hpos => ?_⟩
  · let ev : E → E → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ := fun a b =>
      (ContinuousLinearMap.apply ℝ ℝ b).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a)
    have h := hL (ev v w - ev w v) (fun y hy => by
      simp [ev, hsymm y hy v w]) n x
    simpa [ev, sub_eq_zero] using h
  · obtain ⟨c, hc, hcb⟩ := exists_pos_lower_bound hK (hg.continuousOn.mono hKU) hpos
    filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hC0) c hc] with n hn x hx v hv
    have hd : ‖gn n x - g x‖ < c := by
      have := hn x hx
      rwa [dist_comm, dist_eq_norm] at this
    have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h1 : |(gn n x - g x) v v| ≤ ‖gn n x - g x‖ * ‖v‖ * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm₂ (gn n x - g x) v v)
    have h2 : (gn n x - g x) v v = gn n x v v - g x v v := by simp
    have h3 : ‖gn n x - g x‖ * ‖v‖ * ‖v‖ < c * ‖v‖ ^ 2 := by
      nlinarith [mul_pos hvpos hvpos]
    have h4 := hcb x hx v
    have h5 := neg_abs_le ((gn n x - g x) v v)
    linarith

end Bilinear

end DifferentialGeometry.Analysis.Analytic
