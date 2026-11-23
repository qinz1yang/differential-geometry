module

public import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
public import DifferentialGeometry.Geometry.Metric.CompleteMetricExists
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem hasFDerivAt_regularizedNorm (y : E) :
    HasFDerivAt (fun z : E => Real.sqrt (‖z‖ ^ 2 + 1))
      ((Real.sqrt (‖y‖ ^ 2 + 1))⁻¹ • innerSL ℝ y) y := by
  have h := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.add_const (1 : ℝ)).sqrt
    (ne_of_gt (show 0 < ‖y‖ ^ 2 + 1 by positivity))
  refine h.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]
  field_simp
  rfl

omit [FiniteDimensional ℝ E] in
private theorem contDiff_softRadius (D₁ : ℝ) :
    ContDiff ℝ ∞ (fun z : E =>
      Real.log (1 + Real.exp (Real.sqrt (‖z‖ ^ 2 + 1) - D₁))) := by
  have hρ : ContDiff ℝ ∞ (fun z : E => Real.sqrt (‖z‖ ^ 2 + 1)) :=
    ((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun z => ne_of_gt (by positivity)
  exact (contDiff_const.add ((hρ.sub contDiff_const).exp)).log fun z => ne_of_gt (by positivity)

omit [FiniteDimensional ℝ E] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem riemannianEDist_smul_le_of_inner_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) {e : E} {B s s' : ℝ}
    (hB : 0 ≤ B) (hss : s ≤ s')
    (hseg : ∀ r ∈ Icc s s', g.inner (r • e) e e ≤ B) :
    riemannianEDistOf g (s • e) (s' • e) ≤
      ENNReal.ofReal (Real.sqrt B * (s' - s)) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : E → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have henorm : ∀ (z : E) (v : TangentSpace 𝓘(ℝ, E) z),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner z v v)) := by
    intro z v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    congr 2
  let γ : ℝ → E := fun τ => (s + τ * (s' - s)) • e
  have hγd : ∀ τ : ℝ, HasDerivAt γ ((s' - s) • e) τ := by
    intro τ
    have h := (((hasDerivAt_id τ).mul_const (s' - s)).const_add s).smul_const e
    simpa only [id, one_mul] using h
  have hγc : ContDiff ℝ 1 γ := by
    change ContDiff ℝ 1 (fun τ : ℝ => (s + τ * (s' - s)) • e)
    fun_prop
  change riemannianEDist 𝓘(ℝ, E) (s • e) (s' • e) ≤ _
  have h := riemannianEDist_le_pathELength (I := 𝓘(ℝ, E)) (x := s • e) (y := s' • e) (γ := γ)
    (a := 0) (b := 1)
    (contMDiffOn_iff_contDiffOn.mpr hγc.contDiffOn) (by simp [γ]) (by simp [γ]) zero_le_one
  refine h.trans ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  calc ∫⁻ τ in Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E)) γ τ 1‖ₑ
      ≤ ∫⁻ _τ in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt B * (s' - s)) := by
        refine setLIntegral_mono' measurableSet_Icc fun τ hτ => ?_
        rw [henorm, mfderiv_eq_fderiv, (hγd τ).hasFDerivAt.fderiv]
        apply ENNReal.ofReal_le_ofReal
        have h0 : 0 ≤ s' - s := by linarith
        have hr : s + τ * (s' - s) ∈ Icc s s' :=
          ⟨by nlinarith [mul_nonneg hτ.1 h0], by nlinarith [mul_nonneg (sub_nonneg.mpr hτ.2) h0]⟩
        have hb := hseg _ hr
        have hts : (ContinuousLinearMap.toSpanSingleton ℝ ((s' - s) • e)) 1 = (s' - s) • e := by
          simp
        have key : Real.sqrt (g.inner (γ τ)
            ((ContinuousLinearMap.toSpanSingleton ℝ ((s' - s) • e)) 1)
            ((ContinuousLinearMap.toSpanSingleton ℝ ((s' - s) • e)) 1)) =
              Real.sqrt ((s' - s) ^ 2 * g.inner (γ τ) e e) := by
          rw [hts]
          have hL : g.inner (γ τ) ((s' - s) • e) ((s' - s) • e) =
              (s' - s) * g.inner (γ τ) e ((s' - s) • e) :=
            DFunLike.congr_fun ((g.inner (γ τ)).map_smul (s' - s) e) ((s' - s) • e)
          have hR : g.inner (γ τ) e ((s' - s) • e) =
              (s' - s) * g.inner (γ τ) e e :=
            (g.inner (γ τ) e).map_smul (s' - s) e
          rw [hL, hR]
          ring_nf
        refine key.le.trans ?_
        rw [Real.sqrt_le_left (by positivity)]
        change (s' - s) ^ 2 * g.inner ((s + τ * (s' - s)) • e) e e ≤ _
        have hb2 := mul_le_mul_of_nonneg_left hb (sq_nonneg (s' - s))
        have hB2 : (Real.sqrt B * (s' - s)) ^ 2 = (s' - s) ^ 2 * B := by
          rw [mul_pow, Real.sq_sqrt hB]
          ring
        rw [hB2]
        exact hb2
    _ = ENNReal.ofReal (Real.sqrt B * (s' - s)) := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, _root_.ENNReal.ofReal_one, mul_one]

omit [FiniteDimensional ℝ E] in
theorem riemannianEDistOf_le_of_quadratic_upper_bound
    (g g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) E) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hup : ∀ y v : E, g.inner y v v ≤ Λ * g₀.inner y v v)
    (h₀ : ∀ p q : E, riemannianEDistOf g₀ p q ≤ edist p q) (p q : E) :
    riemannianEDistOf g p q ≤ ENNReal.ofReal (Real.sqrt Λ * (‖p‖ + ‖q‖)) := by
  refine (edistOf_le_of_quad (I := 𝓘(ℝ, E)) g₀ g
    (zero_lt_one.trans_le hΛ) hup p q).trans ?_
  calc ENNReal.ofReal (Real.sqrt Λ) * riemannianEDistOf g₀ p q
      ≤ ENNReal.ofReal (Real.sqrt Λ) * edist p q :=
        mul_le_mul_of_nonneg_left (h₀ p q) (by positivity)
    _ = ENNReal.ofReal (Real.sqrt Λ * dist p q) := by
        rw [edist_dist, ← ENNReal.ofReal_mul (Real.sqrt_nonneg Λ)]
    _ ≤ ENNReal.ofReal (Real.sqrt Λ * (‖p‖ + ‖q‖)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        exact mul_le_mul_of_nonneg_left
          (by simpa only [dist_eq_norm] using norm_sub_le p q) (Real.sqrt_nonneg Λ)

omit [FiniteDimensional ℝ E] in
theorem riemannianEDist_le_of_radial_upper_bound
    (g g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) E) {D θ Λ : ℝ} (hD : 0 < D) (hθ : 0 ≤ θ)
    (hΛ : 1 ≤ Λ)
    (hfar : ∀ y : E, D ≤ ‖y‖ → g.inner y y y ≤ (1 + θ) * ‖y‖ ^ 2)
    (hup : ∀ y v : E, g.inner y v v ≤ Λ * g₀.inner y v v)
    (h₀ : ∀ p q : E, riemannianEDistOf g₀ p q ≤ edist p q)
    {a b : E} (ha : ‖a‖ ≤ D) :
    riemannianEDistOf g a b ≤ ENNReal.ofReal
      (2 * Real.sqrt Λ * D + Real.sqrt (1 + θ) * max 0 (‖b‖ - D)) := by
  have hcrude : ∀ p q : E, riemannianEDistOf g p q ≤
      ENNReal.ofReal (Real.sqrt Λ * (‖p‖ + ‖q‖)) := fun p q =>
    riemannianEDistOf_le_of_quadratic_upper_bound g g₀ hΛ hup h₀ p q
  have hsΛ := Real.sqrt_nonneg Λ
  rcases le_or_gt ‖b‖ D with hb | hb
  · refine (hcrude a b).trans (ENNReal.ofReal_le_ofReal ?_)
    have hmax : max 0 (‖b‖ - D) = 0 := max_eq_left (by linarith)
    rw [hmax, mul_zero, add_zero]
    have h1 : ‖a‖ + ‖b‖ ≤ 2 * D := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hsΛ
    linarith
  · have hb0 : 0 < ‖b‖ := hD.trans hb
    set e : E := ‖b‖⁻¹ • b with he
    have hbe : ‖b‖ • e = b := by
      rw [he, smul_smul, mul_inv_cancel₀ hb0.ne', one_smul]
    have hne : ‖e‖ = 1 := by
      rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb0.ne']
    have hseg : ∀ r ∈ Icc D ‖b‖, g.inner (r • e) e e ≤ 1 + θ := by
      intro r hr
      have hr0 : 0 < r := hD.trans_le hr.1
      have hn : ‖r • e‖ = r := by
        rw [norm_smul, hne, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
      have h := hfar (r • e) (by rw [hn]; exact hr.1)
      rw [hn] at h
      have hexp : g.inner (r • e) (r • e) (r • e) = r ^ 2 * g.inner (r • e) e e := by
        have hL : g.inner (r • e) (r • e) (r • e) =
            r * g.inner (r • e) e (r • e) :=
          DFunLike.congr_fun ((g.inner (r • e)).map_smul r e) (r • e)
        have hR : g.inner (r • e) e (r • e) = r * g.inner (r • e) e e :=
          (g.inner (r • e) e).map_smul r e
        rw [hL, hR]
        ring
      rw [hexp] at h
      have hr2 : 0 < r ^ 2 := by positivity
      exact le_of_mul_le_mul_left (by linarith) hr2
    have hrad := riemannianEDist_smul_le_of_inner_le g (e := e) (B := 1 + θ)
      (s := D) (s' := ‖b‖) (by linarith) hb.le hseg
    rw [hbe] at hrad
    have hmid := hcrude a (D • e)
    have hDe : ‖D • e‖ = D := by
      rw [norm_smul, hne, mul_one, Real.norm_eq_abs, abs_of_pos hD]
    rw [hDe] at hmid
    refine (riemannianEDistOf_triangle g a (D • e) b).trans ?_
    refine (add_le_add hmid hrad).trans ?_
    have hβ0 := Real.sqrt_nonneg (1 + θ)
    rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hβ0 (by linarith))]
    apply ENNReal.ofReal_le_ofReal
    rw [max_eq_right (by linarith)]
    have h1 : ‖a‖ + D ≤ 2 * D := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hsΛ
    linarith

theorem riemannianEDist_ge_of_radial_lower_bound
    (g g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) E) {D θ Λ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hΛ : 1 ≤ Λ)
    (hfar : ∀ y : E, D ≤ ‖y‖ → ∀ v : E,
      ⟪y, v⟫_ℝ ^ 2 * (1 - θ) ≤ ‖y‖ ^ 2 * g.inner y v v)
    (hlow : ∀ y v : E, g₀.inner y v v ≤ Λ * g.inner y v v)
    (hup : ∀ y v : E, g.inner y v v ≤ Λ * g₀.inner y v v)
    (hrad : ∀ y v : E, g₀.inner y y v = ⟪y, v⟫_ℝ)
    (hself : ∀ y : E, g₀.inner y y y = ‖y‖ ^ 2)
    (hfin₀ : ∀ p q : E, riemannianEDistOf g₀ p q ≠ ⊤)
    {a b : E} (ha : ‖a‖ ≤ D) :
    Real.sqrt (1 - θ) * (‖b‖ - (D + 1 + Λ)) - 1 ≤
      (riemannianEDistOf g a b).toReal := by
  set D₁ := D + 1 + Λ with hD₁
  set α := Real.sqrt (1 - θ) with hαdef
  have hα0 : 0 ≤ α := Real.sqrt_nonneg _
  have hα1 : α ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hαsq : α ^ 2 = 1 - θ := Real.sq_sqrt (by linarith)
  set f : E → ℝ := fun z => α * Real.log (1 + Real.exp (Real.sqrt (‖z‖ ^ 2 + 1) - D₁))
    with hfdef
  have hfsmooth : ContMDiff (𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ f :=
    contMDiff_iff_contDiff.mpr (contDiff_const.mul (contDiff_softRadius D₁))
  have hfin : riemannianEDistOf g a b ≠ ⊤ :=
    ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin₀ a b))
      (edistOf_le_of_quad (I := 𝓘(ℝ, E)) g₀ g (zero_lt_one.trans_le hΛ) hup a b)
  have hbound : ∀ (y : E) (v : E),
      mvfderiv (𝓘(ℝ, E)) f y v * mvfderiv (𝓘(ℝ, E)) f y v ≤ g.inner y v v := by
    intro y v
    set ρ := Real.sqrt (‖y‖ ^ 2 + 1) with hρdef
    set u := ρ - D₁ with hudef
    have hρpos : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
    have hρy : ‖y‖ ≤ ρ := by
      rw [hρdef]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hρy1 : ρ ≤ ‖y‖ + 1 := by
      rw [hρdef, Real.sqrt_le_left (by positivity)]
      have := norm_nonneg y
      linarith [sq_nonneg ‖y‖, mul_nonneg this zero_le_one]
    have hd := ((hasFDerivAt_regularizedNorm y).sub_const D₁).exp.const_add (1 : ℝ) |>.log
      (ne_of_gt (show 0 < 1 + Real.exp u by positivity)) |>.const_mul α
    have hval : mvfderiv (𝓘(ℝ, E)) f y v =
        α * ((1 + Real.exp u)⁻¹ * (Real.exp u * (ρ⁻¹ * ⟪y, v⟫_ℝ))) := by
      change mfderiv (𝓘(ℝ, E)) 𝓘(ℝ, ℝ) f y v = _
      rw [mfderiv_eq_fderiv, hd.fderiv]
      rfl
    rw [hval]
    have he : 0 < Real.exp u := Real.exp_pos u
    set σ := (1 + Real.exp u)⁻¹ * Real.exp u with hσdef
    have hσ0 : 0 ≤ σ := by positivity
    have hσ1 : σ ≤ 1 := by
      rw [hσdef, inv_mul_le_iff₀ (by positivity)]
      linarith
    have hσe : σ ≤ Real.exp u := by
      rw [hσdef]
      exact mul_le_of_le_one_left he.le (inv_le_one_of_one_le₀ (by linarith))
    have hexpand : α * ((1 + Real.exp u)⁻¹ * (Real.exp u * (ρ⁻¹ * ⟪y, v⟫_ℝ))) =
        α * σ * (⟪y, v⟫_ℝ / ρ) := by
      rw [hσdef]
      field_simp
    rw [hexpand]
    have hg0 := metric_inner_self_nonneg g y v
    have hρsq : ‖y‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hρy 2
    have hquot : (⟪y, v⟫_ℝ / ρ) ^ 2 = ⟪y, v⟫_ℝ ^ 2 / ρ ^ 2 := div_pow _ _ _
    have hsq : (α * σ * (⟪y, v⟫_ℝ / ρ)) * (α * σ * (⟪y, v⟫_ℝ / ρ)) =
        α ^ 2 * σ ^ 2 * (⟪y, v⟫_ℝ ^ 2 / ρ ^ 2) := by
      rw [← hquot]
      ring
    rw [hsq]
    rcases le_or_gt D ‖y‖ with hyD | hyD
    · have h1 := hfar y hyD v
      have h2 : ⟪y, v⟫_ℝ ^ 2 * (1 - θ) / ρ ^ 2 ≤ g.inner y v v := by
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_right hρsq hg0
        linarith
      have h3 : σ ^ 2 ≤ 1 := pow_le_one₀ hσ0 hσ1
      calc α ^ 2 * σ ^ 2 * (⟪y, v⟫_ℝ ^ 2 / ρ ^ 2) ≤ α ^ 2 * 1 * (⟪y, v⟫_ℝ ^ 2 / ρ ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        _ = ⟪y, v⟫_ℝ ^ 2 * (1 - θ) / ρ ^ 2 := by rw [hαsq]; ring
        _ ≤ g.inner y v v := h2
    · have hcs := DifferentialGeometry.Geometry.Riemannian.abs_inner_le_sqrt_mul_sqrt g₀ y y v
      have hrad : ⟪y, v⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2 * g₀.inner y v v := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hcs 2
        rw [sq_abs, hrad y v, hself y, mul_pow,
          Real.sq_sqrt (sq_nonneg ‖y‖),
          Real.sq_sqrt (metric_inner_self_nonneg g₀ y v)] at h
        exact h
      have hu : u ≤ -Λ := by linarith
      have hexpΛ : Real.exp u * Λ ≤ 1 := by
        have h1 : Real.exp u ≤ Real.exp (-Λ) := Real.exp_le_exp.mpr hu
        have h2 : Λ + 1 ≤ Real.exp Λ := Real.add_one_le_exp Λ
        have h3 : Real.exp (-Λ) * Real.exp Λ = 1 := by rw [← Real.exp_add]; simp
        have hpos := Real.exp_pos (-Λ)
        calc Real.exp u * Λ ≤ Real.exp (-Λ) * Λ := mul_le_mul_of_nonneg_right h1 (by linarith)
          _ ≤ Real.exp (-Λ) * Real.exp Λ := mul_le_mul_of_nonneg_left (by linarith) hpos.le
          _ = 1 := h3
      have hσΛ : σ ^ 2 * Λ ≤ 1 := by
        have : σ * Λ ≤ 1 := (mul_le_mul_of_nonneg_right hσe (by linarith)).trans hexpΛ
        calc σ ^ 2 * Λ = σ * (σ * Λ) := by ring
          _ ≤ σ * 1 := mul_le_mul_of_nonneg_left this hσ0
          _ ≤ 1 := by linarith
      have h4 : ⟪y, v⟫_ℝ ^ 2 / ρ ^ 2 ≤ Λ * g.inner y v v := by
        rw [div_le_iff₀ (by positivity)]
        have h5 := hlow y v
        calc ⟪y, v⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2 * g₀.inner y v v := hrad
          _ ≤ ρ ^ 2 * g₀.inner y v v :=
              mul_le_mul_of_nonneg_right hρsq (metric_inner_self_nonneg g₀ y v)
          _ ≤ ρ ^ 2 * (Λ * g.inner y v v) := mul_le_mul_of_nonneg_left h5 (sq_nonneg ρ)
          _ = Λ * g.inner y v v * ρ ^ 2 := by ring
      have hα2 : α ^ 2 ≤ 1 := pow_le_one₀ hα0 hα1
      calc α ^ 2 * σ ^ 2 * (⟪y, v⟫_ℝ ^ 2 / ρ ^ 2) ≤ 1 * σ ^ 2 * (Λ * g.inner y v v) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right hα2 (sq_nonneg _)) h4
              (by positivity) (by positivity)
        _ = (σ ^ 2 * Λ) * g.inner y v v := by ring
        _ ≤ 1 * g.inner y v v := mul_le_mul_of_nonneg_right hσΛ hg0
        _ = g.inner y v v := one_mul _
  have hlip := ofReal_abs_sub_le_riemannianEDistOf g f hfsmooth hbound a b
  rw [ENNReal.ofReal_le_iff_le_toReal hfin] at hlip
  have hfb : α * (‖b‖ - D₁) ≤ f b := by
    set u := Real.sqrt (‖b‖ ^ 2 + 1) - D₁ with hudef
    have h1 : u ≤ Real.log (1 + Real.exp u) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      linarith [Real.exp_pos u]
    have h2 : ‖b‖ - D₁ ≤ u := by
      have : ‖b‖ ≤ Real.sqrt (‖b‖ ^ 2 + 1) := Real.le_sqrt_of_sq_le (by linarith)
      linarith
    exact mul_le_mul_of_nonneg_left (h2.trans h1) hα0
  have hfa : f a ≤ 1 := by
    set u := Real.sqrt (‖a‖ ^ 2 + 1) - D₁ with hudef
    have hρa : Real.sqrt (‖a‖ ^ 2 + 1) ≤ ‖a‖ + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      have := norm_nonneg a
      linarith [sq_nonneg ‖a‖]
    have hu : u ≤ 0 := by linarith
    have h1 : Real.log (1 + Real.exp u) ≤ Real.exp u := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp u by positivity)
      linarith
    have h2 : Real.exp u ≤ 1 := Real.exp_le_one_iff.mpr hu
    have h3 : 0 ≤ Real.log (1 + Real.exp u) :=
      Real.log_nonneg (by linarith [Real.exp_pos u])
    change α * Real.log (1 + Real.exp u) ≤ 1
    calc α * Real.log (1 + Real.exp u) ≤ 1 * 1 := mul_le_mul hα1 (h1.trans h2) h3 zero_le_one
      _ = 1 := one_mul 1
  have habs : f b - f a ≤ |f a - f b| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  linarith

end DifferentialGeometry.Geometry.Riemannian
