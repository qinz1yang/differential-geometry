module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

open Filter Set
open scoped Topology ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem HasDerivWithinAt.norm_le_of_eventually_norm_deriv_le
    {f : ℝ → F} {f' : F} {g : ℝ → ℝ} {b : ℝ}
    (hf : HasDerivWithinAt f f' (Iic b) b)
    (hdiff : ∀ᶠ t in 𝓝[<] b, DifferentiableAt ℝ f t)
    (hg : ContinuousWithinAt g (Iio b) b)
    (hbound : ∀ᶠ t in 𝓝[<] b, ‖_root_.deriv f t‖ ≤ g t) :
    ‖f'‖ ≤ g b := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro C hC
  have hbnd : ∀ᶠ t in 𝓝[<] b, DifferentiableAt ℝ f t ∧ ‖_root_.deriv f t‖ ≤ C := by
    filter_upwards [hdiff, hbound, hg.eventually (gt_mem_nhds hC)] with t ht ht' htC
    exact ⟨ht, ht'.trans htC.le⟩
  obtain ⟨a, hab, ha⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hbnd
  have hlim : Tendsto (slope f b) (𝓝[<] b) (𝓝 f') :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp : b ∉ Iio b)).mp
      (hf.mono Iio_subset_Iic_self)
  apply le_of_tendsto hlim.norm
  filter_upwards [Ioo_mem_nhdsLT hab] with r hr
  have hcont : ContinuousOn f (Icc r b) := by
    intro s hs
    rcases hs.2.eq_or_lt with hsb | hsb
    · subst s
      exact hf.continuousWithinAt.mono (fun _ hu => hu.2)
    · exact (ha ⟨hr.1.trans_le hs.1, hsb⟩).1.continuousAt.continuousWithinAt
  have hmv := norm_image_sub_le_of_norm_deriv_right_le_segment hcont
    (fun s hs => (ha ⟨hr.1.trans_le hs.1, hs.2⟩).1.hasDerivAt.hasDerivWithinAt)
    (fun s hs => (ha ⟨hr.1.trans_le hs.1, hs.2⟩).2)
    b ⟨hr.2.le, le_rfl⟩
  rw [slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_neg (sub_neg.mpr hr.2), neg_sub, norm_sub_rev,
    mul_comm, ← div_eq_mul_inv]
  exact (div_le_iff₀ (sub_pos.mpr hr.2)).mpr hmv

theorem HasDerivAt.norm_le_of_eventually_norm_deriv_le
    {f : ℝ → F} {f' : F} {g : ℝ → ℝ} {b : ℝ}
    (hf : HasDerivAt f f' b)
    (hdiff : ∀ᶠ t in 𝓝[<] b, DifferentiableAt ℝ f t)
    (hg : ContinuousWithinAt g (Iio b) b)
    (hbound : ∀ᶠ t in 𝓝[<] b, ‖_root_.deriv f t‖ ≤ g t) :
    ‖f'‖ ≤ g b :=
  hf.hasDerivWithinAt.norm_le_of_eventually_norm_deriv_le hdiff hg hbound

namespace DifferentialGeometry.Analysis

theorem norm_deriv_le_of_finite_exception
    {f : ℝ → F} {g : ℝ → ℝ} {s E : Set ℝ} (hs : IsOpen s) (hE : E.Finite)
    (hdiff : ∀ t ∈ s, DifferentiableAt ℝ f t) (hg : ContinuousOn g s)
    (hbound : ∀ t ∈ s, t ∉ E → ‖deriv f t‖ ≤ g t) :
    ∀ t ∈ s, ‖deriv f t‖ ≤ g t := by
  intro t ht
  have hs' : ∀ᶠ r in 𝓝[<] t, r ∈ s :=
    mem_nhdsWithin_of_mem_nhds (hs.mem_nhds ht)
  have hE' : ∀ᶠ r in 𝓝[<] t, r ∉ E :=
    ((nhdsLT_le_nhdsNE t).trans (nhdsNE_le_cofinite t)) hE.compl_mem_cofinite
  apply (hdiff t ht).hasDerivAt.norm_le_of_eventually_norm_deriv_le
  · exact hs'.mono fun r hr => hdiff r hr
  · exact ((hg t ht).continuousAt (hs.mem_nhds ht)).continuousWithinAt
  · filter_upwards [hs', hE'] with r hr hrE
    exact hbound r hr hrE

theorem abs_deriv_le_quadratic_of_finite_exception
    {f : ℝ → ℝ} {a b C q : ℝ} {E : Set ℝ} (hE : E.Finite)
    (hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t)
    (hbound : ∀ t ∈ Ioo a b, t ∉ E → q < f t → |deriv f t| ≤ C * (f t) ^ 2) :
    ∀ t ∈ Ioo a b, q < f t → |deriv f t| ≤ C * (f t) ^ 2 := by
  intro t ht hqt
  have hs : ∀ᶠ r in 𝓝[<] t, r ∈ Ioo a b :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 ht.2)
  have hE' : ∀ᶠ r in 𝓝[<] t, r ∉ E :=
    ((nhdsLT_le_nhdsNE t).trans (nhdsNE_le_cofinite t)) hE.compl_mem_cofinite
  have hq : ∀ᶠ r in 𝓝[<] t, q < f r :=
    ((hdiff t ht).continuousAt.eventually (lt_mem_nhds hqt)).filter_mono nhdsWithin_le_nhds
  have hg : ContinuousAt (fun r => C * (f r) ^ 2) t :=
    continuousAt_const.mul ((hdiff t ht).continuousAt.pow 2)
  have hb : ∀ᶠ r in 𝓝[<] t, ‖deriv f r‖ ≤ C * (f r) ^ 2 := by
    filter_upwards [hs, hE', hq] with r hr hrE hqr
    simpa only [Real.norm_eq_abs] using hbound r hr hrE hqr
  simpa only [Real.norm_eq_abs] using
    (hdiff t ht).hasDerivAt.norm_le_of_eventually_norm_deriv_le
      (hs.mono fun r hr => hdiff r hr) hg.continuousWithinAt hb

theorem abs_derivWithin_Iic_le_mul_sq_of_interior_bound
    (f : ℝ → ℝ) {a b C q : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hdiff : ∀ r ∈ Ioo a b, DifferentiableAt ℝ f r)
    (hq : q < f b)
    (hbound : ∀ r ∈ Ioo a b, q < f r → |deriv f r| ≤ C * (f r) ^ 2) :
    |derivWithin f (Iic b) b| ≤ C * (f b) ^ 2 := by
  have hf : ContinuousWithinAt f (Iio b) b := by
    have hh := (hcont b ⟨hab.le, le_rfl⟩).mono Ioo_subset_Icc_self
    rwa [ContinuousWithinAt, nhdsWithin_Ioo_eq_nhdsLT hab] at hh
  have hg : ContinuousWithinAt (fun r => C * (f r) ^ 2) (Iio b) b :=
    continuousWithinAt_const.mul (hf.pow 2)
  have hb : ∀ᶠ r in 𝓝[<] b, ‖deriv f r‖ ≤ C * (f r) ^ 2 := by
    filter_upwards [Ioo_mem_nhdsLT hab, hf.eventually_const_lt hq] with r hr hqr
    simpa only [Real.norm_eq_abs] using hbound r hr hqr
  by_cases hd : DifferentiableWithinAt ℝ f (Iic b) b
  · simpa only [Real.norm_eq_abs] using
      hd.hasDerivWithinAt.norm_le_of_eventually_norm_deriv_le
        (by
          filter_upwards [Ioo_mem_nhdsLT hab] with r hr
          exact hdiff r hr) hg hb
  · rw [derivWithin_zero_of_not_differentiableWithinAt hd, abs_zero]
    exact ge_of_tendsto hg (hb.mono fun r hr => (norm_nonneg (deriv f r)).trans hr)

theorem deriv_inv_mul_nonpos_of_eq_zero {σ φ : ℝ → ℝ} {x₀ L : ℝ}
    (hσ : ContinuousAt σ x₀) (hσpos : 0 < σ x₀)
    (hφ0 : φ x₀ = 0) (hφ : HasDerivAt φ L x₀) (hL : L ≤ 0) :
    deriv (fun y => (σ y)⁻¹ * φ y) x₀ ≤ 0 := by
  have hderiv : HasDerivAt (fun y => (σ y)⁻¹ * φ y) ((σ x₀)⁻¹ * L) x₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    have h1 : Tendsto (fun y => (σ y)⁻¹) (𝓝[≠] x₀) (𝓝 ((σ x₀)⁻¹)) :=
      (hσ.inv₀ (ne_of_gt hσpos)).tendsto.mono_left inf_le_left
    have h2 : Tendsto (fun y => (φ y - φ x₀) / (y - x₀)) (𝓝[≠] x₀) (𝓝 L) := by
      simpa only [slope_fun_def_field] using hφ.tendsto_slope
    refine Tendsto.congr' ?_ (h1.mul h2)
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [slope_def_field]
    rw [hφ0]
    ring
  rw [hderiv.deriv]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hσpos.le) hL

theorem nonneg_of_deriv_pos_Ico {σ : ℝ → ℝ} {a : ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ0 : σ 0 = 0)
    (hσd : ∀ y ∈ Ico 0 a, 0 < deriv σ y) {y : ℝ} (hy : y ∈ Ico 0 a) : 0 ≤ σ y := by
  have hmono : StrictMonoOn σ (Icc 0 y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 y) hσ.continuous.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    exact hσd x ⟨hx.1.le, hx.2.trans hy.2⟩
  rw [← hσ0]
  exact hmono.monotoneOn ⟨le_rfl, hy.1⟩ ⟨hy.1, le_rfl⟩ hy.1

end DifferentialGeometry.Analysis

section InvSqrtBarrier

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis.Calculus

theorem abs_fderivWithin_inv_sqrt_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {s : Set E} {x : E} {C a : ℝ}
    (hf : DifferentiableWithinAt ℝ f s x) (hpos : 0 < f x)
    (hs : UniqueDiffWithinAt ℝ s x) (v : E)
    (h : |fderivWithin ℝ f s x v| ≤ C * f x * Real.sqrt (f x) * a) :
    |fderivWithin ℝ (fun y => (Real.sqrt (f y))⁻¹) s x v| ≤ (C / 2) * a := by
  have hspos : 0 < Real.sqrt (f x) := Real.sqrt_pos.mpr hpos
  have hsquare : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt hpos.le
  have hconst : -(1 / (2 * Real.sqrt (f x))) / Real.sqrt (f x) ^ 2 =
      -(1 / (2 * (f x * Real.sqrt (f x)))) := by
    rw [hsquare]
    field_simp
  have hd : HasDerivAt (fun r : ℝ => (Real.sqrt r)⁻¹)
      (-(1 / (2 * (f x * Real.sqrt (f x))))) (f x) :=
    ((Real.hasDerivAt_sqrt hpos.ne').inv hspos.ne').congr_deriv hconst
  have hmf : HasFDerivWithinAt (fun y => (Real.sqrt (f y))⁻¹)
      (-(1 / (2 * (f x * Real.sqrt (f x)))) • fderivWithin ℝ f s x) s x := by
    refine (hd.hasFDerivAt.comp_hasFDerivWithinAt x hf.hasFDerivWithinAt).congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.comp_apply, smul_apply]
    rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  have hval : fderivWithin ℝ (fun y => (Real.sqrt (f y))⁻¹) s x v =
      -(1 / (2 * (f x * Real.sqrt (f x)))) * fderivWithin ℝ f s x v :=
    DFunLike.congr_fun (hmf.fderivWithin hs) v
  have hden : 0 < 2 * (f x * Real.sqrt (f x)) := by positivity
  rw [hval, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hden),
    div_mul_eq_mul_div, one_mul, div_le_iff₀ hden]
  calc
    |fderivWithin ℝ f s x v| ≤ C * f x * Real.sqrt (f x) * a := h
    _ = C / 2 * a * (2 * (f x * Real.sqrt (f x))) := by ring

theorem abs_fderiv_inv_sqrt_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {C : ℝ} (hf : DifferentiableAt ℝ f x) (hpos : 0 < f x)
    (v : E) (h : |fderiv ℝ f x v| ≤ C * f x * Real.sqrt (f x) * ‖v‖) :
    |fderiv ℝ (fun y => (Real.sqrt (f y))⁻¹) x v| ≤ (C / 2) * ‖v‖ := by
  simpa only [fderivWithin_univ] using
    abs_fderivWithin_inv_sqrt_le (s := Set.univ) hf.differentiableWithinAt hpos
      uniqueDiffWithinAt_univ v (by simpa only [fderivWithin_univ] using h)

end DifferentialGeometry.Analysis.Calculus
end
end InvSqrtBarrier

section BandBarrier

namespace DifferentialGeometry.Analysis.Calculus

open Set Filter

theorem le_of_deriv_eq_zero_on_band_until {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f Set.univ)
    {L : ℝ} (hL : 0 < L) (h0 : f 0 ≤ -L) {T : ℝ}
    (hderiv : ∀ t : ℝ, t ∈ Set.Icc 0 T → f t ∈ Set.Icc (-L) L → deriv f t = 0) :
    ∀ t : ℝ, t ∈ Set.Icc 0 T → f t ≤ -L := by
  intro t₁ ht₁
  by_contra hnot
  have hgt : -L < f t₁ := lt_of_not_ge hnot
  let A : Set ℝ := {t : ℝ | t ∈ Set.Icc 0 t₁ ∧ f t ≤ -L}
  have hAne : A.Nonempty := ⟨0, ⟨⟨le_rfl, ht₁.1⟩, h0⟩⟩
  have hAbdd : BddAbove A := ⟨t₁, by intro t ht; exact ht.1.2⟩
  let τ : ℝ := sSup A
  have hA0 : 0 ∈ A := ⟨⟨le_rfl, ht₁.1⟩, h0⟩
  have hτ0 : 0 ≤ τ := le_csSup hAbdd hA0
  have hτt₁ : τ ≤ t₁ := csSup_le hAne (by intro t ht; exact ht.1.2)
  have hcont : ContinuousAt f τ := (hf.continuousOn τ trivial).continuousAt Filter.univ_mem
  have hfτ_le : f τ ≤ -L := by
    have hcl : τ ∈ closure A := csSup_mem_closure hAne hAbdd
    have hright : ∀ᶠ u in nhdsWithin τ A, f u ≤ -L := by
      rw [Filter.eventually_iff_exists_mem]
      exact ⟨A ∩ Set.univ, inter_mem_nhdsWithin A Filter.univ_mem, by intro u hu; exact hu.1.2⟩
    have htend : Tendsto f (nhdsWithin τ A) (nhds (f τ)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hne : (nhdsWithin τ A).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    let _ := hne
    exact le_of_tendsto htend hright
  have hfτ_ge : -L ≤ f τ := by
    by_cases hτt₁' : τ = t₁
    · rw [hτt₁']
      exact le_of_lt hgt
    · have hlt : τ < t₁ := lt_of_le_of_ne hτt₁ (by intro h; exact hτt₁' h)
      by_contra hle
      have hlt' : f τ < -L := lt_of_not_ge hle
      have hU : {u : ℝ | f u < -L} ∈ nhds τ :=
        hcont.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt')
      rcases Metric.mem_nhds_iff.mp hU with ⟨δ, hδ, hball⟩
      let η : ℝ := min δ ((t₁ - τ) / 2)
      have hη0 : 0 < η := lt_min hδ (div_pos (sub_pos.mpr hlt) (by norm_num))
      have hτη : τ + η / 2 < t₁ := by
        dsimp [η]
        have hmin : min δ ((t₁ - τ) / 2) ≤ (t₁ - τ) / 2 := min_le_right δ ((t₁ - τ) / 2)
        nlinarith [hmin, hlt]
      have hτη' : τ < τ + η / 2 := by linarith [hη0]
      have hmem : τ + η / 2 ∈ A := by
        refine ⟨⟨le_trans hτ0 (le_of_lt hτη'), le_of_lt hτη⟩, ?_⟩
        have hin : τ + η / 2 ∈ Metric.ball τ δ := by
          rw [Metric.mem_ball, Real.dist_eq]
          rw [abs_of_pos (sub_pos.mpr hτη')]
          have hηle : η ≤ δ := min_le_left δ ((t₁ - τ) / 2)
          dsimp [η] at hηle
          nlinarith [hη0, hηle]
        exact le_of_lt (hball hin)
      have hle_sup : τ + η / 2 ≤ τ := le_csSup hAbdd hmem
      have hη2 : 0 < η / 2 := by positivity
      nlinarith [hη2, hle_sup]
  have hfτ : f τ = -L := le_antisymm hfτ_le hfτ_ge
  by_cases hτt₁' : τ = t₁
  · exact hnot (by simpa [hτt₁'] using hfτ_le)
  · have hlt : τ < t₁ := lt_of_le_of_ne hτt₁ (by intro h; exact hτt₁' h)
    have hτL : f τ < L := by
      rw [hfτ]
      linarith
    have hcontU : {u : ℝ | f u < L} ∈ nhds τ :=
      hcont.preimage_mem_nhds (isOpen_Iio.mem_nhds hτL)
    rcases Metric.mem_nhds_iff.mp hcontU with ⟨δ, hδ, hball⟩
    have hδ' : 0 < min δ ((t₁ - τ) / 2) :=
      lt_min hδ (div_pos (sub_pos.mpr hlt) (by norm_num))
    let ε : ℝ := min δ ((t₁ - τ) / 2)
    have hε0 : 0 < ε := hδ'
    have hτε : τ + ε < t₁ := by
      dsimp [ε]
      have hmin : min δ ((t₁ - τ) / 2) ≤ (t₁ - τ) / 2 := min_le_right δ ((t₁ - τ) / 2)
      nlinarith [hmin, hlt]
    have hfgt : ∀ t : ℝ, t ∈ Set.Ioo τ (τ + ε) → -L < f t := by
      intro t ht
      have htnotA : t ∉ A := by
        intro htA
        have hs : t ≤ τ := le_csSup hAbdd htA
        linarith [ht.1, hs]
      have htI : t ∈ Set.Icc 0 t₁ := ⟨le_trans hτ0 (le_of_lt ht.1), le_of_lt (lt_trans ht.2 hτε)⟩
      have hnotle : ¬ f t ≤ -L := by
        intro hle
        exact htnotA ⟨htI, hle⟩
      exact lt_of_not_ge hnotle
    have hflt : ∀ t : ℝ, t ∈ Set.Ioo τ (τ + ε) → f t < L := by
      intro t ht
      have hin : t ∈ Metric.ball τ δ := by
        rw [Metric.mem_ball, Real.dist_eq]
        rw [abs_of_pos (sub_pos.mpr ht.1)]
        change t - τ < δ
        have hle' : t - τ < ε := by linarith [ht.2]
        have hεle : ε ≤ δ := by
          dsimp [ε]
          exact min_le_left δ ((t₁ - τ) / 2)
        nlinarith [hεle, hle']
      exact hball hin
    have hcst : ∀ t : ℝ, t ∈ Set.Ioo τ (τ + ε) → f t = f (τ + ε / 2) := by
      intro t ht
      have hc := (isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (f := f)
        (s := Set.Ioo τ (τ + ε)) (hf.mono (by intro v hv; trivial)))
      have hder : EqOn (deriv f) 0 (Set.Ioo τ (τ + ε)) := by
        intro v hv
        have hstrip : f v ∈ Set.Icc (-L) L := by
          constructor
          · exact le_of_lt (hfgt v hv)
          · exact le_of_lt (hflt v hv)
        exact hderiv v ⟨le_trans hτ0 (le_of_lt hv.1),
          le_trans (le_of_lt (lt_trans hv.2 hτε)) ht₁.2⟩ hstrip
      exact hc hder (x := t) (y := τ + ε / 2) ht (by constructor <;> linarith [hε0])
    have hclosed : IsClosed {t : ℝ | f t = f (τ + ε / 2)} := by
      exact isClosed_eq (continuousOn_univ.mp hf.continuousOn) continuous_const
    have hmemτ : τ ∈ {t : ℝ | f t = f (τ + ε / 2)} := by
      have hcl : τ ∈ closure (Set.Ioo τ (τ + ε)) := by
        rw [closure_Ioo (by linarith [hε0] : τ ≠ τ + ε)]
        constructor <;> linarith [hε0]
      have hsub : Set.Ioo τ (τ + ε) ⊆ {t : ℝ | f t = f (τ + ε / 2)} := by
        intro u hu
        exact hcst u hu
      exact hclosed.closure_subset (closure_mono hsub hcl)
    have hconst : ∀ t : ℝ, t ∈ Set.Ioo τ (τ + ε) → f t = f τ := by
      intro t ht
      exact (hcst t ht).trans hmemτ.symm
    have hmid : τ + ε / 2 ∈ Set.Ioo τ (τ + ε) := by
      constructor <;> linarith [hε0]
    have hconstmid : f (τ + ε / 2) = f τ := hconst (τ + ε / 2) hmid
    have hgtmid : -L < f (τ + ε / 2) := hfgt (τ + ε / 2) hmid
    rw [hfτ] at hconstmid
    linarith [hgtmid, hconstmid]

theorem le_of_deriv_eq_zero_on_band {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f Set.univ)
    {L : ℝ} (hL : 0 < L) (h0 : f 0 ≤ -L)
    (hderiv : ∀ t : ℝ, f t ∈ Set.Icc (-L) L → deriv f t = 0) :
    ∀ t : ℝ, 0 ≤ t → f t ≤ -L := by
  intro t ht
  exact le_of_deriv_eq_zero_on_band_until hf hL h0
    (fun s _ hs => hderiv s hs) t ⟨ht, le_rfl⟩

end DifferentialGeometry.Analysis.Calculus
end BandBarrier
