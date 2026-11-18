module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ContDiff.Defs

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
