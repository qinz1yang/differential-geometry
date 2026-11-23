module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

section SecantDerivativeBody

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Analysis

theorem norm_deriv_sub_secant_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' f'' : ℝ → F} {K l : ℝ} (hl : 0 < l)
    (hf : ∀ t ∈ Icc 0 l, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc 0 l, HasDerivAt f' (f'' t) t)
    (hK : ∀ t ∈ Icc 0 l, ‖f'' t‖ ≤ K) :
    ‖f' 0 - l⁻¹ • (f l - f 0)‖ ≤ K * l / 2 := by
  let g : ℝ → F := fun t => f t - f 0 - t • f' 0
  let B : ℝ → ℝ := fun t => K / 2 * t ^ 2
  have hderiv_bound : ∀ t ∈ Ico 0 l, ‖f' t - f' 0‖ ≤ K * t := by
    intro t ht
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t)
      (f := f') (f' := f'') (C := K)
      (fun s hs => (hf' s ⟨hs.1, hs.2.trans ht.2.le⟩).hasDerivWithinAt)
      (fun s hs => hK s ⟨hs.1, (hs.2.trans ht.2).le⟩) t ⟨ht.1, le_rfl⟩
    simpa only [sub_zero] using h
  have hcont : ContinuousOn g (Icc 0 l) := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => s • f' 0) (f' 0) t := by
      simpa using (hasDerivAt_id' t).smul_const (f' 0)
    have h2' : HasDerivAt ((fun s : ℝ => f s - f 0) - fun s : ℝ => s • f' 0)
        (f' t - f' 0) t :=
      ((hf t ht).sub_const (f 0)).sub h1
    have h2 : HasDerivAt g (f' t - f' 0) t := by
      convert h2' using 1
    exact h2.continuousAt.continuousWithinAt
  have hg' : ∀ t ∈ Ico 0 l, HasDerivWithinAt g (f' t - f' 0) (Ici t) t := by
    intro t ht
    have htI : t ∈ Icc 0 l := Ico_subset_Icc_self ht
    have h1 : HasDerivAt (fun s : ℝ => s • f' 0) (f' 0) t := by
      simpa using (hasDerivAt_id' t).smul_const (f' 0)
    have h2' : HasDerivAt ((fun s : ℝ => f s - f 0) - fun s : ℝ => s • f' 0)
        (f' t - f' 0) t :=
      ((hf t htI).sub_const (f 0)).sub h1
    have h2 : HasDerivAt g (f' t - f' 0) t := by
      convert h2' using 1
    exact h2.hasDerivWithinAt
  have hB : ∀ t, HasDerivAt B (K * t) t := by
    intro t
    have h := (hasDerivAt_pow 2 t).const_mul (K / 2)
    convert h using 1
    ring
  have hfence : ∀ x ∈ Icc 0 l, ‖g x‖ ≤ B x :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := l)
      hcont hg' (by simp [g, B]) hB hderiv_bound
  have hgl : ‖g l‖ ≤ K / 2 * l ^ 2 := by
    simpa [B] using hfence l ⟨hl.le, le_rfl⟩
  have hgl_eq : g l = -(l • (f' 0 - l⁻¹ • (f l - f 0))) := by
    dsimp only [g]
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
    abel
  have hgl_norm : ‖g l‖ = l * ‖f' 0 - l⁻¹ • (f l - f 0)‖ := by
    rw [hgl_eq, norm_neg, norm_smul, Real.norm_of_nonneg hl.le]
  rw [hgl_norm] at hgl
  have h1 : l * ‖f' 0 - l⁻¹ • (f l - f 0)‖ ≤ l * (K * l / 2) := by
    calc l * ‖f' 0 - l⁻¹ • (f l - f 0)‖ ≤ K / 2 * l ^ 2 := hgl
      _ = l * (K * l / 2) := by ring
  exact (mul_le_mul_iff_of_pos_left hl).mp h1

theorem abs_deriv_sub_secant_le {f f' f'' : ℝ → ℝ} {K l : ℝ} (hl : 0 < l)
    (hf : ∀ t ∈ Icc 0 l, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ Icc 0 l, HasDerivAt f' (f'' t) t)
    (hK : ∀ t ∈ Icc 0 l, |f'' t| ≤ K) : |f' 0 - (f l - f 0) / l| ≤ K * l / 2 := by
  have h := norm_deriv_sub_secant_le (F := ℝ) hl hf hf'
    (fun t ht => by simpa [Real.norm_eq_abs] using hK t ht)
  simpa [Real.norm_eq_abs, div_eq_inv_mul, smul_eq_mul, mul_comm] using h

end DifferentialGeometry.Analysis

end SecantDerivativeBody
noncomputable section

open Set Filter
open scoped Topology

namespace HasDerivAt

theorem eventually_lt_right_of_pos {f : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt f d t) (hd : 0 < d) :
    ∀ᶠ u in 𝓝[>] t, f t < f u := by
  have hs : Tendsto (slope f t) (𝓝[>] t) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp h).mono_left
      (nhdsWithin_mono _ fun u hu => ne_of_gt hu)
  filter_upwards [hs.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with u hu hut
  rw [slope_def_field] at hu
  have hut' : 0 < u - t := sub_pos.mpr hut
  have := (div_pos_iff.mp hu).resolve_right fun h' => absurd h'.2 (not_lt.mpr hut'.le)
  linarith [this.1]

theorem eventually_lt_left_of_pos {f : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt f d t) (hd : 0 < d) :
    ∀ᶠ u in 𝓝[<] t, f u < f t := by
  have hs : Tendsto (slope f t) (𝓝[<] t) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp h).mono_left
      (nhdsWithin_mono _ fun u hu => ne_of_lt hu)
  filter_upwards [hs.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with u hu hut
  rw [slope_def_field] at hu
  have hut' : u - t < 0 := sub_neg.mpr hut
  have := (div_pos_iff.mp hu).resolve_left fun h' => absurd h'.2 (not_lt.mpr hut'.le)
  linarith [this.1]

theorem exists_lt_of_ne {f : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt f d t) (hne : d ≠ 0) {δ : ℝ}
    (hδ : 0 < δ) : ∃ u ∈ Ioo (t - δ) (t + δ), f t < f u := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hd' : HasDerivAt (fun u => -f u) (-d) t := h.neg
    obtain ⟨u, hu, hu'⟩ := ((eventually_lt_left_of_pos hd' (by linarith)).and
      (Ioo_mem_nhdsLT (show t - δ < t by linarith))).exists
    exact ⟨u, ⟨hu'.1, by linarith [hu'.2]⟩, by linarith⟩
  · obtain ⟨u, hu, hu'⟩ := ((eventually_lt_right_of_pos h hpos).and
      (Ioo_mem_nhdsGT (show t < t + δ by linarith))).exists
    exact ⟨u, ⟨by linarith [hu'.1], hu'.2⟩, hu⟩

end HasDerivAt
