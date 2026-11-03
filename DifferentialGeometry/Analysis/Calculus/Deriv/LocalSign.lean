module

public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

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
