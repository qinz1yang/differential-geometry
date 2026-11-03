module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.UniformSpace.Cauchy

@[expose] public section

noncomputable section

open Set Function Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem tendsto_of_norm_deriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P P' : ℝ → E} {b C : ℝ}
    (hderiv : ∀ s : ℝ, s < b → HasDerivAt P (P' s) s)
    (hbound : ∀ s : ℝ, s < b → ‖P' s‖ ≤ C) :
    ∃ w : E, Tendsto P (𝓝[<] b) (𝓝 w) := by
  have hNB : (𝓝[<] b).NeBot := nhdsLT_neBot b
  suffices hcauchy : Cauchy (Filter.map P (𝓝[<] b)) by
    exact cauchy_map_iff_exists_tendsto.mp hcauchy
  refine Metric.cauchy_iff.mpr ⟨Filter.map_neBot, ?_⟩
  have hC_nn : 0 ≤ C := by
    obtain ⟨s, hs⟩ := exists_lt b
    exact le_trans (norm_nonneg _) (hbound s hs)
  intro ε hε
  have hCC_pos : 0 < C + 1 := by linarith
  set η : ℝ := ε / (C + 1) with hη_def
  have hη_pos : 0 < η := div_pos hε hCC_pos
  have hIoo_mem : P '' Set.Ioo (b - η) b ∈ Filter.map P (𝓝[<] b) :=
    Filter.image_mem_map (Ioo_mem_nhdsLT (by linarith : b - η < b))
  refine ⟨P '' Set.Ioo (b - η) b, hIoo_mem, ?_⟩
  rintro x ⟨sx, hsx, rfl⟩ y ⟨sy, hsy, rfl⟩
  set s : ℝ := min sx sy with hs_def
  set t : ℝ := max sx sy with ht_def
  have hst : s ≤ t := min_le_max
  have ht_hi : t < b := max_lt hsx.2 hsy.2
  have ht_sub_s_lt : t - s < η := by
    rcases le_total sx sy with h | h
    · rw [hs_def, ht_def, min_eq_left h, max_eq_right h]; linarith [hsy.2, hsx.1]
    · rw [hs_def, ht_def, min_eq_right h, max_eq_left h]; linarith [hsx.2, hsy.1]
  have hmvt : ‖P t - P s‖ ≤ C * (t - s) := by
    have hIcc_sub : Set.Icc s t ⊆ Set.Iio b := fun τ hτ => lt_of_le_of_lt hτ.2 ht_hi
    have hderivW : ∀ x ∈ Set.Icc s t, HasDerivWithinAt P (P' x) (Set.Icc s t) x :=
      fun x hx => (hderiv x (hIcc_sub hx)).hasDerivWithinAt
    have hboundW : ∀ x ∈ Set.Ico s t, ‖P' x‖ ≤ C :=
      fun x hx => hbound x (lt_of_lt_of_le hx.2 ht_hi.le)
    exact norm_image_sub_le_of_norm_deriv_le_segment' hderivW hboundW t
      (right_mem_Icc.mpr hst)
  have h_dist_eq : dist (P sx) (P sy) = ‖P t - P s‖ := by
    rcases le_total sx sy with h | h
    · rw [hs_def, ht_def, min_eq_left h, max_eq_right h, dist_eq_norm, norm_sub_rev]
    · rw [hs_def, ht_def, min_eq_right h, max_eq_left h, dist_eq_norm]
  rw [h_dist_eq]
  calc ‖P t - P s‖ ≤ C * (t - s) := hmvt
    _ ≤ C * η := mul_le_mul_of_nonneg_left ht_sub_s_lt.le hC_nn
    _ < ε := by
        rw [hη_def]
        have hrw : C * (ε / (C + 1)) = ε * (C / (C + 1)) := by ring
        rw [hrw]
        have hfrac : C / (C + 1) < 1 := by rw [div_lt_one hCC_pos]; linarith
        have := mul_lt_mul_of_pos_left hfrac hε
        rwa [mul_one] at this

end DifferentialGeometry.Analysis
