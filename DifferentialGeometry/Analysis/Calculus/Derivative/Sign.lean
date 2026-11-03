module

public import Mathlib.Analysis.Calculus.DerivativeTest

@[expose] public section

open Filter Set SignType
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem HasDerivAt.exists_forall_neg_left_pos_right
    {φ : ℝ → ℝ} {d s : ℝ} (h : HasDerivAt φ d s) (hd : 0 < d) (hs : φ s = 0) :
    ∃ δ > 0, (∀ s' ∈ Set.Ioo (s - δ) s, φ s' < 0) ∧
      (∀ s' ∈ Set.Ioo s (s + δ), 0 < φ s') := by
  have hderiv : deriv φ s = d := h.deriv
  have hsign :
      ∀ᶠ x in 𝓝 s, sign (φ x) = sign (x - s) :=
    eventually_nhdsWithin_sign_eq_of_deriv_pos
      (f := φ) (x₀ := s) (by simpa [hderiv] using hd) hs
  obtain ⟨l, u, hsu, hsub⟩ := hsign.exists_Ioo_subset
  refine ⟨min (s - l) (u - s),
    lt_min (sub_pos.mpr hsu.1) (sub_pos.mpr hsu.2), ?_, ?_⟩
  · intro x hx
    have hxmem : x ∈ Set.Ioo l u := by
      constructor
      · have hδ : min (s - l) (u - s) ≤ s - l := min_le_left _ _
        linarith [hx.1]
      · exact lt_trans hx.2 hsu.2
    have hxneg : sign (x - s) = -1 := by
      rw [sign_eq_neg_one_iff]
      exact sub_neg.mpr hx.2
    have hphi : sign (φ x) = -1 := by
      simpa [hxneg] using hsub hxmem
    exact sign_eq_neg_one_iff.mp hphi
  · intro x hx
    have hxmem : x ∈ Set.Ioo l u := by
      constructor
      · exact lt_trans hsu.1 hx.1
      · have hδ : min (s - l) (u - s) ≤ u - s := min_le_right _ _
        linarith [hx.2]
    have hxpos : sign (x - s) = 1 := by
      rw [sign_eq_one_iff]
      exact sub_pos.mpr hx.1
    have hphi : sign (φ x) = 1 := by
      simpa [hxpos] using hsub hxmem
    exact sign_eq_one_iff.mp hphi

end DifferentialGeometry.Analysis
