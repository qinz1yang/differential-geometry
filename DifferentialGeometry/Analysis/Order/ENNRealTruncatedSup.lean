module

public import Mathlib.Basic.ENNReal.Real

@[expose] public section

open scoped ENNReal

namespace DifferentialGeometry.Analysis

theorem min_iSup_ofReal_le_of_agree {P Q : ℝ → Prop} {d : ℝ≥0∞}
    (hP : ∀ r s : ℝ, 0 < s → s ≤ r → P r → P s)
    (hPQ : ∀ r : ℝ, 0 < r → ENNReal.ofReal r ≤ d → P r → Q r) :
    min (⨆ (r : ℝ) (_ : 0 < r) (_ : P r), ENNReal.ofReal r) d ≤
      min (⨆ (r : ℝ) (_ : 0 < r) (_ : Q r), ENNReal.ofReal r) d := by
  refine le_min ?_ (min_le_right _ _)
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨t, -, hlt1, hlt2⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
  have htP : ENNReal.ofReal t < ⨆ (r : ℝ) (_ : 0 < r) (_ : P r), ENNReal.ofReal r :=
    lt_of_lt_of_le hlt2 (min_le_left _ _)
  have htd : ENNReal.ofReal t ≤ d := (lt_of_lt_of_le hlt2 (min_le_right _ _)).le
  obtain ⟨r, hr⟩ := lt_iSup_iff.mp htP
  obtain ⟨hr0, hr⟩ := lt_iSup_iff.mp hr
  obtain ⟨hPr, hr⟩ := lt_iSup_iff.mp hr
  have htpos : 0 < t := ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hlt1)
  have htr : t ≤ r := ((ENNReal.ofReal_lt_ofReal_iff hr0).mp hr).le
  have hQt : Q t := hPQ t htpos htd (hP r t htpos htr hPr)
  have hle : ENNReal.ofReal t ≤ ⨆ (r : ℝ) (_ : 0 < r) (_ : Q r), ENNReal.ofReal r :=
    le_iSup_of_le t (le_iSup_of_le htpos (le_iSup_of_le hQt le_rfl))
  exact (not_lt.mpr hle) hlt1

end DifferentialGeometry.Analysis
