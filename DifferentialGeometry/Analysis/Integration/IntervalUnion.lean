module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

@[expose] public section

noncomputable section
open Set MeasureTheory

namespace DifferentialGeometry.Analysis

theorem volume_sdiff_iUnion_Ico_eq_volume_sdiff_iUnion_Icc (s : Finset (ℝ × ℝ)) (a b : ℝ) :
    volume (Icc a b \ {t | ∃ uv ∈ s, t ∈ Ico uv.1 uv.2}) =
      volume (Icc a b \ {t | ∃ uv ∈ s, t ∈ Icc uv.1 uv.2}) := by
  let ends : Set ℝ := Prod.snd '' (s : Set (ℝ × ℝ))
  have hfinite : ends.Finite := s.finite_toSet.image Prod.snd
  apply measure_congr
  filter_upwards [hfinite.countable.ae_notMem volume] with t ht
  have hgood : (∃ uv ∈ s, t ∈ Icc uv.1 uv.2) ↔
      (∃ uv ∈ s, t ∈ Ico uv.1 uv.2) := by
    constructor
    · rintro ⟨uv, huv, htu, htv⟩
      refine ⟨uv, huv, htu, ?_⟩
      rcases lt_or_eq_of_le htv with hlt | heq
      · exact hlt
      · exact False.elim (ht ⟨uv, huv, heq.symm⟩)
    · rintro ⟨uv, huv, htu, htv⟩
      exact ⟨uv, huv, htu, htv.le⟩
  apply propext
  change (t ∈ Icc a b ∧ ¬ (∃ uv ∈ s, t ∈ Ico uv.1 uv.2)) ↔
    (t ∈ Icc a b ∧ ¬ (∃ uv ∈ s, t ∈ Icc uv.1 uv.2))
  rw [hgood]

end DifferentialGeometry.Analysis
