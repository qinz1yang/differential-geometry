module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Algebra.Support

@[expose] public section

open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem exists_contDiff_hasCompactSupport_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hsub : tsupport f ⊆ U) (hc : IsCompact (tsupport f)) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ x ∈ U, F x = f x) ∧ F = U.indicator f := by
  classical
  refine ⟨U.indicator f, ?_, ?_, ?_, rfl⟩
  · have hUdiff : ContDiffOn ℝ ∞ (U.indicator f) U := by
      refine hf.congr ?_
      intro x hx
      rw [Set.indicator_of_mem hx]
    have hcompl : ContDiffOn ℝ ∞ (U.indicator f) (tsupport f)ᶜ := by
      refine (contDiffOn_const (c := (0 : ℝ)) (s := (tsupport f)ᶜ)).congr ?_
      intro x hx
      by_cases hxU : x ∈ U
      · rw [Set.indicator_of_mem hxU]
        exact image_eq_zero_of_notMem_tsupport hx
      · rw [Set.indicator_of_notMem hxU]
    have hunion : U ∪ (tsupport f)ᶜ = univ := by
      ext x
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
      by_cases hx : x ∈ tsupport f
      · exact Or.inl (hsub hx)
      · exact Or.inr hx
    exact contDiff_of_contDiffOn_union_of_isOpen hUdiff hcompl hunion hU
      (isClosed_tsupport _).isOpen_compl
  · refine HasCompactSupport.mono (f := f) (f' := U.indicator f) hc ?_
    intro x hx
    change (U.indicator f) x ≠ 0 at hx
    change f x ≠ 0
    by_cases hxU : x ∈ U
    · rw [Set.indicator_of_mem hxU] at hx
      exact hx
    · rw [Set.indicator_of_notMem hxU] at hx
      exact (hx rfl).elim
  · intro x hx
    rw [Set.indicator_of_mem hx]

end DifferentialGeometry.Analysis
