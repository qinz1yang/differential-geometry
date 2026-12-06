module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop

public section

section

namespace DifferentialGeometry.Analysis

theorem sInf_image_eq_and_mem_of_gap {X : Type*} {L : X → ℝ} {A B : Set X}
    (hAB : A ⊆ B) (hA : A.Nonempty) (hb : BddBelow (L '' A))
    {η : ℝ} (hη : 0 ≤ η)
    (hgap : ∀ x ∈ B, x ∉ A → sInf (L '' A) + η ≤ L x) :
    sInf (L '' B) = sInf (L '' A) ∧
      ∀ ε : ℝ, ε < η → ∀ x ∈ B, L x < sInf (L '' B) + ε → x ∈ A := by
  classical
  have hBnon : (L '' B).Nonempty := (hA.image L).mono (Set.image_mono hAB)
  have hlowB : ∀ z ∈ L '' B, sInf (L '' A) ≤ z := by
    rintro z ⟨x, hx, rfl⟩
    by_cases hxA : x ∈ A
    · exact csInf_le hb ⟨x, hxA, rfl⟩
    · exact (hgap x hx hxA).trans' (le_add_of_nonneg_right hη)
  have hbB : BddBelow (L '' B) := ⟨sInf (L '' A), hlowB⟩
  have hle : sInf (L '' A) ≤ sInf (L '' B) := le_csInf hBnon hlowB
  have hge : sInf (L '' B) ≤ sInf (L '' A) := by
    apply le_csInf (hA.image L)
    rintro _ ⟨a, ha, rfl⟩
    exact csInf_le hbB ⟨a, hAB ha, rfl⟩
  have hEq : sInf (L '' B) = sInf (L '' A) := le_antisymm hge hle
  refine ⟨hEq, ?_⟩
  intro ε hε x hx hlt
  by_contra hxnot
  rw [hEq] at hlt
  have hle' : sInf (L '' A) + ε ≤ L x :=
    (add_le_add_right hε.le (sInf (L '' A))).trans (hgap x hx hxnot)
  exact (not_lt_of_ge hle') hlt

theorem sInf_image_eq_and_mem_of_gap_withTop {X : Type*} {L : X → WithTop ℝ} {A B : Set X}
    (hAB : A ⊆ B) (hA : A.Nonempty) (hb : BddBelow (L '' A))
    {η : WithTop ℝ} (hη : 0 ≤ η)
    (hgap : ∀ x ∈ B, x ∉ A → sInf (L '' A) + η ≤ L x) :
    sInf (L '' B) = sInf (L '' A) ∧
      ∀ ε : WithTop ℝ, ε < η → ∀ x ∈ B, L x < sInf (L '' B) + ε → x ∈ A := by
  classical
  have hBnon : (L '' B).Nonempty := (hA.image L).mono (Set.image_mono hAB)
  have hlowB : ∀ z ∈ L '' B, sInf (L '' A) ≤ z := by
    rintro z ⟨x, hx, rfl⟩
    by_cases hxA : x ∈ A
    · exact csInf_le hb ⟨x, hxA, rfl⟩
    · exact (le_add_of_nonneg_right hη).trans (hgap x hx hxA)
  have hbB : BddBelow (L '' B) := ⟨sInf (L '' A), hlowB⟩
  have hle : sInf (L '' A) ≤ sInf (L '' B) := le_csInf hBnon hlowB
  have hge : sInf (L '' B) ≤ sInf (L '' A) := by
    apply le_csInf (hA.image L)
    rintro _ ⟨a, ha, rfl⟩
    exact csInf_le hbB ⟨a, hAB ha, rfl⟩
  have hEq : sInf (L '' B) = sInf (L '' A) := le_antisymm hge hle
  refine ⟨hEq, ?_⟩
  intro ε hε x hx hlt
  by_contra hxnot
  rw [hEq] at hlt
  have hle' : sInf (L '' A) + ε ≤ L x :=
    (add_le_add_right hε.le (sInf (L '' A))).trans (hgap x hx hxnot)
  exact (not_lt_of_ge hle') hlt

end DifferentialGeometry.Analysis
