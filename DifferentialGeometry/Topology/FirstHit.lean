module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

@[expose] public section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_first_hit_of_isClosed_of_invariant {X : Type*} [TopologicalSpace X]
    {γ : ℝ → X} {A F : Set X} (hA : IsClosed A) (hF : IsClosed F) (hγ : Continuous γ)
    (h0 : γ 0 ∈ A)
    (hinv : ∀ t, (∀ s ∈ Set.Icc 0 t, γ s ∉ F) → ∀ s ∈ Set.Icc 0 t, γ s ∈ A)
    {T : ℝ} (hT : 0 ≤ T) (hexit : γ T ∉ A) :
    ∃ t₁, 0 ≤ t₁ ∧ t₁ ≤ T ∧ γ t₁ ∈ F ∧ (∀ s ∈ Set.Icc 0 t₁, γ s ∈ A) ∧
      ∀ s ∈ Set.Ico 0 t₁, γ s ∉ F := by
  have hhit : ∃ s ∈ Icc 0 T, γ s ∈ F := by
    by_contra h
    push Not at h
    exact hexit (hinv T h T (right_mem_Icc.2 hT))
  have hc : IsCompact {s | s ∈ Icc 0 T ∧ γ s ∈ F} :=
    isCompact_Icc.inter_right (hF.preimage hγ)
  obtain ⟨t₁, hleast⟩ := hc.exists_isLeast hhit
  have ht₁I : t₁ ∈ Icc 0 T := hleast.1.1
  have ht₁F : γ t₁ ∈ F := hleast.1.2
  have hmin : ∀ s ∈ Ico 0 t₁, γ s ∉ F := by
    intro s hs hsF
    have := hleast.2 ⟨⟨hs.1, hs.2.le.trans ht₁I.2⟩, hsF⟩
    linarith [hs.2]
  have hbefore : ∀ s ∈ Ico 0 t₁, γ s ∈ A := fun s hs =>
    hinv s (fun u hu => hmin u ⟨hu.1, hu.2.trans_lt hs.2⟩) s (right_mem_Icc.2 hs.1)
  have ht₁A : γ t₁ ∈ A := by
    rcases ht₁I.1.eq_or_lt with h | h
    · rw [← h]
      exact h0
    · refine hA.mem_of_tendsto
        ((hγ.continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := Iio t₁))) ?_
      filter_upwards [Ico_mem_nhdsLT h] with s hs using hbefore s hs
  refine ⟨t₁, ht₁I.1, ht₁I.2, ht₁F, fun s hs => ?_, hmin⟩
  rcases hs.2.eq_or_lt with h | h
  · rw [h]
    exact ht₁A
  · exact hbefore s ⟨hs.1, h⟩

end DifferentialGeometry.Topology
