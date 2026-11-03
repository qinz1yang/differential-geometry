module

public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_maximizing_sequence_of_unbounded_continuousOn
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : ℝ → X → ℝ} {ω : ℝ} (hω : 0 < ω)
    (hcont : ∀ T < ω, ContinuousOn (fun p : ℝ × X => f p.1 p.2)
      (Icc 0 T ×ˢ univ))
    (hunbounded : ∀ A : ℝ, ∃ t ∈ Ioo 0 ω, ∃ x : X, A < f t x) :
    ∃ t : ℕ → ℝ, ∃ x : ℕ → X,
      (∀ i, 0 < t i ∧ t i < ω) ∧ Tendsto t atTop (𝓝 ω) ∧
      (∀ i s, s ∈ Icc 0 (t i) → ∀ y : X, f s y ≤ f (t i) (x i)) ∧
      Tendsto (fun i => f (t i) (x i)) atTop atTop := by
  classical
  have hbound : ∀ T : ℝ, T < ω → ∃ B : ℝ, ∀ s ∈ Icc 0 T, ∀ z : X, f s z ≤ B := by
    intro T hT
    have hcomp : IsCompact (Icc 0 T ×ˢ (univ : Set X)) :=
      isCompact_Icc.prod isCompact_univ
    obtain ⟨B, hB⟩ := hcomp.bddAbove_image (hcont T hT)
    exact ⟨B, fun s hs z => hB (a := f s z) ⟨(s, z), ⟨hs, mem_univ _⟩, rfl⟩⟩
  let δ : ℝ := ω / 2
  have hδpos : 0 < δ := by
    dsimp [δ]
    linarith
  have hδlt : δ < ω := by
    dsimp [δ]
    linarith
  obtain ⟨B, hB⟩ := hbound δ hδlt
  have hex : ∀ i : ℕ, ∃ t : ℝ, ∃ x : X,
      t ∈ Ioo 0 ω ∧ max ((i : ℝ) + 1) B < f t x := by
    intro i
    rcases hunbounded (max ((i : ℝ) + 1) B) with ⟨t, ht, x, hx⟩
    exact ⟨t, x, ht, hx⟩
  choose u x hu using hex
  have hmax : ∀ i : ℕ, ∃ p : ℝ × X, p ∈ Icc 0 (u i) ×ˢ univ ∧
      ∀ q ∈ Icc 0 (u i) ×ˢ univ, f q.1 q.2 ≤ f p.1 p.2 := by
    intro i
    have hcomp : IsCompact (Icc 0 (u i) ×ˢ (univ : Set X)) :=
      isCompact_Icc.prod isCompact_univ
    have hmem : ((u i, x i) : ℝ × X) ∈ Icc 0 (u i) ×ˢ (univ : Set X) :=
      ⟨⟨(hu i).1.1.le, le_rfl⟩, mem_univ _⟩
    exact hcomp.exists_isMaxOn ⟨(u i, x i), hmem⟩ (hcont (u i) (hu i).1.2)
  choose p hp using hmax
  let t : ℕ → ℝ := fun i => (p i).1
  let y : ℕ → X := fun i => (p i).2
  have htpos : ∀ i, 0 < t i := by
    intro i
    by_contra hnot
    have htle : t i ≤ δ := le_trans (le_of_not_gt hnot) hδpos.le
    have hleB : f (t i) (y i) ≤ B :=
      hB (t i) ⟨(hp i).1.1.1, htle⟩ (y i)
    have hraw : f (u i) (x i) ≤ f (t i) (y i) :=
      (hp i).2 (u i, x i) ⟨⟨(hu i).1.1.le, le_rfl⟩, mem_univ _⟩
    have hBlt : B < f (u i) (x i) :=
      lt_of_le_of_lt (le_max_right _ _) (hu i).2
    linarith
  have htω : ∀ i, t i < ω := fun i => lt_of_le_of_lt (hp i).1.1.2 (hu i).1.2
  have htle : ∀ i, t i ≤ u i := fun i => (hp i).1.1.2
  have hvalue : Tendsto (fun i => f (t i) (y i)) atTop atTop := by
    apply tendsto_atTop.2
    intro A
    obtain ⟨N, hN⟩ := exists_nat_gt A
    filter_upwards [eventually_ge_atTop N] with i hi
    have hNi : (N : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    have hAN : A ≤ (i : ℝ) := le_of_lt (lt_of_lt_of_le hN hNi)
    have hraw : f (u i) (x i) ≤ f (t i) (y i) :=
      (hp i).2 (u i, x i) ⟨⟨(hu i).1.1.le, le_rfl⟩, mem_univ _⟩
    have hile : (i : ℝ) + 1 ≤ max ((i : ℝ) + 1) B := le_max_left _ _
    linarith [(hu i).2]
  have htend : Tendsto t atTop (𝓝 ω) := by
    rw [tendsto_order]
    constructor
    · intro b hb
      by_cases hb0 : b < 0
      · filter_upwards [Eventually.of_forall htpos] with i hi
        exact lt_trans hb0 hi
      · push Not at hb0
        obtain ⟨B', hB'⟩ := hbound b hb
        filter_upwards [hvalue.eventually_gt_atTop B'] with i hi
        by_contra hnot
        have hle : t i ≤ b := le_of_not_gt hnot
        exact not_lt_of_ge
          (hB' (t i) ⟨(htpos i).le, hle⟩ (y i)) hi
    · intro b hb
      filter_upwards [Eventually.of_forall htω] with i hi
      exact lt_trans hi hb
  refine ⟨t, y, fun i => ⟨htpos i, htω i⟩, htend, ?_, hvalue⟩
  intro i s hs z
  exact (hp i).2 (s, z) ⟨⟨hs.1, le_trans hs.2 (htle i)⟩, mem_univ _⟩

end DifferentialGeometry.Topology
