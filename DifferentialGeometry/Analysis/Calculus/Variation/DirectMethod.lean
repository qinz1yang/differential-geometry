module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.IsLUB

public section

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem exists_minimizer_of_compact_sublevel_lsc
    {Y : Type*} [TopologicalSpace Y]
    {A : Y → Real} {C : Set Y}
    (hCclosed : IsClosed C) (hCne : C.Nonempty)
    (hcomp : ∀ c, IsCompact (closure {γ | γ ∈ C ∧ A γ ≤ c}))
    (hlsc : LowerSemicontinuousOn A C) :
    ∃ γ ∈ C, ∀ δ ∈ C, A γ ≤ A δ := by
  have hne : (A '' C).Nonempty := hCne.image A
  have hbdd : BddBelow (A '' C) := by
    by_contra h
    rw [not_bddBelow_iff] at h
    have hseq : ∀ n : Nat, ∃ b ∈ A '' C, b < -(n : Real) := fun n => h (-(n : Real))
    choose u hu hlt using hseq
    choose γ hγ hA using hu
    let c₀ : Real := max (A (γ 0)) 0
    let K : Set Y := closure {δ | δ ∈ C ∧ A δ ≤ c₀}
    have hγK : ∀ n, γ n ∈ K := by
      intro n
      apply subset_closure
      refine ⟨hγ n, ?_⟩
      rw [hA n]
      have hn : -(n : Real) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg n)
      exact (hlt n).le.trans (hn.trans (le_max_right _ _))
    have hmap : map γ atTop ≤ 𝓟 K :=
      tendsto_principal.mpr (Eventually.of_forall hγK)
    obtain ⟨z, hzK, hzcl⟩ := (hcomp c₀).exists_clusterPt hmap
    have hzC : z ∈ C := by
      have hsub : K ⊆ C := by
        have hmono : K ⊆ closure C := closure_mono (fun δ hδ => hδ.1)
        rwa [hCclosed.closure_eq] at hmono
      exact hsub hzK
    let G : Filter Y := nhds z ⊓ map γ atTop
    have hGne : G.NeBot := hzcl
    have hGnhds : G ≤ 𝓝[C] z := by
      apply le_inf inf_le_left
      exact (inf_le_right : G ≤ map γ atTop).trans
        (tendsto_principal.mpr (Eventually.of_forall hγ))
    have hsmallTop : ∀ᶠ n in atTop, A (γ n) < A z - 1 := by
      obtain ⟨N, hN⟩ := exists_nat_gt (-(A z - 1))
      refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
      have : (N : Real) ≤ n := by exact_mod_cast hn
      have : u n < -(n : Real) := hlt n
      rw [hA n]
      linarith
    have hsmallMap : ∀ᶠ x in map γ atTop, A x < A z - 1 :=
      Filter.eventually_map.mpr hsmallTop
    have hsmallG : ∀ᶠ x in G, A x < A z - 1 :=
      hsmallMap.filter_mono inf_le_right
    have hlcG : ∀ᶠ x in G, A z - 1 < A x :=
      ((hlsc z hzC) (A z - 1) (by linarith)).filter_mono hGnhds
    obtain ⟨x, hx₁, hx₂⟩ := (hsmallG.and hlcG).exists
    linarith
  let m : Real := sInf (A '' C)
  obtain ⟨u, huanti, hutend, humem⟩ := exists_seq_tendsto_sInf hne hbdd
  choose γ hγ hA using humem
  let c : Real := max (A (γ 0)) (m + 1)
  let K : Set Y := closure {δ | δ ∈ C ∧ A δ ≤ c}
  have hγK : ∀ n, γ n ∈ K := by
    intro n
    apply subset_closure
    refine ⟨hγ n, ?_⟩
    rw [hA n]
    have hc : u 0 ≤ c := by
      rw [← hA 0]
      exact le_max_left _ _
    exact (huanti (Nat.zero_le n)).trans hc
  have hmap : map γ atTop ≤ 𝓟 K :=
    tendsto_principal.mpr (Eventually.of_forall hγK)
  obtain ⟨z, hzK, hzcl⟩ := (hcomp c).exists_clusterPt hmap
  have hzC : z ∈ C := by
    have hsub : K ⊆ C := by
      have hmono : K ⊆ closure C := closure_mono (fun δ hδ => hδ.1)
      rwa [hCclosed.closure_eq] at hmono
    exact hsub hzK
  let G : Filter Y := nhds z ⊓ map γ atTop
  have hGne : G.NeBot := hzcl
  have hGnhds : G ≤ 𝓝[C] z := by
    apply le_inf inf_le_left
    exact (inf_le_right : G ≤ map γ atTop).trans
      (tendsto_principal.mpr (Eventually.of_forall hγ))
  have hmz : m ≤ A z := csInf_le hbdd ⟨z, hzC, rfl⟩
  have hzm : A z ≤ m := by
    by_contra h
    have : m < A z := lt_of_not_ge h
    let y : Real := (m + A z) / 2
    have hym : m < y := by dsimp only [y]; linarith
    have hyz : y < A z := by dsimp only [y]; linarith
    have hlc : ∀ᶠ x in G, y < A x :=
      ((hlsc z hzC) y hyz).filter_mono hGnhds
    have hsmallTop : ∀ᶠ n in atTop, A (γ n) < y := by
      filter_upwards [hutend.eventually (isOpen_Iio.mem_nhds hym)] with n hn
      rwa [hA n]
    have hsmallMap : ∀ᶠ x in map γ atTop, A x < y :=
      Filter.eventually_map.mpr hsmallTop
    have hsmallG : ∀ᶠ x in G, A x < y :=
      hsmallMap.filter_mono inf_le_right
    obtain ⟨x, hx₁, hx₂⟩ := (hlc.and hsmallG).exists
    linarith
  have hzeq : A z = m := le_antisymm hzm hmz
  refine ⟨z, hzC, fun δ hδ => ?_⟩
  rw [hzeq]
  exact csInf_le hbdd ⟨δ, hδ, rfl⟩

theorem exists_minimizer_of_compact_sublevel_lsc_on_curves
    {X : Type*} [MetricSpace X]
    (A : (Real → X) → Real) (x y : X)
    (hcomp : ∀ c, IsCompact (closure {γ : Real → X |
      A γ ≤ c ∧ γ 0 = x ∧ γ 1 = y}))
    (hlsc : LowerSemicontinuousOn A {γ : Real → X | γ 0 = x ∧ γ 1 = y})
    (hne : ∃ γ : Real → X, γ 0 = x ∧ γ 1 = y) :
    ∃ γ : Real → X, γ 0 = x ∧ γ 1 = y ∧
      ∀ δ : Real → X, δ 0 = x → δ 1 = y → A γ ≤ A δ := by
  let C : Set (Real → X) := {γ | γ 0 = x ∧ γ 1 = y}
  have hCclosed : IsClosed C := by
    apply IsClosed.inter (s₁ := {γ : Real → X | γ 0 = x}) (s₂ := {γ : Real → X | γ 1 = y})
    · exact isClosed_eq (continuous_apply 0) continuous_const
    · exact isClosed_eq (continuous_apply 1) continuous_const
  have hcomp' : ∀ c, IsCompact (closure {γ | γ ∈ C ∧ A γ ≤ c}) := by
    intro c
    convert hcomp c using 3
    ext γ
    simp only [C, Set.mem_ofPred_eq]
    tauto
  obtain ⟨γ, hγC, hmin⟩ := exists_minimizer_of_compact_sublevel_lsc hCclosed hne hcomp' hlsc
  exact ⟨γ, hγC.1, hγC.2, fun δ hδ0 hδ1 => hmin δ ⟨hδ0, hδ1⟩⟩

end DifferentialGeometry.Analysis
