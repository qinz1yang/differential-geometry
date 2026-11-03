module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Set Metric Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.Convex

theorem isCompact_convex_lens {f : ℝ → ℝ} (hf : ConcaveOn ℝ Set.univ f)
    (hfc : Continuous f)
    (hcoer : Tendsto f Filter.atBot Filter.atBot ∧ Tendsto f Filter.atTop Filter.atBot)
    {a : ℝ} (hex : ∃ y, a < f y) :
    IsCompact {z : ℝ × ℝ | a ≤ z.1 ∧ z.1 ≤ f z.2} ∧
    Convex ℝ {z : ℝ × ℝ | a ≤ z.1 ∧ z.1 ≤ f z.2} ∧
    interior {z : ℝ × ℝ | a ≤ z.1 ∧ z.1 ≤ f z.2} = {z | a < z.1 ∧ z.1 < f z.2} ∧
    frontier {z : ℝ × ℝ | a ≤ z.1 ∧ z.1 ≤ f z.2} =
      {z | z.1 = a ∧ a ≤ f z.2} ∪ {z | z.1 = f z.2 ∧ a ≤ z.1} := by
  let X : Set (ℝ × ℝ) := {z | a ≤ z.1 ∧ z.1 ≤ f z.2}
  have hXclosed : IsClosed X := by
    dsimp only [X]
    exact (isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst (hfc.comp continuous_snd))
  have hXconv : Convex ℝ X := by
    intro p hp q hq s t hs ht hst
    change a ≤ s * p.1 + t * q.1 ∧ s * p.1 + t * q.1 ≤ f (s * p.2 + t * q.2)
    constructor
    · have haeq : s * a + t * a = a := by rw [← add_mul, hst, one_mul]
      nlinarith [mul_nonneg hs (sub_nonneg.mpr hp.1), mul_nonneg ht (sub_nonneg.mpr hq.1)]
    · have hle : s * p.1 + t * q.1 ≤ s * f p.2 + t * f q.2 := by
        nlinarith [mul_nonneg hs (sub_nonneg.mpr hp.2), mul_nonneg ht (sub_nonneg.mpr hq.2)]
      have hconc : s * f p.2 + t * f q.2 ≤ f (s * p.2 + t * q.2) := by
        simpa only [smul_eq_mul] using
          hf.2 (mem_univ p.2) (mem_univ q.2) hs ht hst
      exact hle.trans hconc
  have hstrict : {z : ℝ × ℝ | a < z.1 ∧ z.1 < f z.2} ⊆ interior X := by
    apply interior_maximal
    · intro z hz
      exact ⟨hz.1.le, hz.2.le⟩
    · exact (isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_fst (hfc.comp continuous_snd))
  obtain ⟨y₀, hy₀⟩ := hex
  have hbot : ∀ᶠ y in atBot, f y < a := hcoer.1.eventually_lt_atBot a
  obtain ⟨lo, hlo⟩ := eventually_atBot.mp hbot
  have htop : ∀ᶠ y in atTop, f y < a := hcoer.2.eventually_lt_atBot a
  obtain ⟨hi, hhi⟩ := eventually_atTop.mp htop
  let L : ℝ := max (max (-lo) hi) 0
  have hL0 : 0 ≤ L := le_max_right _ _
  have hLlo : -lo ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have hLhi : hi ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have hout : ∀ y : ℝ, y < -L ∨ L < y → f y < a := by
    intro y hy
    rcases hy with hlt | hgt
    · exact hlo y (le_of_lt (hlt.trans_le (by linarith)))
    · exact hhi y (le_of_lt (hLhi.trans_lt hgt))
  have hy₀I : y₀ ∈ Icc (-L) L := by
    rw [mem_Icc]
    by_contra h
    have hdisj : y₀ < -L ∨ L < y₀ := by
      by_cases hleft : -L ≤ y₀
      · right
        exact lt_of_not_ge (fun hright => h ⟨hleft, hright⟩)
      · left
        exact lt_of_not_ge hleft
    linarith [hout y₀ hdisj]
  obtain ⟨xM, hxM, hMmax⟩ := isCompact_Icc.exists_isMaxOn
    (s := Icc (-L) L) ⟨0, by constructor <;> linarith [hL0]⟩ hfc.continuousOn
  let M : ℝ := f xM
  have hMglobal : ∀ y : ℝ, f y ≤ M := by
    intro y
    by_cases hy : y ∈ Icc (-L) L
    · exact hMmax hy
    · have hdisj : y < -L ∨ L < y := by
        by_cases hleft : -L ≤ y
        · right
          exact lt_of_not_ge (fun hright => hy ⟨hleft, hright⟩)
        · left
          exact lt_of_not_ge hleft
      have hlt : f y < a := hout y hdisj
      have haleM : a < M := hy₀.trans_le (hMmax hy₀I)
      exact hlt.le.trans haleM.le
  have hcompact : IsCompact X := by
    have hsub : X ⊆ Icc a M ×ˢ Icc (-L) L := by
      intro z hz
      refine ⟨⟨hz.1, hz.2.trans (hMglobal z.2)⟩, ?_⟩
      rw [mem_Icc]
      by_contra h
      have hdisj : z.2 < -L ∨ L < z.2 := by
        by_cases hleft : -L ≤ z.2
        · right
          exact lt_of_not_ge (fun hright => h ⟨hleft, hright⟩)
        · left
          exact lt_of_not_ge hleft
      linarith [hout z.2 hdisj, hz.1, hz.2]
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hXclosed hsub
  have hfrontier : frontier X =
      {z | z.1 = a ∧ a ≤ f z.2} ∪ {z | z.1 = f z.2 ∧ a ≤ z.1} := by
    ext z
    constructor
    · intro hz
      have hzX : z ∈ X := hXclosed.closure_eq ▸ hz.1
      by_cases hza : z.1 = a
      · exact Or.inl ⟨hza, by rw [← hza]; exact hzX.2⟩
      · by_cases hzf : z.1 = f z.2
        · exact Or.inr ⟨hzf, hzX.1⟩
        · have hlt₁ : a < z.1 := lt_of_le_of_ne hzX.1 (Ne.symm hza)
          have hlt₂ : z.1 < f z.2 := lt_of_le_of_ne hzX.2 hzf
          exact (disjoint_left.mp disjoint_interior_frontier (hstrict ⟨hlt₁, hlt₂⟩) hz).elim
    · rintro (hz | hz)
      · have hzX : z ∈ X := ⟨hz.1.ge, by rw [hz.1]; exact hz.2⟩
        rw [frontier_eq_closure_inter_closure]
        refine ⟨?_, ?_⟩
        · rw [hXclosed.closure_eq]
          exact hzX
        rw [Metric.mem_closure_iff]
        intro ε hε
        refine ⟨(z.1 - ε / 2, z.2), ?_, ?_⟩
        · change ¬ (a ≤ z.1 - ε / 2 ∧ z.1 - ε / 2 ≤ f z.2)
          intro hh
          linarith [hh.1, hz.1, half_pos hε]
        · rw [Prod.dist_eq, dist_self, Real.dist_eq]
          simp only [show z.1 - (z.1 - ε / 2) = ε / 2 by ring,
            abs_of_pos (half_pos hε), max_eq_left (half_pos hε).le]
          linarith
      · have hzX : z ∈ X := ⟨hz.2, hz.1.le⟩
        rw [frontier_eq_closure_inter_closure]
        refine ⟨?_, ?_⟩
        · rw [hXclosed.closure_eq]
          exact hzX
        rw [Metric.mem_closure_iff]
        intro ε hε
        refine ⟨(z.1 + ε / 2, z.2), ?_, ?_⟩
        · change ¬ (a ≤ z.1 + ε / 2 ∧ z.1 + ε / 2 ≤ f z.2)
          intro hh
          linarith [hh.2, hz.1, half_pos hε]
        · rw [Prod.dist_eq, dist_self, Real.dist_eq]
          simp only [show z.1 - (z.1 + ε / 2) = -(ε / 2) by ring, abs_neg,
            abs_of_pos (half_pos hε), max_eq_left (half_pos hε).le]
          linarith
  have hinterior : interior X = {z | a < z.1 ∧ z.1 < f z.2} := by
    apply subset_antisymm
    · intro p hp
      have hpX := interior_subset hp
      have hpn : p ∉ frontier X := disjoint_left.mp disjoint_interior_frontier hp
      rw [hfrontier] at hpn
      constructor
      · refine lt_of_le_of_ne hpX.1 ?_
        intro he
        exact hpn (Or.inl ⟨he.symm, he ▸ hpX.2⟩)
      · refine lt_of_le_of_ne hpX.2 ?_
        intro he
        exact hpn (Or.inr ⟨he, hpX.1⟩)
    · exact hstrict
  exact ⟨hcompact, hXconv, hinterior, hfrontier⟩

end DifferentialGeometry.Analysis.Convex
