module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import DifferentialGeometry.Topology.Connected.Frontier
public import Mathlib.Tactic

@[expose] public section

open Set Topology Metric

namespace DifferentialGeometry.Topology.Metric

private theorem subset_interior_or_subset_compl_of_disjoint_frontier {E : Type*}
    [TopologicalSpace E] {A X : Set E} (hX : IsClosed X) (hA : IsPreconnected A)
    (hAX : Disjoint A (frontier X)) : A ⊆ interior X ∨ A ⊆ Xᶜ := by
  by_cases hne : (A ∩ interior X).Nonempty
  · exact Or.inl
      (DifferentialGeometry.Topology.subset_interior_of_isPreconnected_of_disjoint_frontier
        hA hAX hne)
  · refine Or.inr fun z hz hzX => hne ⟨z, hz, ?_⟩
    by_contra hzi
    exact Set.disjoint_left.mp hAX hz ⟨hX.closure_eq.symm ▸ hzX, hzi⟩

theorem inter_ball_eq_of_frontier_subset_plane {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} {a n q : E} {ρ : ℝ}
    (hXc : IsClosed X) (hXcl : closure (interior X) = X) (ha : a ∈ frontier X) (hn : n ≠ 0)
    (hfr : frontier X ∩ Metric.ball a ρ ⊆ {x | inner ℝ n (x - a) = 0}) (hq : q ∈ Metric.ball a ρ)
    (hqn : 0 < inner ℝ n (q - a)) (hqX : q ∉ X) :
    X ∩ Metric.ball a ρ = {x | inner ℝ n (x - a) ≤ 0} ∩ Metric.ball a ρ := by
  set Hp := {x : E | 0 < inner ℝ n (x - a)} ∩ ball a ρ with hHp
  set Hm := {x : E | inner ℝ n (x - a) < 0} ∩ ball a ρ with hHm
  have hHpc : IsPreconnected Hp := by
    have h1 : {x : E | 0 < inner ℝ n (x - a)} = {x | inner ℝ n a < innerₗ E n x} := by
      ext x
      simp only [mem_ofPred_eq, innerₗ_apply_apply, inner_sub_right, sub_pos]
    rw [hHp, h1]
    exact ((convex_halfSpace_gt (innerₗ E n).isLinear _).inter (convex_ball a ρ)).isPreconnected
  have hHmc : IsPreconnected Hm := by
    have h1 : {x : E | inner ℝ n (x - a) < 0} = {x | innerₗ E n x < inner ℝ n a} := by
      ext x
      simp only [mem_ofPred_eq, innerₗ_apply_apply, inner_sub_right, sub_neg]
    rw [hHm, h1]
    exact ((convex_halfSpace_lt (innerₗ E n).isLinear _).inter (convex_ball a ρ)).isPreconnected
  have hdisj : ∀ H ⊆ ball a ρ, H ⊆ {x | inner ℝ n (x - a) ≠ 0} → Disjoint H (frontier X) :=
    fun H hHb hH0 => Set.disjoint_left.mpr fun x hxH hxF =>
      hH0 hxH (hfr ⟨hxF, hHb hxH⟩)
  have hHpX : Hp ⊆ Xᶜ := by
    rcases subset_interior_or_subset_compl_of_disjoint_frontier
      hXc hHpc (hdisj Hp inter_subset_right fun x hx => hx.1.ne') with h | h
    · exact absurd (interior_subset (h ⟨hqn, hq⟩)) hqX
    · exact h
  have hHmX : Hm ⊆ interior X := by
    rcases subset_interior_or_subset_compl_of_disjoint_frontier
      hXc hHmc (hdisj Hm inter_subset_right fun x hx => hx.1.ne) with h | h
    · exact h
    · exfalso
      have haint : a ∈ closure (interior X) := by rw [hXcl]; exact hXc.frontier_subset ha
      obtain ⟨y, hyb, hyint⟩ := mem_closure_iff.mp haint (ball a ρ) isOpen_ball
        (mem_ball_self (pos_of_mem_ball hq))
      have hy0 : inner ℝ n (y - a) = 0 := by
        rcases lt_trichotomy (inner ℝ n (y - a)) 0 with h' | h' | h'
        · exact absurd (interior_subset hyint) (h ⟨h', hyb⟩)
        · exact h'
        · exact absurd (interior_subset hyint) (hHpX ⟨h', hyb⟩)
      obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter isOpen_ball) y
        ⟨hyint, hyb⟩
      have hnn : 0 < inner ℝ n n := real_inner_self_pos.mpr hn
      set t := r / (2 * (‖n‖ + 1)) with ht
      have ht0 : 0 < t := div_pos hr (by positivity)
      have hmem : y - t • n ∈ ball y r := by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht0, ht, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg n]
      obtain ⟨hmint, hmb⟩ := hrsub hmem
      have hneg : inner ℝ n (y - t • n - a) < 0 := by
        have : y - t • n - a = (y - a) - t • n := by abel
        rw [this, inner_sub_right, hy0, real_inner_smul_right]
        nlinarith
      exact h ⟨hneg, hmb⟩ (interior_subset hmint)
  ext x
  constructor
  · rintro ⟨hxX, hxb⟩
    refine ⟨?_, hxb⟩
    change inner ℝ n (x - a) ≤ 0
    by_contra hpos
    push Not at hpos
    exact hHpX ⟨hpos, hxb⟩ hxX
  · rintro ⟨hle, hxb⟩
    change inner ℝ n (x - a) ≤ 0 at hle
    refine ⟨?_, hxb⟩
    rcases hle.lt_or_eq with hlt | heq
    · exact interior_subset (hHmX ⟨hlt, hxb⟩)
    · rw [← hXc.closure_eq]
      have hnn : 0 < inner ℝ n n := real_inner_self_pos.mpr hn
      have hdx : 0 < ρ - dist x a := sub_pos.mpr (mem_ball.mp hxb)
      refine mem_closure_iff.mpr fun U hU hxU => ?_
      obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hxU
      set t := min r (ρ - dist x a) / (2 * (‖n‖ + 1)) with ht
      have ht0 : 0 < t := div_pos (lt_min hr hdx) (by positivity)
      have hdist : dist (x - t • n) x < min r (ρ - dist x a) := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht0, ht, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg n, lt_min hr hdx]
      have hmb : x - t • n ∈ ball a ρ := by
        rw [mem_ball]
        have := dist_triangle (x - t • n) x a
        have := min_le_right r (ρ - dist x a)
        linarith
      have hneg : inner ℝ n (x - t • n - a) < 0 := by
        have : x - t • n - a = (x - a) - t • n := by abel
        rw [this, inner_sub_right, heq, real_inner_smul_right]
        nlinarith
      exact ⟨x - t • n, hrU (lt_of_lt_of_le hdist (min_le_left _ _)),
        interior_subset (hHmX ⟨hneg, hmb⟩)⟩

theorem inter_ball_eq_of_frontier_subset_plane_of_mem_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} {a n q : E} {ρ : ℝ}
    (hXc : IsClosed X) (ha : a ∈ frontier X) (hn : n ≠ 0)
    (hfr : frontier X ∩ Metric.ball a ρ ⊆ {x | inner ℝ n (x - a) = 0}) (hq : q ∈ Metric.ball a ρ)
    (hqn : inner ℝ n (q - a) < 0) (hqX : q ∈ interior X) :
    X ∩ Metric.ball a ρ = {x | inner ℝ n (x - a) ≤ 0} ∩ Metric.ball a ρ := by
  have hρ : 0 < ρ := pos_of_mem_ball hq
  have hnn : 0 < inner ℝ n n := real_inner_self_pos.mpr hn
  set Hp := {x : E | 0 < inner ℝ n (x - a)} ∩ ball a ρ with hHp
  set Hm := {x : E | inner ℝ n (x - a) < 0} ∩ ball a ρ with hHm
  have hHpc : IsPreconnected Hp := by
    have h1 : {x : E | 0 < inner ℝ n (x - a)} = {x | inner ℝ n a < innerₗ E n x} := by
      ext x
      simp only [mem_ofPred_eq, innerₗ_apply_apply, inner_sub_right, sub_pos]
    rw [hHp, h1]
    exact ((convex_halfSpace_gt (innerₗ E n).isLinear _).inter (convex_ball a ρ)).isPreconnected
  have hHmc : IsPreconnected Hm := by
    have h1 : {x : E | inner ℝ n (x - a) < 0} = {x | innerₗ E n x < inner ℝ n a} := by
      ext x
      simp only [mem_ofPred_eq, innerₗ_apply_apply, inner_sub_right, sub_neg]
    rw [hHm, h1]
    exact ((convex_halfSpace_lt (innerₗ E n).isLinear _).inter (convex_ball a ρ)).isPreconnected
  have hdisj : ∀ H ⊆ ball a ρ, H ⊆ {x | inner ℝ n (x - a) ≠ 0} → Disjoint H (frontier X) :=
    fun H hHb hH0 => Set.disjoint_left.mpr fun x hxH hxF =>
      hH0 hxH (hfr ⟨hxF, hHb hxH⟩)
  have hHmX : Hm ⊆ interior X := by
    rcases subset_interior_or_subset_compl_of_disjoint_frontier
      hXc hHmc (hdisj Hm inter_subset_right fun x hx => hx.1.ne) with h | h
    · exact h
    · exact absurd (interior_subset hqX) (h ⟨hqn, hq⟩)
  have hplane : ∀ x ∈ ball a ρ, inner ℝ n (x - a) = 0 → x ∈ X := by
    intro x hxb heq
    rw [← hXc.closure_eq]
    have hdx : 0 < ρ - dist x a := sub_pos.mpr (mem_ball.mp hxb)
    refine mem_closure_iff.mpr fun U hU hxU => ?_
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hxU
    set t := min r (ρ - dist x a) / (2 * (‖n‖ + 1)) with ht
    have ht0 : 0 < t := div_pos (lt_min hr hdx) (by positivity)
    have hdist : dist (x - t • n) x < min r (ρ - dist x a) := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht0, ht, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg n, lt_min hr hdx]
    have hmb : x - t • n ∈ ball a ρ := by
      rw [mem_ball]
      have := dist_triangle (x - t • n) x a
      have := min_le_right r (ρ - dist x a)
      linarith
    have hneg : inner ℝ n (x - t • n - a) < 0 := by
      have : x - t • n - a = (x - a) - t • n := by abel
      rw [this, inner_sub_right, heq, real_inner_smul_right]
      nlinarith
    exact ⟨x - t • n, hrU (lt_of_lt_of_le hdist (min_le_left _ _)),
      interior_subset (hHmX ⟨hneg, hmb⟩)⟩
  have hHpX : Hp ⊆ Xᶜ := by
    rcases subset_interior_or_subset_compl_of_disjoint_frontier
      hXc hHpc (hdisj Hp inter_subset_right fun x hx => hx.1.ne') with h | h
    · exfalso
      apply ha.2
      refine interior_maximal (fun x hxb => ?_) isOpen_ball (mem_ball_self hρ)
      rcases lt_trichotomy (inner ℝ n (x - a)) 0 with h' | h' | h'
      · exact interior_subset (hHmX ⟨h', hxb⟩)
      · exact hplane x hxb h'
      · exact interior_subset (h ⟨h', hxb⟩)
    · exact h
  ext x
  constructor
  · rintro ⟨hxX, hxb⟩
    refine ⟨?_, hxb⟩
    change inner ℝ n (x - a) ≤ 0
    by_contra hpos
    push Not at hpos
    exact hHpX ⟨hpos, hxb⟩ hxX
  · rintro ⟨hle, hxb⟩
    change inner ℝ n (x - a) ≤ 0 at hle
    refine ⟨?_, hxb⟩
    rcases hle.lt_or_eq with hlt | heq
    · exact interior_subset (hHmX ⟨hlt, hxb⟩)
    · exact hplane x hxb heq

end DifferentialGeometry.Topology.Metric
