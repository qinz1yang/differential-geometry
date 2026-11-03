module

public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set

namespace DifferentialGeometry.Topology

theorem completion_coe_mem_closure_image_iff {X : Type*} [MetricSpace X]
    {S : Set X} {z : X} :
    (z : UniformSpace.Completion X) ∈
      closure ((fun w : X => (w : UniformSpace.Completion X)) '' S) ↔ z ∈ closure S := by
  have h := (UniformSpace.Completion.isDenseEmbedding_coe (α := X)).isEmbedding.closure_eq_preimage_closure_image S
  rw [h]
  change (z : UniformSpace.Completion X) ∈
      closure ((fun w : X => (w : UniformSpace.Completion X)) '' S) ↔
    (z : UniformSpace.Completion X) ∈
      closure ((fun w : X => (w : UniformSpace.Completion X)) '' S)
  exact Iff.rfl

theorem exists_compact_near_minimizing_hull
    {X : Type*} [MetricSpace X] (E : UniformSpace.Completion X) (S : Set X)
    (hcomp : ∀ a : ℝ, 0 < a →
      IsCompact {z : X | z ∈ closure S ∧
        a ≤ dist (z : UniformSpace.Completion X) E})
    {A B : Set X} (hA : IsCompact A) (hB : IsCompact B)
    (hgap : ∀ x ∈ A, ∀ y ∈ B,
      dist x y < dist (x : UniformSpace.Completion X) E +
        dist (y : UniformSpace.Completion X) E) :
    ∃ eps : ℝ, 0 < eps ∧ ∃ K : Set X, IsCompact K ∧
      ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ S,
        dist x z + dist z y ≤ dist x y + eps → z ∈ K := by
  by_cases hAne : A.Nonempty
  · by_cases hBne : B.Nonempty
    · let radial (x : X) : ℝ := dist (x : UniformSpace.Completion X) E
      let gap (q : X × X) : ℝ := radial q.1 + radial q.2 - dist q.1 q.2
      have hc : Continuous radial :=
        (UniformSpace.Completion.continuous_coe X).dist continuous_const
      have hgapCont : Continuous gap :=
        ((hc.comp continuous_fst).add (hc.comp continuous_snd)).sub
          (continuous_fst.dist continuous_snd)
      obtain ⟨q, hq, hmin⟩ := (hA.prod hB).exists_isMinOn
        (hAne.prod hBne) hgapCont.continuousOn
      have hqpos : 0 < gap q := sub_pos.mpr (hgap q.1 hq.1 q.2 hq.2)
      let eps : ℝ := gap q / 2
      let a : ℝ := gap q / 4
      have heps : 0 < eps := half_pos hqpos
      have ha : 0 < a := by dsimp only [a]; positivity
      let K : Set X := {z : X | z ∈ closure S ∧ a ≤ radial z}
      refine ⟨eps, heps, K, hcomp a ha, ?_⟩
      intro x hx y hy z hz hsegment
      refine ⟨subset_closure hz, ?_⟩
      have hxy : gap q ≤ gap (x, y) := hmin ⟨hx, hy⟩
      have hxz := dist_triangle (x : UniformSpace.Completion X)
        (z : UniformSpace.Completion X) E
      have hyz := dist_triangle (y : UniformSpace.Completion X)
        (z : UniformSpace.Completion X) E
      rw [UniformSpace.Completion.dist_eq] at hxz hyz
      rw [dist_comm y z] at hyz
      change radial x ≤ dist x z + radial z at hxz
      change radial y ≤ dist z y + radial z at hyz
      dsimp only [gap] at hxy
      dsimp only [eps] at hsegment
      dsimp only [a]
      linarith
    · refine ⟨1, zero_lt_one, ∅, isCompact_empty, ?_⟩
      intro x hx y hy
      exact (hBne ⟨y, hy⟩).elim
  · refine ⟨1, zero_lt_one, ∅, isCompact_empty, ?_⟩
    intro x hx
    exact (hAne ⟨x, hx⟩).elim

end DifferentialGeometry.Topology
