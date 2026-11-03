module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Topology

theorem bddAbove_on_compact_of_locally_bddAbove {E : Type*} [TopologicalSpace E] {f : E → ℝ}
    (hloc : ∀ x, ∃ B : ℝ, ∀ᶠ y in 𝓝 x, f y < B) {K : Set E} (hK : IsCompact K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y ∈ K, f y ≤ A := by
  classical
  choose B hB using hloc
  let U : E → Set E := fun x => {y | f y < B x}
  obtain ⟨s, -, hcover⟩ := hK.elim_nhds_subcover U fun x _ => hB x
  refine ⟨∑ x ∈ s, max 0 (B x), Finset.sum_nonneg fun x _ => le_max_left 0 (B x), ?_⟩
  intro y hy
  obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.1 (hcover hy)
  exact (hyx.le.trans (le_max_right 0 (B x))).trans
    (Finset.single_le_sum (fun x _ => le_max_left 0 (B x)) hxs)

theorem exists_bound_of_forall_local {X E : Type*} [TopologicalSpace X]
    [SeminormedAddCommGroup E] {K : Set X} (hK : IsCompact K) {f : X → E}
    (h : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∃ C : ℝ, ∀ y ∈ U ∩ K, ‖f y‖ ≤ C) :
    ∃ C : ℝ, ∀ y ∈ K, ‖f y‖ ≤ C := by
  classical
  choose! U hU C hC using h
  obtain ⟨s, hs, hcover⟩ := hK.elim_nhds_subcover U hU
  refine ⟨∑ x ∈ s, |C x|, fun y hy => ?_⟩
  obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.1 (hcover hy)
  exact (hC x (hs x hxs) y ⟨hyx, hy⟩).trans
    ((le_abs_self _).trans (Finset.single_le_sum (fun x _ => abs_nonneg (C x)) hxs))

end DifferentialGeometry.Topology
