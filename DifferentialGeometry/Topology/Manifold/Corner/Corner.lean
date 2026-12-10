module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Tactic

public section

noncomputable section
open Set Filter Topology

namespace DifferentialGeometry.Topology.Manifold.Corner

theorem interior_union_setOf_le_eq
    {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    {l1 l2 : E →L[ℝ] ℝ}
    (hpos : ∃ v, 0 < l1 v ∧ 0 < l2 v) :
    interior ({x | l1 x ≤ 0} ∪ {x | l2 x ≤ 0}) =
      {x | l1 x < 0} ∪ {x | l2 x < 0} := by
  apply subset_antisymm
  · intro x hx
    by_contra hxout
    have hx1 : 0 ≤ l1 x := le_of_not_gt fun h => hxout (Or.inl h)
    have hx2 : 0 ≤ l2 x := le_of_not_gt fun h => hxout (Or.inr h)
    obtain ⟨v, hv1, hv2⟩ := hpos
    have hcont : Continuous fun t : ℝ => x + t • v := by fun_prop
    have hlim : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have h0 : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
        simpa using hcont.tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    have hmem : ({x | l1 x ≤ 0} ∪ {x | l2 x ≤ 0}) ∈ 𝓝 x :=
      mem_interior_iff_mem_nhds.mp hx
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • v ∉
        ({x | l1 x ≤ 0} ∪ {x | l2 x ≤ 0}) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      have ht1 : 0 < t * l1 v := mul_pos ht0 hv1
      have ht2 : 0 < t * l2 v := mul_pos ht0 hv2
      have h1t : l1 (x + t • v) = l1 x + t * l1 v := by simp
      have h2t : l2 (x + t • v) = l2 x + t * l2 v := by simp
      simp only [mem_union, mem_ofPred_eq, not_or]
      constructor
      · rw [h1t]
        nlinarith
      · rw [h2t]
        nlinarith
    obtain ⟨t, htA, htB⟩ := (hlim.eventually hmem).and hev |>.exists
    exact htB htA
  · intro x hx
    apply interior_maximal ?_ ?_ hx
    · intro y hy
      rcases hy with hy | hy
      · exact Or.inl (show l1 y ≤ 0 from le_of_lt hy)
      · exact Or.inr (show l2 y ≤ 0 from le_of_lt hy)
    · exact (isOpen_lt l1.continuous continuous_const).union
        (isOpen_lt l2.continuous continuous_const)

end DifferentialGeometry.Topology.Manifold.Corner
