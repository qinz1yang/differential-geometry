module

public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

@[expose] public section

open Set Filter

theorem tendsto_atTop_of_isCompact_sublevel
    {X L : Type*} [TopologicalSpace X] [LinearOrder L] {f : X → L}
    (hcompact : ∀ b : L, IsCompact {x | f x ≤ b}) :
    Tendsto f (cocompact X) atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [(hcompact b).compl_mem_cocompact] with x hx
  exact le_of_not_ge hx

namespace DifferentialGeometry.Topology

theorem eventually_disjoint_of_isCompact_of_tendsto_atTop
    {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {K : Set X} (hK : IsCompact K) {A : ℕ → Set X} {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) (hA : ∀ n x, x ∈ A n → c n ≤ f x) :
    ∀ᶠ n in atTop, Disjoint K (A n) := by
  obtain ⟨B, hB⟩ := hK.bddAbove_image hf.continuousOn
  filter_upwards [hc.eventually_ge_atTop (B + 1)] with n hn
  rw [disjoint_left]
  intro x hxK hxA
  have hfx : f x ≤ B := hB ⟨x, hxK, rfl⟩
  have hle : c n ≤ f x := hA n x hxA
  exact (not_lt_of_ge hn) (lt_of_le_of_lt (le_trans hle hfx) (lt_add_one B))

end DifferentialGeometry.Topology
