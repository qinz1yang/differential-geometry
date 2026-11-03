module

public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace DifferentialGeometry

open Filter
open scoped Topology

theorem eventually_forall_lt_of_tendsto_atTop_of_tendsto_zero
    {ι α : Type*} {l : Filter ι} {N : ι → ℕ} {ε : ι → ℝ}
    {P : ι → α → Prop} {f : ι → α → ℕ → ℝ}
    (hN : Tendsto N l atTop) (hε : Tendsto ε l (𝓝 0))
    (h : ∀ i (a : α), P i a → ∀ k ≤ N i, f i a k < ε i) :
    ∀ p : ℕ, ∀ e : ℝ, 0 < e →
      ∀ᶠ i in l, ∀ (a : α), P i a → ∀ k ≤ p, f i a k < e := by
  intro p e he
  filter_upwards [hN.eventually_ge_atTop p, hε.eventually (gt_mem_nhds he)] with i hi hεi
  exact fun a ha k hk => (h i a ha k (hk.trans hi)).trans hεi

end DifferentialGeometry
