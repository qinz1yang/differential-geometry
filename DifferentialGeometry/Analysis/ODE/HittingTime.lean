module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Monotone

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter

namespace DifferentialGeometry.Analysis

theorem hitTime_spec_of_continuous {X : Type*} [TopologicalSpace X] {Φ : ℝ → X → X}
    {g : X → ℝ} {x : X} {t : ℝ} (hcont : Continuous fun s : ℝ => g (Φ s x))
    (hx : t ≤ g x) (h0 : Φ 0 x = x) (hreach : ∃ s, 0 ≤ s ∧ g (Φ s x) ≤ t) :
    let T := sInf {s | 0 ≤ s ∧ g (Φ s x) ≤ t}
    0 ≤ T ∧ g (Φ T x) = t ∧ ∀ s, 0 ≤ s → s < T → t < g (Φ s x) := by
  set S : Set ℝ := {s : ℝ | 0 ≤ s ∧ g (Φ s x) ≤ t} with hS
  have hSne : S.Nonempty := hreach
  have hSbdd : BddBelow S := ⟨0, fun s hs => hs.1⟩
  have hSclosed : IsClosed S :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_le hcont continuous_const)
  have hmem : sInf S ∈ S := hSclosed.csInf_mem hSne hSbdd
  have hlow : ∀ s, 0 ≤ s → s < sInf S → t < g (Φ s x) := by
    intro s hs0 hsh
    by_contra hcon
    have hsS : s ∈ S := ⟨hs0, not_lt.1 hcon⟩
    have := csInf_le hSbdd hsS
    linarith
  refine ⟨hmem.1, ?_, hlow⟩
  have hivt := intermediate_value_Icc' hmem.1 hcont.continuousOn
  have ht0 : g (Φ 0 x) = g x := by rw [h0]
  obtain ⟨c, hc, hct⟩ := hivt ⟨hmem.2, ht0 ▸ hx⟩
  have hcS : c ∈ S := ⟨hc.1, hct.le⟩
  have hle := csInf_le hSbdd hcS
  have hceq : c = sInf S := le_antisymm hc.2 hle
  rw [hceq] at hct
  exact hct

end DifferentialGeometry.Analysis
