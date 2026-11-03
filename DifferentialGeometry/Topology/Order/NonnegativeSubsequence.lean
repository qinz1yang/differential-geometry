module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Sequences

@[expose] public section

set_option autoImplicit false

open Filter

namespace DifferentialGeometry.Topology

theorem exists_strictMono_extraction_tendsto_atTop_or_tendsto_nhds {f : ℕ → ℝ}
    (hf : ∀ i, 0 ≤ f i) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      (Tendsto (fun i => f (k i)) atTop atTop ∨
        ∃ c : ℝ, 0 ≤ c ∧ Tendsto (fun i => f (k i)) atTop (nhds c)) := by
  obtain ⟨y, k, hk, ht⟩ := CompactSpace.tendsto_subseq (fun i : ℕ => (f i : EReal))
  have hy : (0 : EReal) ≤ y := isClosed_Ici.mem_of_tendsto ht
    (Filter.Eventually.of_forall (fun i => by
      change (0 : EReal) ≤ (f (k i) : EReal)
      exact_mod_cast hf (k i)))
  refine ⟨k, hk, ?_⟩
  by_cases htop : y = ⊤
  · left
    subst y
    exact EReal.tendsto_coe_nhds_top_iff.mp ht
  · right
    have hbot : y ≠ ⊥ := by intro h; rw [h] at hy; norm_num at hy
    refine ⟨y.toReal, EReal.toReal_nonneg hy, ?_⟩
    simpa only [Function.comp_def, EReal.toReal_coe] using
      (EReal.tendsto_toReal htop hbot).comp ht

end DifferentialGeometry.Topology
