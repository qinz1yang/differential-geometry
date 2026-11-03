module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Sequences

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Topology

open Filter

theorem upperSemicontinuousAt_iff_forall_seq_lt {X : Type*} [TopologicalSpace X]
    [FrechetUrysohnSpace X] {f : X → Real} {x : X} :
    UpperSemicontinuousAt f x ↔
      ∀ q : Nat → X, Tendsto q atTop (nhds x) → ∀ A, f x < A → ∀ᶠ n in atTop, f (q n) < A := by
  constructor
  · intro hf q hq A hA
    exact hq.eventually ((upperSemicontinuousAt_iff.1 hf) A hA)
  · intro hseq
    rw [upperSemicontinuousAt_iff]
    intro A hA
    by_contra hev
    have hfreq : ∃ᶠ z in nhds x, A ≤ f z := by
      simpa only [not_lt] using not_eventually.mp hev
    have hxcl : x ∈ closure {z | A ≤ f z} := mem_closure_iff_frequently.mpr hfreq
    obtain ⟨q, hqmem, hq⟩ := mem_closure_iff_seq_limit.mp hxcl
    obtain ⟨n, hnmem, hnlt⟩ :=
      ((Frequently.of_forall hqmem).and_eventually (hseq q hq A hA)).exists
    exact (not_lt_of_ge hnmem) hnlt

theorem lowerSemicontinuousAt_iff_forall_liminf_le {X : Type*} [TopologicalSpace X]
    [FrechetUrysohnSpace X] {f : X → ENNReal} {x : X} :
    LowerSemicontinuousAt f x ↔
      ∀ q : Nat → X, Tendsto q atTop (nhds x) →
        f x ≤ liminf (fun n => f (q n)) atTop := by
  constructor
  · intro hf q hq
    refine (le_liminf_iff).2 ?_
    intro a ha
    exact hq.eventually ((lowerSemicontinuousAt_iff.1 hf) a ha)
  · intro hseq
    rw [lowerSemicontinuousAt_iff]
    intro a ha
    by_contra hev
    have hfreq : ∃ᶠ z in nhds x, f z ≤ a := by
      simpa only [not_lt] using not_eventually.mp hev
    have hxcl : x ∈ closure {z | f z ≤ a} := mem_closure_iff_frequently.mpr hfreq
    obtain ⟨q, hqmem, hq⟩ := mem_closure_iff_seq_limit.mp hxcl
    have hlim : f x ≤ liminf (fun n => f (q n)) atTop := hseq q hq
    have hlimle : liminf (fun n => f (q n)) atTop ≤ a :=
      liminf_le_of_frequently_le' (Frequently.of_forall hqmem)
    exact (not_lt_of_ge (hlim.trans hlimle)) ha

end DifferentialGeometry.Topology
