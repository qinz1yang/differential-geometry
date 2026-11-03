module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem exists_uniform_le_mul_of_continuous_pos_on_compact
    {J K : Type*} [TopologicalSpace J] [TopologicalSpace K]
    {C : Set (J × K)} (hC : IsCompact C) (f g : J → K → ℝ)
    (hf : ContinuousOn (Function.uncurry f) C)
    (hg : ContinuousOn (Function.uncurry g) C)
    (hfpos : ∀ p ∈ C, 0 < f p.1 p.2)
    (hgpos : ∀ p ∈ C, 0 < g p.1 p.2) :
    ∃ C' : ℝ, 1 ≤ C' ∧ ∀ p ∈ C,
      f p.1 p.2 ≤ C' * g p.1 p.2 ∧ g p.1 p.2 ≤ C' * f p.1 p.2 := by
  classical
  by_cases hCne : C.Nonempty
  · let r : J × K → ℝ := fun p => f p.1 p.2 / g p.1 p.2
    let s : J × K → ℝ := fun p => g p.1 p.2 / f p.1 p.2
    have hr : ContinuousOn r C :=
      hf.div hg (fun p hp => ne_of_gt (hgpos p hp))
    have hs : ContinuousOn s C :=
      hg.div hf (fun p hp => ne_of_gt (hfpos p hp))
    obtain ⟨p, hp, hpmax⟩ := hC.exists_isMaxOn hCne hr
    obtain ⟨q, hq, hqmax⟩ := hC.exists_isMaxOn hCne hs
    refine ⟨max 1 (max (r p) (s q)), le_max_left _ _, ?_⟩
    intro x hx
    have hrx : r x ≤ max 1 (max (r p) (s q)) :=
      (hpmax hx).trans
        ((le_max_left (r p) (s q)).trans (le_max_right 1 (max (r p) (s q))))
    have hsx : s x ≤ max 1 (max (r p) (s q)) :=
      (hqmax hx).trans
        ((le_max_right (r p) (s q)).trans (le_max_right 1 (max (r p) (s q))))
    constructor
    · exact (div_le_iff₀ (hgpos x hx)).mp hrx
    · exact (div_le_iff₀ (hfpos x hx)).mp hsx
  · refine ⟨1, le_rfl, ?_⟩
    intro x hx
    exact (hCne ⟨x, hx⟩).elim

end DifferentialGeometry.Topology
