module

public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem frontier_sublevel_eq_level_of_frequently_gt {X : Type*} [TopologicalSpace X]
    (f : X → ℝ) (hf : Continuous f) (c : ℝ)
    (h : ∀ x, f x = c → ∃ᶠ y in 𝓝 x, c < f y) :
    frontier {x | f x ≤ c} = {x | f x = c} := by
  ext x
  constructor
  · intro hx
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : x ∈ interior {x | f x ≤ c} := by
        rw [mem_interior]
        exact ⟨{y | f y < c}, fun y hy => by
            change f y ≤ c
            exact le_of_lt hy, isOpen_lt hf continuous_const, hlt⟩
      exact hx.2 hmem
    · have hnot : x ∉ closure {x | f x ≤ c} := by
        intro hcl
        rcases mem_closure_iff.mp hcl {y | c < f y}
          (isOpen_lt continuous_const hf) hgt with ⟨y, hyU, hyS⟩
        exact (not_le_of_gt hyU) (by
          change f y ≤ c at hyS
          exact hyS)
      exact hnot hx.1
  · intro hx
    refine ⟨subset_closure (le_of_eq hx), ?_⟩
    intro hxint
    have hev : ∀ᶠ y in 𝓝 x, f y ≤ c :=
      eventually_of_mem (isOpen_interior.mem_nhds hxint) (fun y hy => by
        have hy' : y ∈ {x | f x ≤ c} := interior_subset hy
        change f y ≤ c at hy'
        exact hy')
    rcases ((h x hx).and_eventually hev).exists with ⟨y, hygt, hyle⟩
    exact (not_le_of_gt hygt) hyle

theorem sublevel_eq_univ_of_lt {X : Type*} {η : X → ℝ} {c : ℝ}
    (hη : ∀ y, η y < c) {ρ : ℝ} (hρ : c ≤ ρ) : {y | η y ≤ ρ} = univ :=
  eq_univ_of_forall fun y => ((hη y).le.trans hρ)

end DifferentialGeometry.Topology
