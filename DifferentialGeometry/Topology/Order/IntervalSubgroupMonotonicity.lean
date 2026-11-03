module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem monotone_of_local_right_eq_of_local_left_le {G : Type*} [Group G] {a b : ℝ}
    (hab : a ≤ b) {K : ℝ → Subgroup G}
    (hleft : ∀ x ∈ Ioc a b, ∃ ε > 0, ∀ y ∈ Icc a b, |y - x| < ε → K y ≤ K x)
    (hright : ∀ x ∈ Icc a b, ∃ ε > 0, ∀ y ∈ Icc a b, x ≤ y → y < x + ε → K y = K x) :
    K a ≤ K b := by
  let S : Set ℝ := {x | K a ≤ K x}
  have hSclosed : IsClosed (S ∩ Icc a b) := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have hxI : x ∈ Icc a b := closure_minimal inter_subset_right isClosed_Icc hx
    rcases eq_or_lt_of_le hxI.1 with rfl | hxa
    · exact ⟨show K a ≤ K a from le_rfl, hxI⟩
    · obtain ⟨ε, hε, hle⟩ := hleft x ⟨hxa, hxI.2⟩
      obtain ⟨y, hyS, hxy⟩ := Metric.mem_closure_iff.mp hx ε hε
      have hdist : |y - x| < ε := by
        rw [abs_sub_comm]
        simpa only [Real.dist_eq] using hxy
      exact ⟨hyS.1.trans (hle y hyS.2 hdist), hxI⟩
  have haS : a ∈ S := show K a ≤ K a from le_rfl
  have hright_nhds : ∀ x ∈ S ∩ Ico a b, S ∈ 𝓝[>] x := by
    intro x hx
    obtain ⟨ε, hε, heq⟩ := hright x ⟨hx.2.1, hx.2.2.le⟩
    let δ := min ε (b - x)
    have hδ : 0 < δ := lt_min hε (sub_pos.mpr hx.2.2)
    refine mem_of_superset (Ioo_mem_nhdsGT (show x < x + δ by linarith)) ?_
    intro y hy
    have hyI : y ∈ Icc a b :=
      ⟨hx.2.1.trans hy.1.le, by linarith [hy.2, min_le_right ε (b - x)]⟩
    have hy_eq : K y = K x :=
      heq y hyI hy.1.le (by linarith [hy.2, min_le_left ε (b - x)])
    change K a ≤ K y
    rw [hy_eq]
    exact hx.1
  exact hSclosed.Icc_subset_of_forall_mem_nhdsWithin haS hright_nhds ⟨hab, le_rfl⟩

end DifferentialGeometry.Topology
