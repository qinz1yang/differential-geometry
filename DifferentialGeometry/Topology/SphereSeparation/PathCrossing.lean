module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Path
public import DifferentialGeometry.Topology.SphereSeparation.TwoSidedSeparation
public import DifferentialGeometry.Topology.Connected.PathCrossing

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.SphereSeparation.TwoSidedSeparation

variable {X : Type*} [TopologicalSpace X] {S : Set X}

theorem exists_mem_Ioo_of_continuousOn (d : TwoSidedSeparation S)
    {a b : ℝ} {gamma : ℝ → X} (hab : a ≤ b)
    (hgamma : ContinuousOn gamma (Icc a b))
    (ha : gamma a ∈ d.negativeSide) (hb : gamma b ∈ d.positiveSide) :
    ∃ t ∈ Ioo a b, gamma t ∈ S :=
  DifferentialGeometry.Topology.exists_mem_Ioo_of_isOpen_union_compl
    d.isOpen_negativeSide d.isOpen_positiveSide d.disjoint.symm
    (by rw [union_comm]; exact d.union_eq_compl) hab hgamma ha hb

theorem exists_mem_Ioo_of_path (d : TwoSidedSeparation S) {x y : X}
    (gamma : Path x y) (hx : x ∈ d.negativeSide) (hy : y ∈ d.positiveSide) :
    ∃ t : Set.Icc (0 : ℝ) 1, (t : ℝ) ∈ Ioo 0 1 ∧ gamma t ∈ S := by
  obtain ⟨t, ht, hS⟩ := d.exists_mem_Ioo_of_continuousOn (gamma := gamma.extend)
    zero_le_one gamma.continuous_extend.continuousOn
    (by simpa only [gamma.extend_zero] using hx)
    (by simpa only [gamma.extend_one] using hy)
  refine ⟨⟨t, ht.1.le, ht.2.le⟩, ht, ?_⟩
  exact (gamma.extend_extends' ⟨t, ht.1.le, ht.2.le⟩) ▸ hS

end DifferentialGeometry.Topology.SphereSeparation.TwoSidedSeparation
