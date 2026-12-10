module

public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic

public section

noncomputable section

namespace DifferentialGeometry.Topology.Algebra.Group

variable {G G' : Type*} [Group G] [Group G']

theorem isVirtuallyCyclic_of_finite_ker_of_isCyclic_range (f : G →* G')
    [Finite f.ker] [IsCyclic f.range] : Group.IsVirtuallyCyclic G := by
  obtain ⟨b, hb⟩ := IsCyclic.exists_generator (α := f.range)
  obtain ⟨a, ha⟩ := b.property
  let C := Subgroup.zpowers a
  have hsurj : Function.Surjective (fun k : f.ker => (QuotientGroup.mk (k : G) : G ⧸ C)) := by
    intro q
    induction q using Quotient.inductionOn with
    | h g =>
      obtain ⟨j, hj⟩ := hb (f.rangeRestrict g)
      have hj' : f (a ^ j) = f g := by
        rw [map_zpow, ha]
        exact congrArg Subtype.val hj
      let k : f.ker := ⟨g * (a ^ j)⁻¹, by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hj', mul_inv_cancel]⟩
      refine ⟨k, QuotientGroup.eq.mpr ?_⟩
      change (g * (a ^ j)⁻¹)⁻¹ * g ∈ C
      simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] using
        (Subgroup.zpowers a).zpow_mem (Subgroup.mem_zpowers a) j
  let : Finite (G ⧸ C) := Finite.of_surjective _ hsurj
  exact ⟨C, inferInstance, Subgroup.finiteIndex_of_finite_quotient⟩

end DifferentialGeometry.Topology.Algebra.Group
