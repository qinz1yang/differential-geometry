module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.Prod

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology.Algebra.Group

theorem closure_image_eq_top_of_surjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (s : Set G)
    (hs : Subgroup.closure s = ⊤) : Subgroup.closure (f '' s) = ⊤ := by
  rw [← MonoidHom.map_closure, hs, Subgroup.map_top_of_surjective f hf]

theorem closure_range_prod_of_closure_range_of_zpowers_eq_top {G H : Type*} [Group G] [Group H]
    {n : ℕ} (x : Fin n → G) (z : H) (hx : Subgroup.closure (Set.range x) = ⊤)
    (hz : ∀ a : H, ∃ m : ℤ, z ^ m = a) :
    Subgroup.closure (Set.range (fun j => (x j, 1)) ∪ {(1, z)}) = ⊤ := by
  let K := Subgroup.closure (Set.range (fun j => (x j, (1 : H))) ∪ {(1, z)})
  apply (Subgroup.eq_top_iff' _).mpr
  intro a
  have hle : Subgroup.closure (Set.range x) ≤ K.comap (MonoidHom.inl G H) := by
    apply (Subgroup.closure_le _).mpr
    rintro b ⟨j, rfl⟩
    exact Subgroup.subset_closure (Or.inl ⟨j, rfl⟩)
  have hl : (a.1, (1 : H)) ∈ K := hle (hx.symm ▸ Subgroup.mem_top a.1)
  obtain ⟨m, hm⟩ := hz a.2
  have hr : ((1 : G), a.2) ∈ K := by
    have h := K.zpow_mem (Subgroup.subset_closure (Or.inr rfl)) m
    change ((1 : G) ^ m, z ^ m) ∈ K at h
    simpa only [one_zpow, hm] using h
  have h := K.mul_mem hl hr
  simpa only [Prod.mk_mul_mk, mul_one, one_mul, Prod.mk.eta] using h

end DifferentialGeometry.Topology.Algebra.Group
