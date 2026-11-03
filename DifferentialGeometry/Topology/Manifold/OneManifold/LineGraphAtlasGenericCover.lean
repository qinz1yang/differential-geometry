module

public import DifferentialGeometry.Topology.Manifold.OneManifold.GraphAtlasGenericEndpoints

@[expose] public section

set_option autoImplicit false

open Set Function Filter Topology

namespace DifferentialGeometry.Topology

theorem lineGraphAtlas_cover_generic :
    ∃ (n : ℕ) (c : Fin n → Unit) (a b : Fin n → ℝ), 0 < n ∧
      lineGraphAtlas.GenericEndpoints c a b ∧
      (∀ r, a r ∉ ({0, 1} : Set ℝ) ∧ b r ∉ ({0, 1} : Set ℝ)) ∧
      Icc (0 : ℝ) 1 ⊆ Subtype.val '' interior (Subtype.val ⁻¹'
        (⋃ r, lineGraphAtlas.param (c r) '' Icc (a r) (b r)) : Set (univ : Set ℝ)) := by
  obtain ⟨n, c, a, b, hab, hgen, -, -, hK, -⟩ := lineGraphAtlas.exists_cover_union_generic
    (Kset := Icc 0 1) (Fset := {0, 1}) (Dset := univ) isCompact_Icc (subset_univ _)
    ((finite_singleton 1).insert 0)
    (fun x _ => subset_closure (mem_image_interior_preimage_val_iff.mpr
      ⟨mem_univ x, univ, isOpen_univ, mem_univ x, fun _ _ => mem_univ _⟩))
    (fun x hx => (hx.2 (mem_image_interior_preimage_val_iff.mpr
      ⟨mem_univ x, univ, isOpen_univ, mem_univ x, fun _ _ => mem_univ _⟩)).elim)
  refine ⟨n, c, a, b, Nat.pos_of_ne_zero fun h0 => ?_, hgen,
    fun r => ⟨(hab r).2.2.1, (hab r).2.2.2⟩, hK⟩
  subst h0
  obtain ⟨y, hy, -⟩ := hK (left_mem_Icc.mpr zero_le_one)
  simpa using interior_subset hy

end DifferentialGeometry.Topology
