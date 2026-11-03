module

public import DifferentialGeometry.Topology.Manifold.OneManifold.GraphAtlas

@[expose] public section

set_option autoImplicit false

open Set Function Filter Topology

namespace DifferentialGeometry.Topology

theorem lineGraphAtlas_cover :
    ∃ (n : ℕ) (c : Fin n → Unit) (a b : Fin n → ℝ), 0 < n ∧ (∀ r, a r < b r) ∧
      Icc (0 : ℝ) 1 ⊆ Subtype.val '' interior (Subtype.val ⁻¹'
        (⋃ r, lineGraphAtlas.param (c r) '' Icc (a r) (b r)) : Set (univ : Set ℝ)) := by
  obtain ⟨n, c, a, b, hab, -, -, hK, -⟩ := lineGraphAtlas.exists_cover_union
    (Kset := Icc 0 1) (Fset := ∅) (Dset := univ) isCompact_Icc (subset_univ _) finite_empty
    (fun x _ => subset_closure (mem_image_interior_preimage_val_iff.mpr
      ⟨mem_univ x, univ, isOpen_univ, mem_univ x, fun _ _ => mem_univ _⟩))
    (fun x hx => (hx.2 (mem_image_interior_preimage_val_iff.mpr
      ⟨mem_univ x, univ, isOpen_univ, mem_univ x, fun _ _ => mem_univ _⟩)).elim)
  refine ⟨n, c, a, b, ?_, fun r => (hab r).1, hK⟩
  obtain ⟨y, hy, -⟩ := hK (left_mem_Icc.mpr zero_le_one)
  have hy' : Subtype.val y ∈ ⋃ r, lineGraphAtlas.param (c r) '' Icc (a r) (b r) :=
    Set.mem_preimage.mp (interior_subset hy)
  obtain ⟨r, -⟩ := Set.mem_iUnion.mp hy'
  exact Nat.lt_of_le_of_lt (Nat.zero_le r.val) r.isLt

end DifferentialGeometry.Topology
