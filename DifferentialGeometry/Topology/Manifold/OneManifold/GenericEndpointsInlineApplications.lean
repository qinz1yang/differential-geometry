import DifferentialGeometry.Topology.Manifold.OneManifold.GenericEndpointsInline
import DifferentialGeometry.Topology.Manifold.OneManifold.GraphAtlasCoverGenericBCFApplications
import DifferentialGeometry.Topology.Manifold.OneManifold.CompactOneManifoldChoiceBCF

set_option autoImplicit false

open Set Function Filter Topology
open scoped ContDiff

noncomputable section

namespace DifferentialGeometry.Topology


theorem lineGraphAtlas_cover_generic_inline_SCL :
    ∃ (n : ℕ) (c : Fin n → Unit) (a b : Fin n → ℝ), 0 < n ∧ (∀ r, a r < b r) ∧
      (∀ r, lineGraphAtlas_BCF.param (c r) (a r) ≠ lineGraphAtlas_BCF.param (c r) (b r)) ∧
      (∀ r s, r ≠ s → ∀ p ∈ ({lineGraphAtlas_BCF.param (c r) (a r),
          lineGraphAtlas_BCF.param (c r) (b r)} : Set ℝ),
        p ∉ ({lineGraphAtlas_BCF.param (c s) (a s),
          lineGraphAtlas_BCF.param (c s) (b s)} : Set ℝ)) ∧
      (∀ r, a r ∉ ({0, 1} : Set ℝ) ∧ b r ∉ ({0, 1} : Set ℝ)) ∧
      Icc (0 : ℝ) 1 ⊆ Subtype.val '' interior (Subtype.val ⁻¹'
        (⋃ r, lineGraphAtlas_BCF.param (c r) '' Icc (a r) (b r)) : Set (univ : Set ℝ)) := by
  obtain ⟨n, c, a, b, hab, hdist, hdisj, -, -, hK, -⟩ :=
    lineGraphAtlas_BCF.exists_cover_union_generic_inline_SCL
    (Kset := Icc 0 1) (Fset := {0, 1}) (Dset := univ) isCompact_Icc (subset_univ _)
    ((finite_singleton 1).insert 0)
    (fun x _ => subset_closure (mem_image_interior_preimage_val_iff.mpr
      ⟨mem_univ x, univ, isOpen_univ, mem_univ x, fun _ _ => mem_univ _⟩))
    (fun x hx => (hx.2 (mem_image_interior_preimage_val_iff.mpr
      ⟨mem_univ x, univ, isOpen_univ, mem_univ x, fun _ _ => mem_univ _⟩)).elim)
  refine ⟨n, c, a, b, Nat.pos_of_ne_zero fun h0 => ?_, fun r => (hab r).1, hdist, hdisj,
    fun r => ⟨(hab r).2.2.1, (hab r).2.2.2⟩, hK⟩
  subst h0
  obtain ⟨y, hy, -⟩ := hK (left_mem_Icc.mpr zero_le_one)
  simpa using interior_subset hy


theorem lineGraphAtlas_halfChart_inline_SCL :
    ∃ (n : ℕ) (c : Fin n → Unit) (a b : Fin n → ℝ), 0 < n ∧
      ∀ y ∈ ⋃ r, lineGraphAtlas_BCF.param (c r) '' Icc (a r) (b r),
        ∃ d : HalfChart_BCF (univ : Set ℝ)
          (⋃ r, lineGraphAtlas_BCF.param (c r) '' Icc (a r) (b r)), y ∈ d.O := by
  obtain ⟨n, c, a, b, hn, hlt, hdist, hdisj, -⟩ := lineGraphAtlas_cover_generic_inline_SCL
  exact ⟨n, c, a, b, hn, fun y hy => lineGraphAtlas_BCF.exists_halfChart_of_cover_inline_SCL
    (fun r => ⟨hlt r, fun _ _ => mem_univ _⟩) hdist hdisj hy⟩

end DifferentialGeometry.Topology
