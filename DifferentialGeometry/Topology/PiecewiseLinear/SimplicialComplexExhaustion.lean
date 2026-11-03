module

public import Mathlib.Topology.Compactness.LocallyFinite
public import DifferentialGeometry.Topology.PiecewiseLinear.GeneratedSubcomplex

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_finite_subcomplex_superset_of_isCompact
    {K : Geometry.SimplicialComplex ℝ E}
    (hK : LocallyFinite (fun s : K.faces =>
      (Subtype.val : K.space → E) ⁻¹' convexHull ℝ ((s : Finset E) : Set E)))
    {C : Set E} (hC : IsCompact C) (hCK : C ⊆ K.space) :
    ∃ L : Geometry.SimplicialComplex ℝ E,
      L.faces.Finite ∧ L.faces ⊆ K.faces ∧ C ⊆ L.space := by
  let C' : Set K.space := (Subtype.val : K.space → E) ⁻¹' C
  have hC' : IsCompact C' := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.mpr hCK]
    exact hC
  let A : Set (Finset E) := Subtype.val ''
    {s : K.faces | ((Subtype.val : K.space → E) ⁻¹'
      convexHull ℝ (s.1 : Set E) ∩ C').Nonempty}
  have hA : A.Finite := (hK.finite_nonempty_inter_compact hC').image Subtype.val
  refine ⟨subcomplexGeneratedBy K A, ?_,
    subcomplexGeneratedBy_faces_subset K A, ?_⟩
  · apply (hA.biUnion fun s _ => s.powerset.finite_toSet).subset
    rintro s ⟨t, ht, hst, -⟩
    exact mem_biUnion ht.2 (Finset.mem_powerset.mpr hst)
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := K.mem_space_iff.mp (hCK hx)
    apply (subcomplexGeneratedBy K A).convexHull_subset_space _ hxs
    exact ⟨s, ⟨hs, ⟨⟨s, hs⟩, ⟨⟨x, hCK hx⟩, hxs, hx⟩, rfl⟩⟩,
      Finset.Subset.rfl, K.nonempty_of_mem_faces hs⟩

end DifferentialGeometry.Topology.PiecewiseLinear
