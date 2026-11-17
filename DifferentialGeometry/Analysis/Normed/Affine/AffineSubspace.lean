module

public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Tactic

@[expose] public section

open Filter Topology Set

namespace AffineSubspace

theorem interior_eq_empty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : AffineSubspace ℝ E} (hs : s ≠ ⊤) : interior (s : Set E) = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hxs : x ∈ s := interior_subset hx
  have hcont : ContinuousAt (fun v : E => v + x) (0 : E) := by fun_prop
  have hpre : (fun v : E => v + x) ⁻¹' (s : Set E) ∈ 𝓝 (0 : E) :=
    hcont.preimage_mem_nhds
      (by simpa only [zero_add] using mem_interior_iff_mem_nhds.mp hx)
  have hdir : (s.direction : Set E) ∈ 𝓝 (0 : E) := by
    apply Filter.mem_of_superset hpre
    intro v hv
    change v ∈ s.direction
    have hmem := AffineSubspace.vsub_mem_direction hv hxs
    simpa only [vsub_eq_sub, add_sub_cancel_right] using hmem
  exact hs ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x, hxs⟩).mp
    (s.direction.eq_top_of_nonempty_interior' ⟨0, mem_interior_iff_mem_nhds.mpr hdir⟩))

theorem image_add_range_eq_affineSubspace {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (x : F) :
    (fun v => x + T v) '' (univ : Set E) =
      (AffineSubspace.mk' x (LinearMap.range (T : E →ₗ[ℝ] F)) : Set F) := by
  ext y
  simp only [mem_image, mem_univ, true_and, SetLike.mem_coe, AffineSubspace.mem_mk',
    vsub_eq_sub, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v, by abel⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, by rw [hv]; abel⟩

end AffineSubspace
