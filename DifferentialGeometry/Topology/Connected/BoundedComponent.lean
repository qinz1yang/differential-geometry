module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

open Set Bornology

namespace DifferentialGeometry.Topology

private theorem isBounded_image_homeomorph_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (F : E ≃ₜ E) {s : Set E} :
    IsBounded (F '' s) ↔ IsBounded s := by
  constructor
  · intro h
    have hc : IsCompact (F.symm '' closure (F '' s)) := h.isCompact_closure.image F.symm.continuous
    refine hc.isBounded.subset ?_
    intro x hx
    exact ⟨F x, subset_closure (mem_image_of_mem F hx), F.symm_apply_apply x⟩
  · intro h
    have hc : IsCompact (F '' closure s) := h.isCompact_closure.image F.continuous
    exact hc.isBounded.subset (image_mono subset_closure)

theorem image_boundedComponent_eq_of_homeomorph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (F : E ≃ₜ E) (C : Set E) :
    F '' {x | x ∉ C ∧ Bornology.IsBounded (connectedComponentIn Cᶜ x)} =
      {y | y ∉ F '' C ∧ Bornology.IsBounded (connectedComponentIn (F '' C)ᶜ y)} := by
  ext y
  constructor
  · rintro ⟨x, ⟨hxC, hxb⟩, rfl⟩
    refine ⟨fun h => hxC (F.injective.mem_set_image.mp h), ?_⟩
    have he := F.image_connectedComponentIn (show x ∈ Cᶜ from hxC)
    rw [F.image_compl] at he
    rw [← he]
    exact (isBounded_image_homeomorph_iff F).mpr hxb
  · rintro ⟨hy, hyb⟩
    have hy' : F.symm y ∉ C := fun h => hy (by simpa using mem_image_of_mem F h)
    refine ⟨F.symm y, ⟨hy', ?_⟩, F.apply_symm_apply y⟩
    have himg : F.symm '' (F '' C)ᶜ = Cᶜ := by
      rw [F.symm.image_compl]
      ext z
      constructor
      · intro hz hC
        exact hz ⟨F z, ⟨z, hC, rfl⟩, F.symm_apply_apply z⟩
      · rintro hz ⟨w, ⟨v, hv, rfl⟩, hwz⟩
        have hzC : z ∈ C := by
          rw [← hwz]
          simpa using hv
        exact hz hzC
    have he := F.symm.image_connectedComponentIn (show y ∈ (F '' C)ᶜ from hy)
    rw [himg] at he
    have hb' : IsBounded (F.symm '' connectedComponentIn (F '' C)ᶜ y) :=
      (isBounded_image_homeomorph_iff F.symm).mpr hyb
    rwa [he] at hb'

end DifferentialGeometry.Topology
