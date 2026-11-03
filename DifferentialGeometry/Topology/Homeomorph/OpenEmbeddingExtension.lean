module

public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Maps.Basic

@[expose] public section

set_option autoImplicit false

open Set Function Topology

noncomputable section

namespace DifferentialGeometry.Topology.Homeomorph

private theorem extend_eq_self_of_notMem_range {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {ι : X → Y} {e : X → X} {y : Y} (hy : y ∉ range ι) :
    Function.extend ι (ι ∘ e) id y = y := by
  rw [Function.extend_apply' _ _ _ (by simpa using hy)]
  rfl

private theorem extend_eq_self_of_notMem_image {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {ι : X → Y} (hι : Function.Injective ι) {C : Set X}
    {e : X → X} (hsupp : ∀ x, x ∉ C → e x = x) {y : Y} (hy : y ∉ ι '' C) :
    Function.extend ι (ι ∘ e) id y = y := by
  by_cases hr : y ∈ range ι
  · obtain ⟨x, rfl⟩ := hr
    rw [hι.extend_apply, Function.comp_apply, hsupp x (fun hx => hy ⟨x, hx, rfl⟩)]
  · exact extend_eq_self_of_notMem_range hr

theorem continuous_extend_of_isOpenEmbedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {ι : X → Y} (hι : IsOpenEmbedding ι)
    {C : Set X} (hC : IsCompact C) {e : X → X} (he : Continuous e)
    (hsupp : ∀ x, x ∉ C → e x = x) :
    Continuous (Function.extend ι (ι ∘ e) id) := by
  have hCι : IsClosed (ι '' C) := (hC.image hι.continuous).isClosed
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ range ι
  · obtain ⟨x, rfl⟩ := hy
    rw [← hι.continuousAt_iff]
    have hcomp : Function.extend ι (ι ∘ e) id ∘ ι = ι ∘ e := by
      funext x
      exact hι.injective.extend_apply (ι ∘ e) id x
    rw [hcomp]
    exact (hι.continuous.comp he).continuousAt
  · have hyC : y ∉ ι '' C := fun ⟨x, _, hx⟩ => hy ⟨x, hx⟩
    refine continuousAt_id.congr ?_
    filter_upwards [hCι.isOpen_compl.mem_nhds hyC] with z hz
    exact (extend_eq_self_of_notMem_image hι.injective hsupp hz).symm

theorem exists_extension_of_isOpenEmbedding {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {ι : X → Y} (hι : IsOpenEmbedding ι)
    {C : Set X} (hC : IsCompact C) (e : X ≃ₜ X) (hsupp : ∀ x, x ∉ C → e x = x) :
    ∃ e' : Y ≃ₜ Y, (∀ x, e' (ι x) = ι (e x)) ∧ ∀ y, y ∉ ι '' C → e' y = y := by
  have hsupp' : ∀ x, x ∉ C → e.symm x = x := fun x hx => by
    rw [e.symm_apply_eq]
    exact (hsupp x hx).symm
  refine ⟨{ toFun := Function.extend ι (ι ∘ e) id
            invFun := Function.extend ι (ι ∘ e.symm) id
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := continuous_extend_of_isOpenEmbedding hι hC e.continuous hsupp
            continuous_invFun :=
              continuous_extend_of_isOpenEmbedding hι hC e.symm.continuous hsupp' },
    fun x => hι.injective.extend_apply (ι ∘ e) id x,
    fun y hy => extend_eq_self_of_notMem_image hι.injective hsupp hy⟩
  · intro y
    by_cases hr : y ∈ range ι
    · obtain ⟨x, rfl⟩ := hr
      simp only [Function.comp_apply, hι.injective.extend_apply, Homeomorph.symm_apply_apply]
    · rw [extend_eq_self_of_notMem_range hr, extend_eq_self_of_notMem_range hr]
  · intro y
    by_cases hr : y ∈ range ι
    · obtain ⟨x, rfl⟩ := hr
      simp only [Function.comp_apply, hι.injective.extend_apply, Homeomorph.apply_symm_apply]
    · rw [extend_eq_self_of_notMem_range hr, extend_eq_self_of_notMem_range hr]

end DifferentialGeometry.Topology.Homeomorph
