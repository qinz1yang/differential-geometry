module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic

@[expose] public section

open Set

theorem exists_openPartialHomeomorph_of_homeomorph_open
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {T : Set Y} (hS : IsOpen S) (hT : IsOpen T) (hSne : S.Nonempty)
    (h : S ≃ₜ T) :
    ∃ d : OpenPartialHomeomorph X Y, d.source = S ∧ d.target = T ∧
      (∀ x (hx : x ∈ S), d x = (h ⟨x, hx⟩).1) ∧
      ∀ y (hy : y ∈ T), d.symm y = (h.symm ⟨y, hy⟩).1 := by
  classical
  let x₀ : S := ⟨hSne.choose, hSne.choose_spec⟩
  let f : X → Y := fun x ↦ if hx : x ∈ S then (h ⟨x, hx⟩).1 else (h x₀).1
  let g : Y → X := fun y ↦ if hy : y ∈ T then (h.symm ⟨y, hy⟩).1 else x₀.1
  have hf (x : X) (hx : x ∈ S) : f x = (h ⟨x, hx⟩).1 := dite_eq_left hx
  have hg (y : Y) (hy : y ∈ T) : g y = (h.symm ⟨y, hy⟩).1 := dite_eq_left hy
  have hfc : ContinuousOn f S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : S.domRestrict f = fun x : S ↦ (h x).1 := funext (fun x ↦ hf x.1 x.2)
    rw [heq]
    exact continuous_subtype_val.comp h.continuous
  have hgc : ContinuousOn g T := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : T.domRestrict g = fun y : T ↦ (h.symm y).1 := funext (fun y ↦ hg y.1 y.2)
    rw [heq]
    exact continuous_subtype_val.comp h.symm.continuous
  refine ⟨{
      toFun := f
      invFun := g
      source := S
      target := T
      map_source' := ?_
      map_target' := ?_
      left_inv' := ?_
      right_inv' := ?_
      open_source := hS
      open_target := hT
      continuousOn_toFun := hfc
      continuousOn_invFun := hgc }, rfl, rfl, hf, hg⟩
  · intro x hx
    rw [hf x hx]
    exact (h ⟨x, hx⟩).2
  · intro y hy
    rw [hg y hy]
    exact (h.symm ⟨y, hy⟩).2
  · intro x hx
    rw [hf x hx, hg _ (h ⟨x, hx⟩).2]
    exact congrArg Subtype.val (h.symm_apply_apply ⟨x, hx⟩)
  · intro y hy
    rw [hg y hy, hf _ (h.symm ⟨y, hy⟩).2]
    exact congrArg Subtype.val (h.apply_symm_apply ⟨y, hy⟩)
