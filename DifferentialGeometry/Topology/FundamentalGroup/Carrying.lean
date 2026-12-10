module

public import DifferentialGeometry.Topology.FundamentalGroup.MarkedFundamentalGroup
public import DifferentialGeometry.Topology.FundamentalGroup.Retraction
public import Mathlib.Tactic.Inclusion.Core.Elab

public section

set_option autoImplicit false

open Set
open scoped ContinuousMap

namespace DifferentialGeometry.Topology

namespace FundamentalGroup

@[expose] def CarriesFundamentalGroupOnto {Y : Type*} [TopologicalSpace Y] (J T : Set Y) : Prop :=
  J ⊆ T ∧ ∀ (hJT : J ⊆ T) (b : J),
    Function.Surjective
      (FundamentalGroup.map (⟨inclusion hJT, continuous_inclusion hJT⟩ : C(J, T)) b)

end FundamentalGroup


theorem carriesFundamentalGroupOnto_of_homeomorph_aux {Y Z : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z] {J T : Set Y} {J' T' : Set Z}
    (hJT : J ⊆ T) (hJT' : J' ⊆ T') (Φ : T ≃ₜ T')
    (hΦ : ∀ y : T, (y : Y) ∈ J ↔ (Φ y : Z) ∈ J')
    (hcarry : DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto J' T') :
    DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto J T := by
  have hto : ∀ y : J, ((Φ (inclusion hJT y) : T') : Z) ∈ J' :=
    fun y => (hΦ (inclusion hJT y)).1 y.2
  have hfrom : ∀ z : J', ((Φ.symm (inclusion hJT' z) : T) : Y) ∈ J := by
    intro z
    refine (hΦ (Φ.symm (inclusion hJT' z))).2 ?_
    rw [Φ.apply_symm_apply]
    exact z.2
  let ΦJ : J ≃ₜ J' :=
    { toFun := fun y => ⟨_, hto y⟩
      invFun := fun z => ⟨_, hfrom z⟩
      left_inv := fun y => Subtype.ext (by
        change ((Φ.symm (Φ (inclusion hJT y)) : T) : Y) = (y : Y)
        rw [Φ.symm_apply_apply])
      right_inv := fun z => Subtype.ext (by
        change ((Φ (Φ.symm (inclusion hJT' z)) : T') : Z) = (z : Z)
        rw [Φ.apply_symm_apply])
      continuous_toFun :=
        (continuous_subtype_val.comp (Φ.continuous.comp (continuous_inclusion hJT))).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp
          (Φ.symm.continuous.comp (continuous_inclusion hJT'))).subtype_mk _ }
  refine ⟨hJT, fun hsub b => ?_⟩
  set i : C(J, T) := ⟨inclusion hsub, continuous_inclusion hsub⟩ with hidef
  set i' : C(J', T') := ⟨inclusion hJT', continuous_inclusion hJT'⟩ with hi'def
  set Φc : C(T, T') := ⟨Φ, Φ.continuous⟩ with hΦcdef
  set ΦJc : C(J, J') := ⟨ΦJ, ΦJ.continuous⟩ with hΦJcdef
  have hsquare : i'.comp ΦJc = Φc.comp i := by
    apply ContinuousMap.ext
    intro y
    apply Subtype.ext
    rfl
  have hΦbij : Function.Bijective (FundamentalGroup.map Φc (i b)) :=
    bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      Φ.symm.toHomotopyEquiv Φc (fun x => Φ.symm_apply_apply x) (i b)
  have hΦJsurj : Function.Surjective (FundamentalGroup.map ΦJc b) :=
    (bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      ΦJ.symm.toHomotopyEquiv ΦJc (fun x => ΦJ.symm_apply_apply x) b).2
  have hsurj' : Function.Surjective (FundamentalGroup.map i' (ΦJc b)) := hcarry.2 hJT' (ΦJc b)
  have key : Function.Surjective (FundamentalGroup.map (Φc.comp i) b) := by
    rw [← hsquare, fundamentalGroup_map_comp]
    intro z
    obtain ⟨y, hy⟩ := hsurj' z
    obtain ⟨s, hs⟩ := hΦJsurj y
    exact ⟨s, by rw [MonoidHom.comp_apply, hs, hy]⟩
  rw [fundamentalGroup_map_comp] at key
  intro t
  obtain ⟨s, hs⟩ := key (FundamentalGroup.map Φc (i b) t)
  exact ⟨s, hΦbij.1 hs⟩

theorem carriesFundamentalGroupOnto_iff_of_homeomorph {Y Z : Type*}
    [TopologicalSpace Y] [TopologicalSpace Z] {J T : Set Y} {J' T' : Set Z}
    (hJT : J ⊆ T) (hJT' : J' ⊆ T') (Φ : T ≃ₜ T')
    (hΦ : ∀ y : T, (y : Y) ∈ J ↔ (Φ y : Z) ∈ J') :
    DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto J T ↔ DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto J' T' := by
  constructor
  · intro h
    refine carriesFundamentalGroupOnto_of_homeomorph_aux hJT' hJT Φ.symm ?_ h
    intro z
    simpa using (hΦ (Φ.symm z)).symm
  · exact carriesFundamentalGroupOnto_of_homeomorph_aux hJT hJT' Φ hΦ

end DifferentialGeometry.Topology
