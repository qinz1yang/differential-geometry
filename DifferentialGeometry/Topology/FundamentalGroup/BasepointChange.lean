/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow, OpenAI
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

public section

set_option autoImplicit false

open CategoryTheory

universe u v

namespace DifferentialGeometry.Topology

@[expose] noncomputable def fundamentalGroupChangeBasepoint
    {X : Type u} [TopologicalSpace X] {z m : X} (β : Path z m) :
    FundamentalGroup X m ≃* FundamentalGroup X z where
  toFun g := FundamentalGroup.fromPath ((Path.Homotopic.Quotient.trans ⟦β⟧ g.toPath).trans
    (Path.Homotopic.Quotient.symm ⟦β⟧))
  invFun h := FundamentalGroup.fromPath ((Path.Homotopic.Quotient.trans
    (Path.Homotopic.Quotient.symm ⟦β⟧) h.toPath).trans ⟦β⟧)
  left_inv g := by
    apply CategoryTheory.End.ext
    dsimp only [FundamentalGroup.fromPath, FundamentalGroup.fromArrow, FundamentalGroup.toPath,
      FundamentalGroup.toArrow]
    simp only [Path.Homotopic.Quotient.mk''_eq_mk,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc]
    simp only [Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  right_inv h := by
    apply CategoryTheory.End.ext
    dsimp only [FundamentalGroup.fromPath, FundamentalGroup.fromArrow, FundamentalGroup.toPath,
      FundamentalGroup.toArrow]
    simp only [Path.Homotopic.Quotient.mk''_eq_mk,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc]
    simp only [Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  map_mul' g h := by
    apply CategoryTheory.End.ext
    simp only [FundamentalGroup.mul_def]
    dsimp only [FundamentalGroup.fromPath, FundamentalGroup.fromArrow, FundamentalGroup.toPath,
      FundamentalGroup.toArrow]
    simp only [Path.Homotopic.Quotient.mk''_eq_mk,
      Path.Homotopic.Quotient.trans_assoc]
    apply congrArg (Path.Homotopic.Quotient.trans
      (⟦β⟧ : Path.Homotopic.Quotient z m))
    apply congrArg (Path.Homotopic.Quotient.trans h.asHom)
    symm
    rw [← Path.Homotopic.Quotient.trans_assoc]
    simp only [Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]

theorem fundamentalGroupChangeBasepoint_apply
    {X : Type u} [TopologicalSpace X] {z m : X} (β : Path z m)
    (g : FundamentalGroup X m) :
    fundamentalGroupChangeBasepoint β g =
      FundamentalGroup.fromPath ((Path.Homotopic.Quotient.trans ⟦β⟧ g.toPath).trans
        (Path.Homotopic.Quotient.symm ⟦β⟧)) := by
  rfl

noncomputable def connectorLoop
    {X : Type u} [TopologicalSpace X] {z m : X} (β β' : Path z m) :
    FundamentalGroup X z :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.trans ⟦β'⟧
    (Path.Homotopic.Quotient.symm ⟦β⟧))

theorem fundamentalGroupChangeBasepoint_connector
    {X : Type u} [TopologicalSpace X] {z m : X} (β β' : Path z m)
    (g : FundamentalGroup X m) :
    fundamentalGroupChangeBasepoint β' g =
      MulAut.conj (connectorLoop β β')⁻¹ (fundamentalGroupChangeBasepoint β g) := by
  let b : FundamentalGroupoid.mk z ⟶ FundamentalGroupoid.mk m := ⟦β⟧
  let b' : FundamentalGroupoid.mk z ⟶ FundamentalGroupoid.mk m := ⟦β'⟧
  let h : FundamentalGroup X z := CategoryTheory.End.of (b' ≫ Groupoid.inv b)
  have hcat :
      (b' ≫ g.asHom) ≫ Groupoid.inv b' =
        CategoryTheory.End.asHom h ≫ ((b ≫ g.asHom) ≫ Groupoid.inv b) ≫
          Groupoid.inv (CategoryTheory.End.asHom h) := by
    dsimp only [h, b, b', CategoryTheory.End.asHom, CategoryTheory.End.of]
    simp
  rw [MulAut.conj_apply, inv_inv]
  apply CategoryTheory.End.ext
  change (b' ≫ g.asHom) ≫ Groupoid.inv b' =
    CategoryTheory.End.asHom h ≫ ((b ≫ g.asHom) ≫ Groupoid.inv b) ≫
      Groupoid.inv (CategoryTheory.End.asHom h)
  exact hcat

@[expose] noncomputable def transportedFundamentalGroupHom
    {X : Type u} [TopologicalSpace X] {z m : X} {G : Type v} [Group G]
    (φ : FundamentalGroup X z →* G) (β : Path z m) :
    FundamentalGroup X m →* G :=
  φ.comp (fundamentalGroupChangeBasepoint β).toMonoidHom

private theorem transportedFundamentalGroupHom_apply
    {X : Type u} [TopologicalSpace X] {z m : X} {G : Type v} [Group G]
    (φ : FundamentalGroup X z →* G) (β : Path z m)
    (g : FundamentalGroup X m) :
    transportedFundamentalGroupHom φ β g = φ (fundamentalGroupChangeBasepoint β g) := by
  rfl

theorem transportedFundamentalGroupHom_connector
    {X : Type u} [TopologicalSpace X] {z m : X} {G : Type v} [Group G]
    (φ : FundamentalGroup X z →* G) (β β' : Path z m) :
    transportedFundamentalGroupHom φ β' =
      (MulAut.conj (φ (connectorLoop β β'))⁻¹).toMonoidHom.comp
        (transportedFundamentalGroupHom φ β) := by
  ext g
  simp only [transportedFundamentalGroupHom_apply, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom]
  rw [fundamentalGroupChangeBasepoint_connector β β' g]
  simp only [MulAut.conj_inv_apply, map_mul, map_inv]


theorem commute_iff_of_path_conj {X : Type*} [TopologicalSpace X] {a b : X}
    (γ : Path.Homotopic.Quotient a b) (za : FundamentalGroup X a)
    (zb : FundamentalGroup X b)
    (h : Path.Homotopic.Quotient.trans γ zb.toPath = Path.Homotopic.Quotient.trans za.toPath γ) :
    (∀ g : FundamentalGroup X a, g * za = za * g) →
      ∀ g : FundamentalGroup X b, g * zb = zb * g := by
  intro hza g
  let γ' : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b := γ
  let za' : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk a := za.asHom
  let zb' : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b := zb.asHom
  let g' : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk b := g.asHom
  have h' : γ' ≫ zb' = za' ≫ γ' := h
  have hz : zb' = Groupoid.inv γ' ≫ za' ≫ γ' := by
    rw [← h', ← Category.assoc, Groupoid.inv_comp, Category.id_comp]
  have hc := congrArg CategoryTheory.End.asHom (hza (CategoryTheory.End.of (γ' ≫ g' ≫ Groupoid.inv γ')))
  change za' ≫ γ' ≫ g' ≫ Groupoid.inv γ' = (γ' ≫ g' ≫ Groupoid.inv γ') ≫ za' at hc
  apply CategoryTheory.End.ext
  change zb' ≫ g' = g' ≫ zb'
  rw [hz]
  calc (Groupoid.inv γ' ≫ za' ≫ γ') ≫ g'
      = Groupoid.inv γ' ≫ (za' ≫ γ' ≫ g' ≫ Groupoid.inv γ') ≫ γ' := by
        simp only [Category.assoc, Groupoid.inv_comp, Category.comp_id]
    _ = Groupoid.inv γ' ≫ ((γ' ≫ g' ≫ Groupoid.inv γ') ≫ za') ≫ γ' := by rw [hc]
    _ = g' ≫ Groupoid.inv γ' ≫ za' ≫ γ' := by
        simp only [Category.assoc]
        rw [← Category.assoc (Groupoid.inv γ'), Groupoid.inv_comp, Category.id_comp]

end DifferentialGeometry.Topology
