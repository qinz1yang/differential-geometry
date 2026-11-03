/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow, OpenAI
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import DifferentialGeometry.Topology.FundamentalGroup.SimplyConnected

@[expose] public section

set_option autoImplicit false

universe u v

namespace DifferentialGeometry.Topology

noncomputable def fundamentalGroupProdEquiv
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃*
      FundamentalGroup X x × FundamentalGroup Y y :=
  MulEquiv.ofBijective
    ((FundamentalGroup.map ContinuousMap.fst (x, y)).prod
      (FundamentalGroup.map ContinuousMap.snd (x, y))) <| by
    constructor
    · intro p q hpq
      have hleft : Path.Homotopic.projLeft p = Path.Homotopic.projLeft q :=
        congrArg Prod.fst hpq
      have hright : Path.Homotopic.projRight p = Path.Homotopic.projRight q :=
        congrArg Prod.snd hpq
      rw [← Path.Homotopic.prod_projLeft_projRight p,
        ← Path.Homotopic.prod_projLeft_projRight q]
      exact congrArg₂ Path.Homotopic.prod hleft hright
    · rintro ⟨p, q⟩
      refine ⟨Path.Homotopic.prod p q, ?_⟩
      exact Prod.ext (Path.Homotopic.projLeft_prod p q)
        (Path.Homotopic.projRight_prod p q)

theorem fundamentalGroupProdEquiv_apply
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (p : FundamentalGroup (X × Y) (x, y)) :
    fundamentalGroupProdEquiv x y p =
      (Path.Homotopic.projLeft p, Path.Homotopic.projRight p) := by
  rfl

theorem fundamentalGroupProdEquiv_symm_apply
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (p : FundamentalGroup X x) (q : FundamentalGroup Y y) :
    (fundamentalGroupProdEquiv x y).symm (p, q) = Path.Homotopic.prod p q := by
  apply (fundamentalGroupProdEquiv x y).injective
  rw [MulEquiv.apply_symm_apply]
  exact Prod.ext (Path.Homotopic.projLeft_prod p q).symm
    (Path.Homotopic.projRight_prod p q).symm

noncomputable def fundamentalGroupProdRightEquivOfSimplyConnected
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃* FundamentalGroup Y y :=
  MulEquiv.ofBijective (FundamentalGroup.map ContinuousMap.snd (x, y)) <| by
    constructor
    · intro p q hpq
      rw [← Path.Homotopic.prod_projLeft_projRight p,
        ← Path.Homotopic.prod_projLeft_projRight q]
      exact congrArg₂ Path.Homotopic.prod (Subsingleton.elim _ _) hpq
    · intro q
      refine ⟨Path.Homotopic.prod (1 : FundamentalGroup X x) q, ?_⟩
      exact Path.Homotopic.projRight_prod (1 : FundamentalGroup X x) q

theorem fundamentalGroupProdRightEquivOfSimplyConnected_toMonoidHom
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] (x : X) (y : Y) :
    (↑(fundamentalGroupProdRightEquivOfSimplyConnected x y) :
      FundamentalGroup (X × Y) (x, y) →* FundamentalGroup Y y) =
        FundamentalGroup.map ContinuousMap.snd (x, y) := by
  rfl

theorem fundamentalGroupProdRightEquivOfSimplyConnected_symm_apply
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] (x : X) (y : Y) (q : FundamentalGroup Y y) :
    (fundamentalGroupProdRightEquivOfSimplyConnected x y).symm q =
      Path.Homotopic.prod (1 : FundamentalGroup X x) q := by
  apply (fundamentalGroupProdRightEquivOfSimplyConnected x y).injective
  rw [MulEquiv.apply_symm_apply]
  exact (Path.Homotopic.projRight_prod (1 : FundamentalGroup X x) q).symm

theorem not_simplyConnectedSpace_prod_of_not_simplyConnectedSpace
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] (hY : ¬ SimplyConnectedSpace Y) :
    ¬ SimplyConnectedSpace (X × Y) := by
  intro h
  let _ : SimplyConnectedSpace (X × Y) := h
  let _ : PathConnectedSpace Y :=
    Function.Surjective.pathConnectedSpace (f := ContinuousMap.snd)
      (fun y => ⟨(Classical.choice (inferInstance : Nonempty X), y), rfl⟩)
      continuous_snd
  let x : X := Classical.choice inferInstance
  let y : Y := Classical.choice inferInstance
  apply hY
  apply (simplyConnectedSpace_iff_fundamentalGroup_eq_one y).mpr
  intro q
  let e := fundamentalGroupProdRightEquivOfSimplyConnected x y
  have hq : e.symm q = 1 := Subsingleton.elim _ _
  calc q = e (e.symm q) := (e.apply_symm_apply q).symm
    _ = 1 := by rw [hq, map_one]

end DifferentialGeometry.Topology
