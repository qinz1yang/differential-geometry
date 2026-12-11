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

public section

set_option autoImplicit false

universe u v

namespace DifferentialGeometry.Topology

@[expose] noncomputable def fundamentalGroupProdEquiv
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃*
      FundamentalGroup X x × FundamentalGroup Y y :=
  MulEquiv.ofBijective
    ((FundamentalGroup.map ContinuousMap.fst (x, y)).prod
      (FundamentalGroup.map ContinuousMap.snd (x, y))) <| by
    constructor
    · intro p q hpq
      have hleft : Path.Homotopic.projLeft p.toPath = Path.Homotopic.projLeft q.toPath :=
        congrArg (fun r => r.1.asHom) hpq
      have hright : Path.Homotopic.projRight p.toPath = Path.Homotopic.projRight q.toPath :=
        congrArg (fun r => r.2.asHom) hpq
      apply CategoryTheory.End.ext
      change p.toPath = q.toPath
      rw [← Path.Homotopic.prod_projLeft_projRight p.toPath,
        ← Path.Homotopic.prod_projLeft_projRight q.toPath]
      exact congrArg₂ Path.Homotopic.prod hleft hright
    · rintro ⟨p, q⟩
      refine ⟨FundamentalGroup.fromPath (Path.Homotopic.prod p.toPath q.toPath), ?_⟩
      exact Prod.ext (CategoryTheory.End.ext (Path.Homotopic.projLeft_prod p.toPath q.toPath))
        (CategoryTheory.End.ext (Path.Homotopic.projRight_prod p.toPath q.toPath))

theorem fundamentalGroupProdEquiv_apply
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (p : FundamentalGroup (X × Y) (x, y)) :
    fundamentalGroupProdEquiv x y p =
      (FundamentalGroup.fromPath (Path.Homotopic.projLeft p.toPath),
        FundamentalGroup.fromPath (Path.Homotopic.projRight p.toPath)) := by
  rfl

theorem fundamentalGroupProdEquiv_symm_apply
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (p : FundamentalGroup X x) (q : FundamentalGroup Y y) :
    (fundamentalGroupProdEquiv x y).symm (p, q) =
      FundamentalGroup.fromPath (Path.Homotopic.prod p.toPath q.toPath) := by
  apply (fundamentalGroupProdEquiv x y).injective
  rw [MulEquiv.apply_symm_apply]
  exact Prod.ext (CategoryTheory.End.ext (Path.Homotopic.projLeft_prod p.toPath q.toPath).symm)
    (CategoryTheory.End.ext (Path.Homotopic.projRight_prod p.toPath q.toPath).symm)

noncomputable def fundamentalGroupProdRightEquivOfSimplyConnected
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃* FundamentalGroup Y y :=
  MulEquiv.ofBijective (FundamentalGroup.map ContinuousMap.snd (x, y)) <| by
    constructor
    · intro p q hpq
      apply CategoryTheory.End.ext
      change p.toPath = q.toPath
      rw [← Path.Homotopic.prod_projLeft_projRight p.toPath,
        ← Path.Homotopic.prod_projLeft_projRight q.toPath]
      exact congrArg₂ Path.Homotopic.prod (Subsingleton.elim _ _)
        (congrArg CategoryTheory.End.asHom hpq)
    · intro q
      refine ⟨FundamentalGroup.fromPath
        (Path.Homotopic.prod (1 : FundamentalGroup X x).toPath q.toPath), ?_⟩
      exact CategoryTheory.End.ext
        (Path.Homotopic.projRight_prod (1 : FundamentalGroup X x).toPath q.toPath)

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
      FundamentalGroup.fromPath
        (Path.Homotopic.prod (1 : FundamentalGroup X x).toPath q.toPath) := by
  apply (fundamentalGroupProdRightEquivOfSimplyConnected x y).injective
  rw [MulEquiv.apply_symm_apply]
  exact CategoryTheory.End.ext
    (Path.Homotopic.projRight_prod (1 : FundamentalGroup X x).toPath q.toPath).symm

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
