/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow, OpenAI
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import DifferentialGeometry.Topology.VanKampen.SelectedObjects
public import DifferentialGeometry.Topology.VanKampen.Evaluation

@[expose] public section

set_option autoImplicit false

open CategoryTheory Set

universe u v w t

namespace DifferentialGeometry.Topology.VanKampen

@[instance_reducible] def uliftGroupoid (C : Type t) [Groupoid.{v} C] :
    Groupoid.{v} (ULift.{w} C) where
  toCategory := CategoryTheory.uliftCategory C
  inv f := Groupoid.inv f
  inv_comp f := Groupoid.inv_comp f
  comp_inv f := Groupoid.comp_inv f

def pointedSelectedObject {Y : Type u} [TopologicalSpace Y]
    (A : Set Y) (y₀ : Y) (hy₀ : y₀ ∈ A) : FundamentalGroupoidOn Y A :=
  ⟨FundamentalGroupoid.mk y₀, by
    rw [CategoryTheory.Subgroupoid.mem_full_objs_iff]
    exact hy₀⟩

theorem selectedObject_eq_pointed {Y : Type u} [TopologicalSpace Y]
    (A : Set Y) (y₀ : Y) (hy₀ : y₀ ∈ A) (huniq : ∀ y ∈ A, y = y₀)
    (z : FundamentalGroupoidOn Y A) : z = pointedSelectedObject A y₀ hy₀ := by
  apply Subtype.ext
  apply FundamentalGroupoid.ext
  change z.1.as = y₀
  exact huniq z.1.as ((CategoryTheory.Subgroupoid.mem_full_objs_iff
    {z : FundamentalGroupoid Y | z.as ∈ A}).1 z.2)

noncomputable def pointedDeloopingFunctor {Y : Type u} [TopologicalSpace Y]
    (A : Set Y) (y₀ : Y) (hy₀ : y₀ ∈ A) (huniq : ∀ y ∈ A, y = y₀) :
    FundamentalGroupoidOn Y A ⥤ SingleObj (FundamentalGroup Y y₀) where
  obj _ := SingleObj.star _
  map {x y} f := FundamentalGroup.fromArrow
    (eqToHom (selectedObject_eq_pointed A y₀ hy₀ huniq x).symm ≫ f ≫
      eqToHom (selectedObject_eq_pointed A y₀ hy₀ huniq y)).1
  map_id x := by
    have hx := selectedObject_eq_pointed A y₀ hy₀ huniq x
    subst x
    simp
    rfl
  map_comp {x y z} f g := by
    have hx := selectedObject_eq_pointed A y₀ hy₀ huniq x
    have hy := selectedObject_eq_pointed A y₀ hy₀ huniq y
    have hz := selectedObject_eq_pointed A y₀ hy₀ huniq z
    subst x
    subst y
    subst z
    simp
    rfl

noncomputable def pointedDeloopingInverse {Y : Type u} [TopologicalSpace Y]
    (A : Set Y) (y₀ : Y) (hy₀ : y₀ ∈ A) :
    SingleObj (FundamentalGroup Y y₀) ⥤ FundamentalGroupoidOn Y A where
  obj _ := pointedSelectedObject A y₀ hy₀
  map f := ⟨FundamentalGroup.toArrow (x := y₀) f, by
    apply (CategoryTheory.Subgroupoid.mem_full_iff _).2
    constructor <;> exact hy₀⟩
  map_id _ := by
    apply Subtype.ext
    rfl
  map_comp f g := by
    apply Subtype.ext
    rfl

abbrev overlapBasepoint {X : Type u} (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) : ↑(U ∩ V) :=
  ⟨x₀, hx₀⟩

abbrev leftBasepoint {X : Type u} (U : Set X) (x₀ : X) (hx₀ : x₀ ∈ U) : U := ⟨x₀, hx₀⟩

abbrev rightBasepoint {X : Type u} (V : Set X) (x₀ : X) (hx₀ : x₀ ∈ V) : V := ⟨x₀, hx₀⟩

theorem interToLeft_overlapBasepoint {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :
    (interToLeft U V) (overlapBasepoint U V x₀ hx₀) = leftBasepoint U x₀ hx₀.1 := rfl

theorem interToRight_overlapBasepoint {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :
    (interToRight U V) (overlapBasepoint U V x₀ hx₀) = rightBasepoint V x₀ hx₀.2 := rfl

theorem leftBasepoint_toAmbient {X : Type u} [TopologicalSpace X]
    (U : Set X) (x₀ : X) (hx₀ : x₀ ∈ U) :
    (subsetToAmbient U) (leftBasepoint U x₀ hx₀) = x₀ := rfl

theorem rightBasepoint_toAmbient {X : Type u} [TopologicalSpace X]
    (V : Set X) (x₀ : X) (hx₀ : x₀ ∈ V) :
    (subsetToAmbient V) (rightBasepoint V x₀ hx₀) = x₀ := rfl

noncomputable def fundamentalGroupInterToLeft {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :
    GrpCat.of (FundamentalGroup (↑(U ∩ V)) (overlapBasepoint U V x₀ hx₀)) ⟶
      GrpCat.of (FundamentalGroup U (leftBasepoint U x₀ hx₀.1)) :=
  GrpCat.ofHom (FundamentalGroup.mapOfEq (interToLeft U V)
    (interToLeft_overlapBasepoint U V x₀ hx₀))

noncomputable def fundamentalGroupInterToRight {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) :
    GrpCat.of (FundamentalGroup (↑(U ∩ V)) (overlapBasepoint U V x₀ hx₀)) ⟶
      GrpCat.of (FundamentalGroup V (rightBasepoint V x₀ hx₀.2)) :=
  GrpCat.ofHom (FundamentalGroup.mapOfEq (interToRight U V)
    (interToRight_overlapBasepoint U V x₀ hx₀))

noncomputable def fundamentalGroupLeftToAmbient {X : Type u} [TopologicalSpace X]
    (U : Set X) (x₀ : X) (hx₀ : x₀ ∈ U) :
    GrpCat.of (FundamentalGroup U (leftBasepoint U x₀ hx₀)) ⟶
      GrpCat.of (FundamentalGroup X x₀) :=
  GrpCat.ofHom (FundamentalGroup.mapOfEq (subsetToAmbient U)
    (leftBasepoint_toAmbient U x₀ hx₀))

noncomputable def fundamentalGroupRightToAmbient {X : Type u} [TopologicalSpace X]
    (V : Set X) (x₀ : X) (hx₀ : x₀ ∈ V) :
    GrpCat.of (FundamentalGroup V (rightBasepoint V x₀ hx₀)) ⟶
      GrpCat.of (FundamentalGroup X x₀) :=
  GrpCat.ofHom (FundamentalGroup.mapOfEq (subsetToAmbient V)
    (rightBasepoint_toAmbient V x₀ hx₀))

def basedGroupSquareIsPushoutStatement {X : Type u} [TopologicalSpace X]
    (U V : Set X) (x₀ : X) (hx₀ : x₀ ∈ U ∩ V) : Prop :=
  IsPushout
    (fundamentalGroupInterToLeft U V x₀ hx₀)
    (fundamentalGroupInterToRight U V x₀ hx₀)
    (fundamentalGroupLeftToAmbient U x₀ hx₀.1)
    (fundamentalGroupRightToAmbient V x₀ hx₀.2)

end DifferentialGeometry.Topology.VanKampen
