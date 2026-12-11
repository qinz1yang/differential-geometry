module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Topology

def subtypeFibreHomeomorph {X : Type*} [TopologicalSpace X] (O : TopologicalSpace.Opens X)
    {B : Set X} {f H : X → ℝ} {c : ℝ} (hOB : (O : Set X) ⊆ B)
    (hBO : ∀ y ∈ B, f y = 0 → H y ≤ c → y ∈ O) :
    {y : O // f y = 0 ∧ 0 ≤ c - H y} ≃ₜ {y : X // y ∈ B ∧ f y = 0 ∧ H y ≤ c} where
  toFun y := ⟨y.1.1, hOB y.1.2, y.2.1, by linarith [y.2.2]⟩
  invFun y := ⟨⟨y.1, hBO y.1 y.2.1 y.2.2.1 y.2.2.2⟩, y.2.2.1, by linarith [y.2.2.2]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem range_eq_preimage_val {X Y : Type*} {P : X → Prop} {g : Y → {x : X // P x}}
    {g₀ : Y → X} (h : ∀ a, (g a).val = g₀ a) :
    range g = Subtype.val ⁻¹' range g₀ := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, (h a).symm⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, Subtype.ext ((h a).trans ha)⟩

theorem image_eq_preimage_val {X Y : Type*} {P : X → Prop} {g : Y → {x : X // P x}}
    {g₀ : Y → X} (h : ∀ a, (g a).val = g₀ a) (A : Set Y) :
    g '' A = Subtype.val ⁻¹' (g₀ '' A) := by
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, (h a).symm⟩
  · rintro ⟨a, ha, hax⟩
    exact ⟨a, ha, Subtype.ext ((h a).trans hax)⟩

theorem disjoint_interior_preimage_val {X : Type*} [TopologicalSpace X] (U : TopologicalSpace.Opens X)
    {P P' : Set X} (h : Disjoint (interior P) (interior P')) :
    Disjoint (interior (Subtype.val ⁻¹' P : Set U))
      (interior (Subtype.val ⁻¹' P' : Set U)) := by
  have hP : interior (Subtype.val ⁻¹' P : Set U) = Subtype.val ⁻¹' interior P :=
    (U.isOpen.isOpenMap_subtype_val.preimage_interior_eq_interior_preimage
      continuous_subtype_val P).symm
  have hP' : interior (Subtype.val ⁻¹' P' : Set U) = Subtype.val ⁻¹' interior P' :=
    (U.isOpen.isOpenMap_subtype_val.preimage_interior_eq_interior_preimage
      continuous_subtype_val P').symm
  rw [hP, hP']
  exact h.preimage _

end DifferentialGeometry.Topology
