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

end DifferentialGeometry.Topology
