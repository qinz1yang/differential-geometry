module

public import Mathlib.Topology.Homeomorph.Lemmas
public import DifferentialGeometry.External.Schoenflies.CrosscutCells
public import DifferentialGeometry.Topology.Connected.BoundedComponent

@[expose] public section

open Set

namespace Schoenflies

theorem image_inside_homeomorph (F : Plane ≃ₜ Plane) (C : Set Plane) :
    F '' inside C = inside (F '' C) := by
  simpa only [inside] using
    DifferentialGeometry.Topology.image_boundedComponent_eq_of_homeomorph F C

theorem image_outside_homeomorph (F : Plane ≃ₜ Plane) (C : Set Plane) :
    F '' outside C = outside (F '' C) := by
  have he (A : Set Plane) : outside A = Aᶜ \ inside A := by
    ext x
    simp only [mem_outside_iff, mem_sdiff, mem_compl_iff, mem_inside_iff]
    tauto
  rw [he, image_sdiff F.injective, F.image_compl, image_inside_homeomorph, he]

theorem image_closure_inside_homeomorph (F : Plane ≃ₜ Plane) (C : Set Plane) :
    F '' closure (inside C) = closure (inside (F '' C)) := by
  rw [F.image_closure, image_inside_homeomorph]

end Schoenflies
