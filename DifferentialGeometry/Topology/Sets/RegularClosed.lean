module

public import Mathlib.Topology.Basic
public import Mathlib.Topology.Defs.Induced
public import Mathlib.Topology.Continuous
public import Mathlib.Topology.Closure
public import Mathlib.Data.Set.Image

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Topology

theorem subset_closure_relative_interior_of_regular_closed_image {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {Bs : Set Y} {D : Set Y}
    {P : Set X} {f : X → Y} (hf : Continuous f) (hP : P = f ⁻¹' D)
    (hcl : closure (interior P) = P) (himg : f '' P = D)
    (hfr : frontier P = f ⁻¹' (D \ Subtype.val '' interior
      (Subtype.val ⁻¹' D : Set Bs))) :
    D ⊆ closure (Subtype.val '' interior (Subtype.val ⁻¹' D : Set Bs)) := by
  intro y hy
  rw [← himg] at hy
  obtain ⟨p, hp, rfl⟩ := hy
  rw [← hcl] at hp
  refine closure_mono ?_ (image_closure_subset_closure_image hf (mem_image_of_mem _ hp))
  rintro _ ⟨q, hq, rfl⟩
  have hqP := interior_subset hq
  rw [hP] at hqP
  by_contra hn
  have hqf : q ∈ frontier P := hfr.symm ▸ ⟨hqP, hn⟩
  exact disjoint_left.mp disjoint_interior_frontier hq hqf

end DifferentialGeometry.Topology
