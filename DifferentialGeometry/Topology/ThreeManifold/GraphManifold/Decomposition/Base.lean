module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base.Defs

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem Component.eq_of_mem {X : Type*} [TopologicalSpace X] {S : Set X}
    {C C' : Component S} {z : X} (hz : z ∈ C.1) (hz' : z ∈ C'.1) : C = C' := by
  obtain ⟨x, -, hx⟩ := C.2
  obtain ⟨x', -, hx'⟩ := C'.2
  apply Subtype.ext
  rw [hx, hx']
  rw [hx] at hz
  rw [hx'] at hz'
  rw [connectedComponentIn_eq hz, connectedComponentIn_eq hz']

theorem Component.disjoint_of_ne {X : Type*} [TopologicalSpace X] {S : Set X}
    {C C' : Component S} (h : C ≠ C') : Disjoint C.1 C'.1 :=
  Set.disjoint_left.2 fun _ hz hz' => h (Component.eq_of_mem hz hz')

theorem Component.subset {X : Type*} [TopologicalSpace X] {S : Set X}
    (C : Component S) : C.1 ⊆ S := by
  obtain ⟨x, -, hx⟩ := C.2
  rw [hx]
  exact connectedComponentIn_subset S x

namespace EdgeBundle

variable {W : CompactCarrier.{u}} (P : EdgeBundle W)

theorem disk_disjoint {c c' : P.Base} (h : c ≠ c') : Disjoint (P.disk c) (P.disk c') := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, ⟨hx, -⟩, rfl⟩ ⟨y, ⟨hy, -⟩, hxy⟩
  have : y = x := Subtype.ext hxy
  subst this
  exact h (hx.symm.trans hy)

theorem wholeComponent_disjoint {C C' : P.EdgeBaseComponent} (h : C ≠ C') :
    Disjoint (P.wholeComponent C) (P.wholeComponent C') := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, ⟨hx, -⟩, rfl⟩ ⟨y, ⟨hy, -⟩, hxy⟩
  have : y = x := Subtype.ext hxy
  subst this
  exact h (Component.eq_of_mem hx hy)

end EdgeBundle

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
