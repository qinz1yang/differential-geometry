module

public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import DifferentialGeometry.Topology.Manifold.Components
public import DifferentialGeometry.Topology.FiberBundle.Separation

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

namespace ClosedOrientedManifold

theorem t2Space_tangentBundle {n : ℕ} (M : ClosedOrientedManifold.{u} n) :
    T2Space (TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M.Carrier) := by
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 M.Carrier :=
    IsManifold.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  infer_instance

theorem disjoint_componentSet_of_ne (D : ClosedOrientedManifold.{u} 3)
    {C C' : ConnectedComponents D.Carrier} (h : C ≠ C') :
    Disjoint (D.componentSet C) (D.componentSet C') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  exact h ((D.mem_componentSet C x).mp hx |>.symm.trans ((D.mem_componentSet C' x).mp hx'))

end ClosedOrientedManifold

theorem not_isEmpty_carrier_of_connectedClosedOrientedManifold
    (M : ConnectedClosedOrientedManifold.{u} 3) : ¬ IsEmpty M.Carrier :=
  not_isEmpty_iff.mpr inferInstance

theorem not_exists_isEmpty_carrier_connectedClosedOrientedManifold :
    ¬ ∃ M : ConnectedClosedOrientedManifold.{u} 3, IsEmpty M.Carrier := by
  rintro ⟨M, hM⟩
  exact not_isEmpty_carrier_of_connectedClosedOrientedManifold M hM

namespace ConnectedClosedOrientedManifold

theorem orientation_apply_eq_of_eq (M : ConnectedClosedOrientedManifold.{u} 3)
    (x y : M.Carrier) (hxy : x = y) :
    M.orientation.orientation x = M.orientation.orientation y := by
  subst y
  rfl

end ConnectedClosedOrientedManifold

end DifferentialGeometry.Topology
