module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Topology.Manifold.ClosedThreeBall
public import DifferentialGeometry.Topology.Attachment.CappingComponents
public import DifferentialGeometry.Topology.ThreeManifold.CutCap
public import DifferentialGeometry.Topology.ThreeManifold.CutBandFrontier
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

public section

open scoped ContinuousMap

open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.Topology

universe u

theorem subsingleton_pathHomotopicQuotient_of_totallyDisconnected
    {X : Type*} [TopologicalSpace X] [TotallyDisconnectedSpace X] (x y : X) :
    Subsingleton (Path.Homotopic.Quotient x y) := by
  constructor
  intro p q
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk q =>
      congr 1
      ext t
      exact ((isPreconnected_range p.continuous).subsingleton
        ⟨t, rfl⟩ ⟨0, p.source⟩).trans
        ((isPreconnected_range q.continuous).subsingleton ⟨t, rfl⟩ ⟨0, q.source⟩).symm

theorem subsingleton_pathHomotopicQuotient_prod
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : ∀ x y : X, Subsingleton (Path.Homotopic.Quotient x y))
    (hY : ∀ x y : Y, Subsingleton (Path.Homotopic.Quotient x y)) (x y : X × Y) :
    Subsingleton (Path.Homotopic.Quotient x y) := by
  constructor
  intro p q
  have hleft := (hX x.1 y.1).elim (Path.Homotopic.projLeft p) (Path.Homotopic.projLeft q)
  have hright := (hY x.2 y.2).elim (Path.Homotopic.projRight p) (Path.Homotopic.projRight q)
  rw [← Path.Homotopic.prod_projLeft_projRight p, ← Path.Homotopic.prod_projLeft_projRight q]
  exact congrArg₂ Path.Homotopic.prod hleft hright

theorem subsingleton_pathHomotopicQuotient_of_homotopyEquiv
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y)
    (hY : ∀ x y : Y, Subsingleton (Path.Homotopic.Quotient x y)) (x y : X) :
    Subsingleton (Path.Homotopic.Quotient x y) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  exact ⟨fun p q ↦ E.functor.map_injective
    ((hY (e x) (e y)).elim
      (E.functor.map (X := FundamentalGroupoid.mk x) (Y := FundamentalGroupoid.mk y) p)
      (E.functor.map (X := FundamentalGroupoid.mk x) (Y := FundamentalGroupoid.mk y) q))⟩

theorem simplyConnectedSpace_componentCarrier_of_connected {X : Type u} [TopologicalSpace X]
    [ConnectedSpace X] [SimplyConnectedSpace X] (c : ConnectedComponents X) :
    SimplyConnectedSpace (ComponentCarrier c) := by
  have hmk : ∀ x : X, ConnectedComponents.mk x = c := by
    intro x
    obtain ⟨y, hy⟩ := ConnectedComponents.surjective_coe c
    rw [← hy]
    exact ConnectedComponents.coe_eq_coe'.mpr (by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact Set.mem_univ x)
  let e : ComponentCarrier c ≃ₜ X :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, hmk x⟩
      left_inv := fun y => Subtype.ext rfl
      right_inv := fun x => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk fun x => hmk x }
  exact e.toHomotopyEquiv.simplyConnectedSpace

end DifferentialGeometry.Topology
