module

public import Mathlib.Topology.Connected.Basic
public import DifferentialGeometry.Topology.Attachment.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function

namespace DifferentialGeometry.Topology

theorem connectedSpace_of_connected_maps_cover
    {X Y Q : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Q]
    [ConnectedSpace X] [ConnectedSpace Y]
    (l : X → Q) (r : Y → Q) (hl : Continuous l) (hr : Continuous r)
    (hcover : range l ∪ range r = univ)
    (hmeet : (range l ∩ range r).Nonempty) :
    ConnectedSpace Q := by
  rw [connectedSpace_iff_univ, ← hcover]
  exact IsConnected.union hmeet (isConnected_range hl) (isConnected_range hr)

theorem connectedSpace_adjunctionSpace_of_homeomorph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ConnectedSpace X] [ConnectedSpace Y]
    {A : Set X} {B : Set Y} (hA : A.Nonempty) (e : A ≃ₜ B) :
    ConnectedSpace
      (AdjunctionSpace (Subtype.val : A → X) (fun a => (e a : Y))) := by
  let : Nonempty A := hA.to_subtype
  exact connectedSpace_adjunctionSpace (fun a : A => (a : X)) (fun a => (e a : Y))

end DifferentialGeometry.Topology
