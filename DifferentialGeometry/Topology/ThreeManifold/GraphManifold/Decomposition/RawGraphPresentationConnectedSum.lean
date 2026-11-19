module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawConnectedSumConnector
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierDiffeomorphTransport

@[expose] public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u

theorem nonempty_rawGraphPresentation_of_connectedSum_diffeomorph
    {M N Q : ConnectedClosedOrientedManifold.{u} 3}
    (G : RawGraphPresentation (NoCuts.carrier M))
    (H : RawGraphPresentation (NoCuts.carrier N))
    (f : (connectedSum M N).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Carrier) :
    Nonempty (RawGraphPresentation (NoCuts.carrier Q)) := by
  obtain ⟨R⟩ := rawGraphPresentation_connectedSum M N G H
  exact nonempty_rawGraphPresentation_of_carrierDiffeomorph R f

theorem nonempty_rawGraphPresentation_finiteConnectedSum
    (L : List (ConnectedClosedOrientedManifold.{u} 3))
    (h : ∀ M ∈ L, Nonempty (RawGraphPresentation (NoCuts.carrier M))) :
    Nonempty (RawGraphPresentation (NoCuts.carrier (finiteConnectedSum L))) := by
  induction L with
  | nil => exact ⟨standardThreeSphereLiftRawGraphPresentation⟩
  | cons M L ih =>
    cases L with
    | nil => exact h M (by simp)
    | cons N L =>
      obtain ⟨G⟩ := h M (by simp)
      obtain ⟨H⟩ := ih fun A hA => h A (List.mem_cons_of_mem M hA)
      exact rawGraphPresentation_connectedSum M (finiteConnectedSum (N :: L)) G H

theorem nonempty_rawGraphPresentation_finiteConnectedSum_ofFn {n : ℕ}
    (F : Fin n → ConnectedClosedOrientedManifold.{u} 3)
    (h : ∀ i, Nonempty (RawGraphPresentation (NoCuts.carrier (F i)))) :
    Nonempty (RawGraphPresentation (NoCuts.carrier (finiteConnectedSum (List.ofFn F)))) := by
  refine nonempty_rawGraphPresentation_finiteConnectedSum _ fun M hM => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hM
  exact h i

theorem nonempty_rawGraphPresentation_of_finiteConnectedSum_diffeomorph
    {L : List (ConnectedClosedOrientedManifold.{u} 3)} {Q : ConnectedClosedOrientedManifold.{u} 3}
    (h : ∀ M ∈ L, Nonempty (RawGraphPresentation (NoCuts.carrier M)))
    (f : (finiteConnectedSum L).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Carrier) :
    Nonempty (RawGraphPresentation (NoCuts.carrier Q)) := by
  obtain ⟨R⟩ := nonempty_rawGraphPresentation_finiteConnectedSum L h
  exact nonempty_rawGraphPresentation_of_carrierDiffeomorph R f

theorem nonempty_rawGraphPresentation_of_primeDecomposition
    {M : ConnectedClosedOrientedManifold.{u} 3} (D : PrimeDecomposition M)
    (h : ∀ P ∈ D.factors, Nonempty (RawGraphPresentation (NoCuts.carrier P))) :
    Nonempty (RawGraphPresentation (NoCuts.carrier M)) :=
  nonempty_rawGraphPresentation_of_finiteConnectedSum_diffeomorph h D.reconstruction.1

theorem nonempty_rawGraphPresentation_of_primeDecomposition_get
    {M : ConnectedClosedOrientedManifold.{u} 3} (D : PrimeDecomposition M)
    (h : ∀ i : Fin D.factors.length,
      Nonempty (RawGraphPresentation (NoCuts.carrier (D.factors.get i)))) :
    Nonempty (RawGraphPresentation (NoCuts.carrier M)) := by
  refine nonempty_rawGraphPresentation_of_primeDecomposition D fun P hP => ?_
  obtain ⟨i, rfl⟩ := List.get_of_mem hP
  exact h i

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
