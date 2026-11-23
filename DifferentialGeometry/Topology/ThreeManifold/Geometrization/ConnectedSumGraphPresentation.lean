module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SphericalSpaceFormGraphPresentation
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SphereProductGraphPresentation
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierDiffeomorphTransport
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawConnectedSumConnector
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereBundle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ProjectiveLens
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.NormalizeTerminalSplit
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereProduct

@[expose] public section

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem rawGraphPresentation_connectedSum_of_sphericalSpaceForm_cyclic
    (G₁ G₂ : SphericalSpaceFormGroup) [IsCyclic G₁.group] [IsCyclic G₂.group] :
    Nonempty (RawGraphPresentation (NoCuts.carrier
      (connectedSum G₁.manifold.ulift.{0, u} G₂.manifold.ulift.{0, u}))) := by
  obtain ⟨R₁⟩ := rawGraphPresentation_of_sphericalSpaceForm_cyclic.{u} G₁
  obtain ⟨R₂⟩ := rawGraphPresentation_of_sphericalSpaceForm_cyclic.{u} G₂
  exact rawGraphPresentation_connectedSum _ _ R₁ R₂

theorem rawGraphPresentation_connectedSum_projectiveThreeSpaceLift_sphereTwoTimesCircleLift :
    Nonempty (RawGraphPresentation (NoCuts.carrier
      (connectedSum projectiveThreeSpaceLift.{u} sphereTwoTimesCircleLift.ulift.{0, u}))) := by
  obtain ⟨R₁, -⟩ := exists_rawGraphPresentation_of_projectiveThreeSpaceLift_diffeomorph
    (W := NoCuts.carrier projectiveThreeSpaceLift.{u}) (Diffeomorph.refl _ _ ∞)
  obtain ⟨R₂⟩ := exists_rawGraphPresentation_of_sphereTwoTimesCircle_diffeomorph
    (NoCuts.carrier sphereTwoTimesCircleLift.ulift.{0, u})
    (sphereTwoTimesCircleUliftProduct.{u}.trans
      ((uliftDiffeomorph (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).symm.prodCongr
        sphereOneDiffeomorphCircle.symm))
  exact rawGraphPresentation_connectedSum _ _ R₁ R₂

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
