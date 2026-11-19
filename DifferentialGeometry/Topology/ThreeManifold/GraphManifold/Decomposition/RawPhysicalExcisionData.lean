module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawFibrePuncture
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FibreExcisionConnectedData
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.BoundaryTori

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_rawPhysicalExcisionData
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (G : RawGraphPresentation (NoCuts.carrier M)) :
    ∃ φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3)
        (PlaneLift.{u} × Circle) M.Carrier ∞,
      {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 3} ⊆ φ.source ∧
      ∃ (K : CompactCarrier.{u}) (ι : K.Carrier → M.Carrier)
        (R : RawGraphPresentation K),
        K.kind = .withBoundary ∧
        ConnectedSpace K.Carrier ∧
        IsSmoothEmbedding K.model (𝓡 3) ∞ ι ∧
        range ι = (φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ < 1})ᶜ ∧
        (∀ x, Bijective (mfderiv K.model (𝓡 3) ι x)) ∧
        (∀ x, ∃ D : TangentSpace K.model x ≃L[ℝ] TangentSpace (𝓡 3) (ι x),
          D.toContinuousLinearMap = mfderiv K.model (𝓡 3) ι x ∧
          Orientation.map (Fin 3) D.toLinearEquiv (K.orientation.orientation x) =
            M.orientation.orientation (ι x)) ∧
        ∃ (he : R.externalCount = 1) (Γ : BoundaryTori K 1),
          (∀ i : Fin 1, Γ.collar i = R.external.collar (Fin.cast he.symm i)) ∧
          K.model.boundary K.Carrier = Γ.image ∧
          ∀ p : Torus × EuclideanHalfSpace 1, p ∈ halfCollarSource →
            ι (Γ.collar 0 p) =
              φ (ULift.up ((1 + p.2.val 0 / 2) • (p.1.1 : ℂ)), p.1.2) := by
  let i : Fin G.components.count := ⟨0, G.components.count_pos⟩
  obtain ⟨ψ, h3, hI, K, ι, R, hrest⟩ := G.exists_connectedRawFibreExcision i
  have hInner := hrest.2.2.2.2.2.2.2
  have he : R.externalCount = 1 := hInner.choose_spec.choose_spec.choose
  have hrad := hInner.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2
  let φ := G.transportRegularFibreTube ψ h3 hI
  let Γ : BoundaryTori K 1 := he ▸ R.external
  have hΓ : ∀ a : Fin 1, Γ.collar a = R.external.collar (Fin.cast he.symm a) :=
    R.external.collar_cast he
  have hb : K.model.boundary K.Carrier = Γ.image :=
    R.external_exhausted.trans (R.external.image_cast he).symm
  refine ⟨φ, G.transportRegularFibreTube_closedRadius ψ h3 hI,
    K, ι, R, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1,
    hrest.2.2.2.2.2.1, hrest.2.2.2.2.2.2.1, he, Γ, hΓ, hb, ?_⟩
  intro p hps
  rw [hΓ]
  exact hrad p hps

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
