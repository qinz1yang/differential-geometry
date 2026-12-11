module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutDrillRaw

public section

set_option autoImplicit false


open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open scoped ContDiff

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_relativeRawPhysicalExcision (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (G : Geometrization.GraphPresentation.RawGraphPresentation W) :
    ∃ φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) W.model (PlaneLift.{u} × Circle) W.Carrier ∞,
      {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 3} ⊆ φ.source ∧ φ.target ⊆ W.interior ∧
      ∃ (L : CompactCarrier.{u}) (η : L.Carrier → W.Carrier) (R : Geometrization.GraphPresentation.RawGraphPresentation L)
        (he : R.externalCount = G.externalCount + 1) (δ : ℝ) (hδ : 0 < δ),
        δ ≤ 1 ∧ L.kind = .withBoundary ∧ ConnectedSpace L.Carrier ∧
        IsSmoothEmbedding L.model W.model ∞ η ∧
        range η = (φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ < 1})ᶜ ∧
        (∀ x, Bijective (mfderiv L.model W.model η x)) ∧
        (∀ x, ∃ D : TangentSpace L.model x ≃L[ℝ] TangentSpace W.model (η x),
          D.toContinuousLinearMap = mfderiv L.model W.model η x ∧
          Orientation.map (Fin 3) D.toLinearEquiv (L.orientation.orientation x) =
            W.orientation.orientation (η x)) ∧
        (∀ j p, p ∈ halfCollarSource →
          η (R.external.collar (Fin.cast he.symm (Fin.castSucc j)) p) =
            shrinkHalfCollar hδ (G.external.collar j) p) ∧
        ∀ p, p ∈ halfCollarSource →
          η (R.external.collar (Fin.cast he.symm (Fin.last G.externalCount)) p) =
            φ (ULift.up ((1 + p.2.val 0 / 2) • (p.1.1 : ℂ)), p.1.2) := by
  obtain ⟨ψ, h3, hI, L, η, R, -, hLkind, hconn, hη, hrange, hbij, hpos, -, -, he, δ, hδ, hδ1,
    -, -, -, -, -, -, hold, hnew⟩ := exists_relativeRawFibreExcision G ⟨0, G.components.count_pos⟩
  exact ⟨G.transportRegularFibreTube ψ h3 hI, G.transportRegularFibreTube_closedRadius ψ h3 hI,
    G.transportRegularFibreTube_interior ψ h3 hI, L, η, R, he, δ, hδ, hδ1, hLkind, hconn ‹_›, hη,
    hrange, hbij, hpos, hold, hnew⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
