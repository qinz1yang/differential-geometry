module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CollarGermAdapter
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.BoundaryTori
public import DifferentialGeometry.Topology.Connected.ClosedCover
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

def reindexBoundaryTori {C : CompactCarrier.{u}} {n m : ℕ} (B : Geometrization.GraphPresentation.BoundaryTori C m)
    (σ : Fin n ≃ Fin m) : Geometrization.GraphPresentation.BoundaryTori C n where
  collar l := B.collar (σ l)
  source_eq l := B.source_eq (σ l)
  boundary_zero l t := B.boundary_zero (σ l) t
  disjoint _ _ h := B.disjoint (σ.injective.ne h)

theorem reindexBoundaryTori_collar {C : CompactCarrier.{u}} {n m : ℕ} (B : Geometrization.GraphPresentation.BoundaryTori C m)
    (σ : Fin n ≃ Fin m) (l : Fin n) : (reindexBoundaryTori B σ).collar l = B.collar (σ l) := rfl

theorem exists_elementary_subCollar_of_boundaryTori {C : CompactCarrier.{u}} {m : ℕ}
    (P : Geometrization.GraphPresentation.BoundaryTori C m) (hP : C.model.boundary C.Carrier = P.image)
    (E : ElementaryPresentation C) :
    ∃ (E' : ElementaryPresentation C) (σ : Fin E'.toTorus.externalCount ≃ Fin m)
      (ψ : Fin E'.toTorus.externalCount → (Torus ≃ₘ⟮torusModel, torusModel⟯ Torus)) (δ : ℝ),
      0 < δ ∧ ∀ l p, p ∈ halfCollarSource → p.2.val 0 < δ →
        E'.toTorus.external.collar l p = P.collar (σ l) (ψ l p.1, p.2) := by
  obtain ⟨σ, ψ, h₀⟩ := Geometrization.GraphPresentation.BoundaryTori.exists_equiv_torusMap_eq_comp_of_boundary_eq_image E.toTorus.external P
    E.toTorus.external_exhausted hP
  obtain ⟨δ, hδ, Φ, hΦ, hagree⟩ := E.exists_transport_subCollar (reindexBoundaryTori P σ) rfl ψ
    (fun i t => h₀ i t)
  exact ⟨E.transport Φ hΦ, σ, ψ, δ, hδ, fun l p hp hlt => hagree l p hp hlt⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
