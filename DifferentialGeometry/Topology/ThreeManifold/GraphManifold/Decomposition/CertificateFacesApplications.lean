module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CertificateFaces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CertificateSides

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DecompositionCertificate

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} (D : DecompositionCertificate W E)

theorem faceModel_handleFace_eq_inl (h : Fin D.handleCount) (b : Bool) :
    ∃ φ, D.faceModel (D.handleFace h b) = Sum.inl φ := by
  rcases hφ : D.faceModel (D.handleFace h b) with φ | φ
  · exact ⟨φ, rfl⟩
  · exact absurd rfl (D.handleFace_ne_of_torus (D.handleFace_kind h b) φ h b)

theorem face_subset_region_of_torus {f : Fin D.faceCount} (hf : D.faceKind f = .partitioned)
    (φ : D.face f ≃ₜ Circle × Circle) : D.face f ⊆ D.circ.region := by
  obtain ⟨j, hj, hface, -⟩ := D.exists_loop_eq_face_of_torus hf φ
  intro x hx
  have hloop : x ∈ D.face f ∩ D.circ.region := by
    rw [D.face_region_inter f hf]
    exact Or.inr (mem_iUnion₂.2 ⟨j, hj, hface ▸ hx⟩)
  exact hloop.2

theorem disjoint_roundingSupport_externalCollar (k : Fin D.circ.cornerCount) (i : Fin n) :
    Disjoint (D.circ.roundingSupport k) (E.collar i).target :=
  (D.disjoint_roundingSupport_externalCollarSet k).mono_right
    (subset_iUnion (fun i => (E.collar i).target) i)

theorem disjoint_roundingSupport_torusSeamCollar (k : Fin D.circ.cornerCount)
    (c : Fin D.torusSeamCount) :
    Disjoint (D.circ.roundingSupport k) (D.torusSeam c).collar.target :=
  (D.disjoint_roundingSupport_torusCollarSet k).mono_right
    (subset_iUnion (fun c => (D.torusSeam c).collar.target) c)

theorem halfCollar_disjoint_sphereSupport_of_none {c : Fin D.torusSeamCount} {b : Bool}
    (hc : D.torusSide c b = none) :
    Disjoint ((D.torusSeam c).collar '' signedHalfSource b) D.sphereSupport :=
  (D.disjoint_sphereSupport_region.symm).mono_left
    (fun _ ⟨_p, hp, hpx⟩ => hpx ▸ D.collar_mem_region_of_torusSide_eq_none hc hp)

end DecompositionCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
