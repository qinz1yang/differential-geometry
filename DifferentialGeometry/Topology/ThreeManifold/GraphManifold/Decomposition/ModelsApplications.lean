module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Certificate
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Order.Notation

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem Vertex.rawPiece_of_torusFaced {W : CompactCarrier.{u}} (v : Vertex W)
    (hv : (∃ P e, v = .zero P (.solidTorus e)) ∨ (∃ P e, v = .zero P (.twistedIBundle e)) ∨
      (∃ P e, v = .slim P (.torusInterval e)) ∨ (∃ P e, v = .cuspCore P e)) :
    ∃ X : CompactCarrier.{u}, Nonempty (Geometrization.GraphPresentation.RawGraphPresentation X) ∧
      Nonempty (X.Carrier ≃ₘ⟮X.model, 𝓡∂ 3⟯ v.piece.Piece) := by
  rcases hv with ⟨P, e, rfl⟩ | ⟨P, e, rfl⟩ | ⟨P, e, rfl⟩ | ⟨P, e, rfl⟩
  · exact ⟨solidTorusCarrier.{u}, ⟨solidTorusRawPresentation.{u}⟩, ⟨e⟩⟩
  · exact ⟨mobiusBundleCarrier.{u}, ⟨twistedIBundleRawPresentation.{u}⟩, ⟨e⟩⟩
  · exact rawPiece_of_torusInterval P.toPieceFold e
  · exact rawPiece_of_torusInterval P.toPieceFold e

namespace DecompositionCertificate

variable {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} (D : DecompositionCertificate W E)

theorem orient_endDisk_subset_face (h : Fin D.handleCount) (σ b : Bool) :
    ((D.handle h).orient σ).endDisk b ⊆ D.face (D.handleFace h (xor b σ)) := by
  rw [EdgeHandle.orient_endDisk]
  exact D.handleEnd_face h (xor b σ)

theorem orient_range_eq (h : Fin D.handleCount) (σ : Bool) :
    range ((D.handle h).orient σ).map = range (D.handle h).map :=
  EdgeHandle.orient_range σ (D.handle h)

end DecompositionCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
