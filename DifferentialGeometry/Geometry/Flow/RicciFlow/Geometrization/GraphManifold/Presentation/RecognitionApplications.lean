import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawGraphPresentationOfRimProduct
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Presentation.Recognition
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TorusBundleRawApplications
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Theorem

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem nonempty_rawGraphPresentation_of_rimProduct_of_noClosedZeroVertex
    (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ} {E : BoundaryTori W n}
    (D : DecompositionCertificate W E) (hnz : ∀ k C, D.vertex k ≠ .closedZero C)
    (hprod : D.RimProduct) : Nonempty (RawGraphPresentation W) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hS5, hN2, hN3, hA4, hA3, hL1, -⟩ := row.{u}
  exact nonempty_rawGraphPresentation_of_rimProduct_of_steps hL1 hS5 hN2 hN3 hA4 hA3 W D hnz hprod

theorem exists_rawGraphPresentation_or_closedGeometric_of_rimProduct
    (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ} {E : BoundaryTori W n}
    (D : DecompositionCertificate W E) (hprod : D.RimProduct) :
    Nonempty (RawGraphPresentation W) ∨
      (W.model.boundary W.Carrier = ∅ ∧
        ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
          G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := row.{u}
  exact h9 W (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.exists_rawGraphPresentation_or_aux_nonneg_of_certificate_of_rimProduct W D hprod)

theorem row_edgeCirclePiece_raw {W : CompactCarrier.{u}} (P : EdgeCirclePiece W) :
    ∃ X : CompactCarrier.{u}, Nonempty (RawGraphPresentation X) ∧
      Nonempty (X.Carrier ≃ₘ⟮X.model, 𝓡∂ 3⟯ P.piece.Piece) := by
  obtain ⟨-, -, -, h4, -, -, -, -, -, -, -, -, -, -, -, -, -, h18⟩ := row.{u}
  obtain ⟨G, -⟩ := h4 (W := solidTorusCarrier.{u})
    ⟨Diffeomorph.refl solidTorusCarrier.{u}.model solidTorusCarrier.{u}.Carrier ∞⟩
  exact ⟨solidTorusCarrier.{u}, ⟨G⟩, h18 P⟩

theorem row_regularCut_solidTorus_or_twisted {W : CompactCarrier.{u}} {n : ℕ}
    {E : BoundaryTori W n} (D : RegularCutData W E)
    (h : ∀ j,
      Nonempty (solidTorusCarrier.{u}.Carrier ≃ₘ⟮solidTorusCarrier.{u}.model, 𝓡∂ 3⟯
        (D.piece j).Piece) ∨
      Nonempty (mobiusBundleCarrier.{u}.Carrier ≃ₘ⟮mobiusBundleCarrier.{u}.model, 𝓡∂ 3⟯
        (D.piece j).Piece)) :
    Nonempty (RawGraphPresentation W) := by
  obtain ⟨-, h2, -, h4, h5, -⟩ := row.{u}
  refine h2 D fun j => ?_
  rcases h j with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · obtain ⟨G, -⟩ := h4 (W := solidTorusCarrier.{u})
      ⟨Diffeomorph.refl solidTorusCarrier.{u}.model solidTorusCarrier.{u}.Carrier ∞⟩
    exact ⟨solidTorusCarrier.{u}, ⟨G⟩, ⟨e⟩⟩
  · obtain ⟨G, -⟩ := h5 (W := mobiusBundleCarrier.{u})
      ⟨Diffeomorph.refl mobiusBundleCarrier.{u}.model mobiusBundleCarrier.{u}.Carrier ∞⟩
    exact ⟨mobiusBundleCarrier.{u}, ⟨G⟩, ⟨e⟩⟩

theorem row_torusPresentation_solidTorus_or_twisted {W : CompactCarrier.{u}}
    (T : TorusPresentation W)
    (h : ∀ i,
      Nonempty (solidTorusCarrier.{u}.Carrier ≃ₘ⟮solidTorusCarrier.{u}.model,
        (T.Component i).model⟯ (T.Component i).Carrier) ∨
      Nonempty (mobiusBundleCarrier.{u}.Carrier ≃ₘ⟮mobiusBundleCarrier.{u}.model,
        (T.Component i).model⟯ (T.Component i).Carrier)) :
    Nonempty (RawGraphPresentation W) := by
  obtain ⟨h1, -, -, h4, h5, -⟩ := row.{u}
  refine h1 T fun i => ?_
  rcases h i with he | he
  · obtain ⟨G, -⟩ := h4 he
    exact ⟨G⟩
  · obtain ⟨G, -⟩ := h5 he
    exact ⟨G⟩

theorem row_connectedSum_cyclic (G₁ G₂ : SphericalSpaceFormGroup)
    [IsCyclic G₁.group] [IsCyclic G₂.group] :
    Nonempty (RawGraphPresentation (NoCuts.carrier
      (connectedSum G₁.manifold.ulift.{0, u} G₂.manifold.ulift.{0, u}))) := by
  obtain ⟨-, -, h3, -, -, -, -, h8, -⟩ := row.{u}
  exact h3 _ _ (h8 G₁) (h8 G₂)

theorem row_connectedSum_projective_sphereTwoTimesCircle :
    Nonempty (RawGraphPresentation (NoCuts.carrier
      (connectedSum projectiveThreeSpaceLift.{u} sphereTwoTimesCircleLift.ulift.{0, u}))) := by
  obtain ⟨-, -, h3, -, -, h6, h7, -⟩ := row.{u}
  refine h3 _ _ ?_ ?_
  · obtain ⟨G, -⟩ := h7 (W := NoCuts.carrier projectiveThreeSpaceLift.{u})
      ⟨Diffeomorph.refl _ _ ∞⟩
    exact ⟨G⟩
  · exact h6 (NoCuts.carrier sphereTwoTimesCircleLift.ulift.{0, u})
      ⟨sphereTwoTimesCircleUliftProduct.{u}.trans
        ((uliftDiffeomorph (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).symm.prodCongr
          sphereOneDiffeomorphCircle.symm)⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
