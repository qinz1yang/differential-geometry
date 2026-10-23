import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.AssemblyFC42Final
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Closure.RowSFR

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem nonempty_rawGraphPresentation_of_fc41_row_SFR
    (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ} {E : BoundaryTori W n}
    (D : DecompositionCertificate W E) (hnz : ∀ k C, D.vertex k ≠ .closedZero C)
    (hprod : D.RimProduct) : Nonempty (RawGraphPresentation W) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hS5, hN2, hN3, hA4, hA3, hL1, -⟩ := fc41_row_SFR.{u}
  exact nonempty_rawGraphPresentation_of_rimProduct_of_steps hL1 hS5 hN2 hN3 hA4 hA3 W D hnz hprod

theorem exists_rawGraphPresentation_or_aux_nonneg_of_fc41_row_SFR
    (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ} {E : BoundaryTori W n}
    (D : DecompositionCertificate W E) (hprod : D.RimProduct) :
    Nonempty (RawGraphPresentation W) ∨
      (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
        DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelow g' 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hS5, hN2, hN3, hA4, hA3, hL1, -⟩ := fc41_row_SFR.{u}
  exact exists_rawGraphPresentation_or_aux_nonneg_of_certificate_of_rimProduct_of_steps
    hL1 hS5 hN2 hN3 hA4 hA3 W D hprod

theorem exists_rawGraphPresentation_or_closedGeometric_of_fc41_row_SFR
    (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ} {E : BoundaryTori W n}
    (D : DecompositionCertificate W E) (hprod : D.RimProduct) :
    Nonempty (RawGraphPresentation W) ∨
      (W.model.boundary W.Carrier = ∅ ∧
        ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
          G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := fc41_row_SFR.{u}
  exact h9 W (exists_rawGraphPresentation_or_aux_nonneg_of_fc41_row_SFR W D hprod)

theorem exists_rawGraphPresentation_of_circleBundle_of_fc41_row_SFR (W : CompactCarrier.{u})
    [ConnectedSpace W.Carrier] (hW : W.model.boundary W.Carrier = ∅) (p : W.Carrier → Circle)
    (hp : ContMDiff W.model (𝓡 1) ∞ p) (hsub : ∀ x, Surjective (mfderiv W.model (𝓡 1) p x))
    (hfibre : (∃ f : Torus → W.Carrier, IsSmoothEmbedding torusModel W.model ∞ f ∧
        range f = p ⁻¹' {1}) ∨
      ∃ f : ClosureSphere.{u} → W.Carrier, IsSmoothEmbedding (𝓡 2) W.model ∞ f ∧
        range f = p ⁻¹' {1}) :
    Nonempty (RawGraphPresentation W) := by
  obtain ⟨-, -, -, -, -, h6, -, -, -, h10, h11, -⟩ := fc41_row_SFR.{u}
  rcases hfibre with ⟨f, hf, hr⟩ | ⟨f, hf, hr⟩
  · exact h10 W hW p hp hsub f hf hr
  · exact h6 W (h11 W hW p hp hsub f hf hr)

theorem fc41_row_edgeCirclePiece_raw_SFR {W : CompactCarrier.{u}} (P : EdgeCirclePiece W) :
    ∃ X : CompactCarrier.{u}, Nonempty (RawGraphPresentation X) ∧
      Nonempty (X.Carrier ≃ₘ⟮X.model, 𝓡∂ 3⟯ P.piece.Piece) := by
  obtain ⟨-, -, -, h4, -, -, -, -, -, -, -, -, -, -, -, -, -, h18⟩ := fc41_row_SFR.{u}
  obtain ⟨G, -⟩ := h4 (W := solidTorusCarrier.{u})
    ⟨Diffeomorph.refl solidTorusCarrier.{u}.model solidTorusCarrier.{u}.Carrier ∞⟩
  exact ⟨solidTorusCarrier.{u}, ⟨G⟩, h18 P⟩

theorem fc41_row_regularCut_solidTorus_or_twisted_SFR {W : CompactCarrier.{u}} {n : ℕ}
    {E : BoundaryTori W n} (D : RegularCutData W E)
    (h : ∀ j,
      Nonempty (solidTorusCarrier.{u}.Carrier ≃ₘ⟮solidTorusCarrier.{u}.model, 𝓡∂ 3⟯
        (D.piece j).Piece) ∨
      Nonempty (mobiusBundleCarrier.{u}.Carrier ≃ₘ⟮mobiusBundleCarrier.{u}.model, 𝓡∂ 3⟯
        (D.piece j).Piece)) :
    Nonempty (RawGraphPresentation W) := by
  obtain ⟨-, h2, -, h4, h5, -⟩ := fc41_row_SFR.{u}
  refine h2 D fun j => ?_
  rcases h j with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · obtain ⟨G, -⟩ := h4 (W := solidTorusCarrier.{u})
      ⟨Diffeomorph.refl solidTorusCarrier.{u}.model solidTorusCarrier.{u}.Carrier ∞⟩
    exact ⟨solidTorusCarrier.{u}, ⟨G⟩, ⟨e⟩⟩
  · obtain ⟨G, -⟩ := h5 (W := mobiusBundleCarrier.{u})
      ⟨Diffeomorph.refl mobiusBundleCarrier.{u}.model mobiusBundleCarrier.{u}.Carrier ∞⟩
    exact ⟨mobiusBundleCarrier.{u}, ⟨G⟩, ⟨e⟩⟩

theorem fc41_row_torusPresentation_solidTorus_or_twisted_SFR {W : CompactCarrier.{u}}
    (T : TorusPresentation W)
    (h : ∀ i,
      Nonempty (solidTorusCarrier.{u}.Carrier ≃ₘ⟮solidTorusCarrier.{u}.model,
        (T.Component i).model⟯ (T.Component i).Carrier) ∨
      Nonempty (mobiusBundleCarrier.{u}.Carrier ≃ₘ⟮mobiusBundleCarrier.{u}.model,
        (T.Component i).model⟯ (T.Component i).Carrier)) :
    Nonempty (RawGraphPresentation W) := by
  obtain ⟨h1, -, -, h4, h5, -⟩ := fc41_row_SFR.{u}
  refine h1 T fun i => ?_
  rcases h i with he | he
  · obtain ⟨G, -⟩ := h4 he
    exact ⟨G⟩
  · obtain ⟨G, -⟩ := h5 he
    exact ⟨G⟩

theorem fc41_row_connectedSum_cyclic_SFR (G₁ G₂ : SphericalSpaceFormGroup)
    [IsCyclic G₁.group] [IsCyclic G₂.group] :
    Nonempty (RawGraphPresentation (NoCuts.carrier
      (connectedSum G₁.manifold.ulift.{0, u} G₂.manifold.ulift.{0, u}))) := by
  obtain ⟨-, -, h3, -, -, -, -, h8, -⟩ := fc41_row_SFR.{u}
  exact h3 _ _ (h8 G₁) (h8 G₂)

theorem fc41_row_connectedSum_projective_sphereTwoTimesCircle_SFR :
    Nonempty (RawGraphPresentation (NoCuts.carrier
      (connectedSum projectiveThreeSpaceLift.{u} sphereTwoTimesCircleLift.ulift.{0, u}))) := by
  obtain ⟨-, -, h3, -, -, h6, h7, -⟩ := fc41_row_SFR.{u}
  refine h3 _ _ ?_ ?_
  · obtain ⟨G, -⟩ := h7 (W := NoCuts.carrier projectiveThreeSpaceLift.{u})
      ⟨Diffeomorph.refl _ _ ∞⟩
    exact ⟨G⟩
  · exact h6 (NoCuts.carrier sphereTwoTimesCircleLift.ulift.{0, u})
      ⟨sphereTwoTimesCircleUliftProduct.{u}.trans
        ((uliftDiffeomorph (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).symm.prodCongr
          sphereOneDiffeomorphCircle.symm)⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
