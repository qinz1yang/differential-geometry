module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SphericalSpaceFormGraphPresentation
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SphereProductGraphPresentation
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeCircleSolidTorus
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1Cycle
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.NormSphereCutProjective
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutRelNonsepApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutRelSepApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ProjectiveLens
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ThresholdDisjunctive

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Presentation

theorem row :
    (∀ {W : CompactCarrier.{u}} (T : TorusPresentation W),
      (∀ i, Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (T.Component i))) →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W)) ∧
    (∀ {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} (D : RegularCutData W E),
      (∀ j, ∃ X : CompactCarrier.{u}, Nonempty (Geometrization.GraphPresentation.RawGraphPresentation X) ∧
        Nonempty (X.Carrier ≃ₘ⟮X.model, 𝓡∂ 3⟯ (D.piece j).Piece)) →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W)) ∧
    (∀ M N : ConnectedClosedOrientedManifold.{u} 3,
      Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier M)) →
      Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier N)) →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier (connectedSum M N)))) ∧
    (∀ {W : CompactCarrier.{u}},
      Nonempty (solidTorusCarrier.{u}.Carrier ≃ₘ⟮solidTorusCarrier.{u}.model, W.model⟯ W.Carrier) →
        ∃ G : Geometrization.GraphPresentation.RawGraphPresentation W,
          G.components.count = 1 ∧ G.pairing.count = 0 ∧ G.externalCount = 1) ∧
    (∀ {W : CompactCarrier.{u}},
      Nonempty (mobiusBundleCarrier.{u}.Carrier ≃ₘ⟮mobiusBundleCarrier.{u}.model, W.model⟯
        W.Carrier) →
        ∃ G : Geometrization.GraphPresentation.RawGraphPresentation W,
          G.components.count = 1 ∧ G.pairing.count = 0 ∧ G.externalCount = 1) ∧
    (∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier],
      Nonempty (W.Carrier ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ SphereTwoTimesCircle) →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W)) ∧
    (∀ {W : CompactCarrier.{u}},
      Nonempty (W.Carrier ≃ₘ⟮W.model, 𝓡 3⟯ projectiveThreeSpaceLift.{u}.Carrier) →
        ∃ G : Geometrization.GraphPresentation.RawGraphPresentation W,
          G.components.count = 2 ∧ G.pairing.count = 1 ∧ G.externalCount = 0) ∧
    (∀ (G : SphericalSpaceFormGroup) [IsCyclic G.group],
      Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier G.manifold.ulift.{0, u}))) ∧
    (∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier],
      (Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
        (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
          DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelow g' 0)) →
      Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
        (W.model.boundary W.Carrier = ∅ ∧
          ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
            G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean)) ∧
    (∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier], W.model.boundary W.Carrier = ∅ →
      ∀ p : W.Carrier → Circle, ContMDiff W.model (𝓡 1) ∞ p →
      (∀ x, Surjective (mfderiv W.model (𝓡 1) p x)) →
      ∀ f : Torus → W.Carrier, IsSmoothEmbedding torusModel W.model ∞ f →
      range f = p ⁻¹' {1} → Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W)) ∧
    (∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier], W.model.boundary W.Carrier = ∅ →
      ∀ p : W.Carrier → Circle, ContMDiff W.model (𝓡 1) ∞ p →
      (∀ x, Surjective (mfderiv W.model (𝓡 1) p x)) →
      ∀ f : ClosureSphere.{u} → W.Carrier, IsSmoothEmbedding (𝓡 2) W.model ∞ f →
      range f = p ⁻¹' {1} →
        Nonempty (W.Carrier ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ SphereTwoTimesCircle)) ∧
    (∀ {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
      (D : DecompositionCertificate W E) [ConnectedSpace W.Carrier],
      (∀ k C, D.vertex k ≠ .closedZero C) → ∀ c : Fin D.sphereSeamCount,
      ∃ (X : SphereCutCapped W (D.sphereSeam c) E) (DQ : X.Q.Components), ∀ i : Fin DQ.count,
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)) ∨
        Nonempty ((DifferentialGeometry.Topology.componentCarrier X.Q DQ i).Carrier ≃ₘ⟮
          (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).model, 𝓡 3⟯
            projectiveThreeSpaceLift.{u}.Carrier) ∨
        ∃ D' : DecompositionCertificate (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)
            (X.componentTori DQ i),
          D'.sphereSeamCount < D.sphereSeamCount ∧
          D'.badVertexCount ≤ (D.badVertexSet.filter fun k => ∀ b, k ≠ D.sphereSide c b).card ∧
          (∀ k C, D'.vertex k ≠ .closedZero C) ∧
          (D.RimProduct → D'.RimProduct)) ∧
    (∀ {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
      (D : DecompositionCertificate W E) [ConnectedSpace W.Carrier],
      (∀ k C, D.vertex k ≠ .closedZero C) → D.sphereSeamCount = 0 →
      ∀ {k : Fin D.vertexCount}, k ∈ D.badVertexSet →
      ∀ {P : PieceEmbedding W}
        {c : OrientedBallChart projectiveThreeSpaceLift.{u}.toClosedOrientedManifold}
        {f : P.Piece → projectiveThreeSpaceLift.{u}.Carrier}
        {hf : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f}
        {hr : range f = {x | x ∉ c.chart '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1}},
      D.vertex k = .zero P (.puncturedRP3 c f hf hr) →
      ∃ (S : SphereSeam W) (X : SphereCutCapped W S E) (DQ : X.Q.Components), ∀ i : Fin DQ.count,
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)) ∨
        Nonempty ((DifferentialGeometry.Topology.componentCarrier X.Q DQ i).Carrier ≃ₘ⟮
          (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).model, 𝓡 3⟯
            projectiveThreeSpaceLift.{u}.Carrier) ∨
        ∃ D' : DecompositionCertificate (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)
            (X.componentTori DQ i),
          D'.sphereSeamCount = 0 ∧ D'.badVertexCount < D.badVertexCount ∧
          (∀ k C, D'.vertex k ≠ .closedZero C) ∧ (D.RimProduct → D'.RimProduct)) ∧
    (∀ {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
      (D : DecompositionCertificate W E) [ConnectedSpace W.Carrier],
      (∀ k C, D.vertex k ≠ .closedZero C) → D.sphereSeamCount = 0 →
      ∀ {k : Fin D.vertexCount}, k ∈ D.badVertexSet →
      ∀ {P : PieceEmbedding W}
        {e : (ClosureSphere.{u} × Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), 𝓡∂ 3⟯ P.Piece},
      D.vertex k = .slim P (.sphereInterval e) →
      ∃ (S : SphereSeam W) (X : SphereCutCapped W S E) (DQ : X.Q.Components), ∀ i : Fin DQ.count,
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)) ∨
        Nonempty ((DifferentialGeometry.Topology.componentCarrier X.Q DQ i).Carrier ≃ₘ⟮
          (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).model, 𝓡 3⟯
            projectiveThreeSpaceLift.{u}.Carrier) ∨
        ∃ D' : DecompositionCertificate (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)
            (X.componentTori DQ i),
          D'.sphereSeamCount = 0 ∧ D'.badVertexCount < D.badVertexCount ∧
          (∀ k C, D'.vertex k ≠ .closedZero C) ∧ (D.RimProduct → D'.RimProduct)) ∧
    (∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
      {S : SphereSeam W} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
      (X : SphereCutCapped W S E) (DQ : X.Q.Components), DQ.count = 2 →
      (∀ i, Geometrization.GraphPresentation.RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)) →
      Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W)) ∧
    (∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
      {S : SphereSeam W} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
      (X : SphereCutCapped W S E) (DQ : X.Q.Components), DQ.count = 1 →
      (∀ i, Geometrization.GraphPresentation.RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)) →
      Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W)) ∧
    (∀ {W : CompactCarrier.{u}} (C : BallHandleCycle W), C.RimProduct →
      (∀ k, range (C.ball k).map ⊆ (W.interior : Set W.Carrier)) →
      Nonempty (solidTorusCarrier.{u}.Carrier ≃ₘ⟮solidTorusCarrier.{u}.model, 𝓡∂ 3⟯
        C.union.Piece)) ∧
    (∀ {W : CompactCarrier.{u}} (P : EdgeCirclePiece W),
      Nonempty (solidTorusCarrier.{u}.Carrier ≃ₘ⟮solidTorusCarrier.{u}.model, 𝓡∂ 3⟯
        P.piece.Piece)) :=
  ⟨fun T R => exists_rawGraphPresentation_of_rawPieces T fun i => (R i).some,
    fun D h => exists_rawGraphPresentation_of_regularCutData D h,
    fun M N G H => rawGraphPresentation_connectedSum M N G.some H.some,
    fun ⟨e⟩ => exists_rawGraphPresentation_of_solidTorus_diffeomorph e,
    fun ⟨e⟩ => exists_rawGraphPresentation_of_twistedIBundle_diffeomorph e,
    fun W _ ⟨e⟩ => Geometrization.exists_rawGraphPresentation_of_sphereTwoTimesCircle_diffeomorph W e,
    fun ⟨e⟩ => exists_rawGraphPresentation_of_projectiveThreeSpaceLift_diffeomorph e,
    fun G _ => DifferentialGeometry.Topology.ThreeManifold.Geometrization.rawGraphPresentation_of_sphericalSpaceForm_cyclic G,
    fun W _ h =>
      DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.raw_or_closedGeometric_of_raw_or_aux_nonneg W h,
    fun W _ hW p hp hsub f hf hr =>
      exists_rawGraphPresentation_of_torusBundle W hW p hp hsub f hf hr,
    fun W _ hW p hp hsub f hf hr =>
      exists_sphereTwoTimesCircle_of_sphereBundle W hW p hp hsub f hf hr,
    DecompositionCertificate.exists_sphereRecursionStep,
    DecompositionCertificate.exists_internalSphereCut_puncturedRP3,
    DecompositionCertificate.exists_internalSphereCut_sphereInterval,
    exists_rawGraphPresentation_of_sphereCut_separating,
    fun W _ => exists_rawGraphPresentation_of_sphereCut_nonseparating W,
    exists_solidTorus_of_ballHandleCycle_of_rimProduct,
    exists_solidTorus_of_edgeCirclePiece⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Presentation
