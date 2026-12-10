module

public import DifferentialGeometry.Geometry.Collapse.StaticCounterexamples
public import DifferentialGeometry.Geometry.Collapse.ThresholdDisjunctive
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawGraphPresentationOfRimProduct
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Applications
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ThresholdDisjunctive

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Decomposition

theorem exists_graph_threshold_disj_of_rimProduct_bindings_of_rawGraph_or_nonnegativeSectional (K : ℕ) (A : ℝ → ℝ)
    (closedBinding : ∃ D : ClosedEarlyData, ∃ T : ClosedThresholds D,
      ∀ (R : ClosedRegister D T) (n : ℕ), max 2 R.later.tail ≤ n →
        ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
          (g : SmoothRiemannianMetric W.model W.Carrier),
          (∀ p, Curvature.CurvatureRadius.curvatureRadius g p ≠ ⊤) →
          closedCollapseHypotheses W g K A (closedCounterexampleRatio n) →
          ∃ Dc : ClosedDecompositionCertificate W, Dc.cert.RimProduct)
    (boundaryBinding : ∃ D : BoundaryEarlyData, ∃ T : BoundaryThresholds D,
      ∀ (R : BoundaryRegister D T) (n : ℕ), max 2 R.tail ≤ n →
        ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
          (g : SmoothRiemannianMetric W.model W.Carrier)
          (B : NearlyCuspidalBoundary W g K (boundaryCounterexampleRatio D.δStar n)),
          boundaryVolumeCollapsed W g (boundaryCounterexampleRatio D.δStar n) →
          Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled g K A (boundaryCounterexampleRatio D.δStar n) →
          ∃ E : Geometrization.GraphPresentation.BoundaryTori W B.count,
            (∃ Dc : DecompositionCertificate W E, Dc.RimProduct) ∧
            ∀ i, Set.range (E.torusMap i) = B.component i)
    (consumer : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ}
      {E : Geometrization.GraphPresentation.BoundaryTori W n} (D : DecompositionCertificate W E), D.RimProduct →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelow g' 0)) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        staticCollapseHypotheses W g K A w₀ →
          Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
            (W.model.boundary W.Carrier = ∅ ∧
              ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
                G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) := by
  obtain ⟨Dc, Tc, hcb⟩ := closedBinding
  obtain ⟨Rc⟩ := exists_closedRegister Dc Tc
  obtain ⟨Db, Tb, hbb⟩ := boundaryBinding
  obtain ⟨Rb⟩ := exists_boundaryRegister Db Tb
  refine exists_graph_threshold_disj_of_closed_disj
    (LongTime.Collapse.exists_closed_graph_threshold_disj_of_finite_scales_disj
      ⟨closedCounterexampleRatio (max 2 Rc.later.tail), closedCounterexampleRatio_pos (by omega),
        closedCounterexampleRatio_lt_volume _,
        LongTime.Collapse.finite_scales_disj_of_raw_or_aux_nonneg fun W _ g hfin hcol => ?_⟩)
    ⟨boundaryCounterexampleRatio Db.δStar (max 2 Rb.tail),
      boundaryCounterexampleRatio_pos Db.δStar_pos (by omega),
      boundaryCounterexampleRatio_lt_volume _ _, fun W _ g B hvol hder => ?_⟩
  · obtain ⟨C, hC⟩ := hcb Rc _ le_rfl W g hfin hcol
    exact consumer W C.cert hC
  · obtain ⟨E, ⟨C, hC⟩, -⟩ := hbb Rb _ le_rfl W g B hvol hder
    exact exists_boundary_presentation_of_rimProduct_of_certificatePresentation consumer W B C hC

theorem exists_graph_threshold_disj_of_rimProduct_bindings_of_steps (K : ℕ) (A : ℝ → ℝ)
    (hL1 : ∀ {W : CompactCarrier.{u}} (C : BallHandleCycle W), C.RimProduct →
      (∀ k, range (C.ball k).map ⊆ (W.interior : Set W.Carrier)) →
      Nonempty (solidTorusCarrier.{u}.Carrier ≃ₘ⟮solidTorusCarrier.{u}.model, 𝓡∂ 3⟯
        C.union.Piece))
    (hS5 : ∀ {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
      (D : DecompositionCertificate W E) [ConnectedSpace W.Carrier],
      (∀ k C, D.vertex k ≠ .closedZero C) → ∀ c : Fin D.sphereSeamCount,
      ∃ (X : SphereCutCapped W (D.sphereSeam c) E) (DQ : X.Q.Components), ∀ i : Fin DQ.count,
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)) ∨
        Nonempty ((DifferentialGeometry.Topology.componentCarrier X.Q DQ i).Carrier ≃ₘ⟮
          (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).model, 𝓡 3⟯ projectiveThreeSpaceLift.{u}.Carrier) ∨
        ∃ D' : DecompositionCertificate (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)
            (X.componentTori DQ i),
          D'.sphereSeamCount < D.sphereSeamCount ∧
          D'.badVertexCount ≤ (D.badVertexSet.filter fun k => ∀ b, k ≠ D.sphereSide c b).card ∧
          (∀ k C, D'.vertex k ≠ .closedZero C) ∧
          (D.RimProduct → D'.RimProduct))
    (hN2 : ∀ {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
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
          (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).model, 𝓡 3⟯ projectiveThreeSpaceLift.{u}.Carrier) ∨
        ∃ D' : DecompositionCertificate (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)
            (X.componentTori DQ i),
          D'.sphereSeamCount = 0 ∧ D'.badVertexCount < D.badVertexCount ∧
          (∀ k C, D'.vertex k ≠ .closedZero C) ∧ (D.RimProduct → D'.RimProduct))
    (hN3 : ∀ {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
      (D : DecompositionCertificate W E) [ConnectedSpace W.Carrier],
      (∀ k C, D.vertex k ≠ .closedZero C) → D.sphereSeamCount = 0 →
      ∀ {k : Fin D.vertexCount}, k ∈ D.badVertexSet →
      ∀ {P : PieceEmbedding W}
        {e : (ClosureSphere.{u} × Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), 𝓡∂ 3⟯ P.Piece},
      D.vertex k = .slim P (.sphereInterval e) →
      ∃ (S : SphereSeam W) (X : SphereCutCapped W S E) (DQ : X.Q.Components), ∀ i : Fin DQ.count,
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)) ∨
        Nonempty ((DifferentialGeometry.Topology.componentCarrier X.Q DQ i).Carrier ≃ₘ⟮
          (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).model, 𝓡 3⟯ projectiveThreeSpaceLift.{u}.Carrier) ∨
        ∃ D' : DecompositionCertificate (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)
            (X.componentTori DQ i),
          D'.sphereSeamCount = 0 ∧ D'.badVertexCount < D.badVertexCount ∧
          (∀ k C, D'.vertex k ≠ .closedZero C) ∧ (D.RimProduct → D'.RimProduct))
    (hA4 : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
      {S : SphereSeam W} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
      (X : SphereCutCapped W S E) (DQ : X.Q.Components), DQ.count = 2 →
      (∀ i, Geometrization.GraphPresentation.RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)) →
      Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W))
    (hA3 : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
      {S : SphereSeam W} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
      (X : SphereCutCapped W S E) (DQ : X.Q.Components), DQ.count = 1 →
      (∀ i, Geometrization.GraphPresentation.RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)) →
      Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W))
    (closedBinding : ∃ D : ClosedEarlyData, ∃ T : ClosedThresholds D,
      ∀ (R : ClosedRegister D T) (n : ℕ), max 2 R.later.tail ≤ n →
        ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
          (g : SmoothRiemannianMetric W.model W.Carrier),
          (∀ p, Curvature.CurvatureRadius.curvatureRadius g p ≠ ⊤) →
          closedCollapseHypotheses W g K A (closedCounterexampleRatio n) →
          ∃ Dc : ClosedDecompositionCertificate W, Dc.cert.RimProduct)
    (boundaryBinding : ∃ D : BoundaryEarlyData, ∃ T : BoundaryThresholds D,
      ∀ (R : BoundaryRegister D T) (n : ℕ), max 2 R.tail ≤ n →
        ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
          (g : SmoothRiemannianMetric W.model W.Carrier)
          (B : NearlyCuspidalBoundary W g K (boundaryCounterexampleRatio D.δStar n)),
          boundaryVolumeCollapsed W g (boundaryCounterexampleRatio D.δStar n) →
          Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled g K A (boundaryCounterexampleRatio D.δStar n) →
          ∃ E : Geometrization.GraphPresentation.BoundaryTori W B.count,
            (∃ Dc : DecompositionCertificate W E, Dc.RimProduct) ∧
            ∀ i, Set.range (E.torusMap i) = B.component i) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        staticCollapseHypotheses W g K A w₀ →
          Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
            (W.model.boundary W.Carrier = ∅ ∧
              ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
                G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) :=
  exists_graph_threshold_disj_of_rimProduct_bindings_of_rawGraph_or_nonnegativeSectional K A closedBinding boundaryBinding
    fun W _ _ _ D hprod => exists_rawGraphPresentation_or_aux_nonneg_of_certificate_of_rimProduct_of_steps
      hL1 hS5 hN2 hN3 hA4 hA3 W D hprod

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Decomposition
