import DifferentialGeometry.Geometry.Collapse.StaticCounterexamples
import DifferentialGeometry.Geometry.Collapse.ThresholdDisjunctive
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Certificate
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Theorem
import DifferentialGeometry.Geometry.Collapse.AssemblyBindingThresholds

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Collapse.Assembly
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem boundary_graph_threshold_of_sequence_binding_of_consumer_BQ (K : ℕ) (A : ℝ → ℝ)
    {δStar : ℝ} (hδ : 0 < δStar)
    (hseq : ∀ (W : ℕ → CompactCarrier.{u}) [∀ n, ConnectedSpace (W n).Carrier]
      (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
      (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δStar (n + 1))),
      (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δStar (n + 1)) ∧
        curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δStar (n + 1))) →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ E : BoundaryTori (W n) (B n).count,
        Nonempty (DecompositionCertificate (W n) E) ∧
        ∀ i, Set.range (E.torusMap i) = (B n).component i)
    (consumer : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ}
      {E : BoundaryTori W n}, DecompositionCertificate W E →
        Nonempty (RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelow g' 0)) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier)
        (B : NearlyCuspidalBoundary W g K w₀),
        boundaryVolumeCollapsed W g w₀ → curvatureDerivativesControlled g K A w₀ →
        ∃ G : RawGraphPresentation W,
          ∃ e : Fin B.count ≃ Fin G.externalCount,
            ∀ i, Set.range (G.external.torusMap (e i)) = B.component i := by
  by_contra hno
  obtain ⟨W, hW, g, B, hdata⟩ := exists_boundary_counterexample_sequence_of_no_threshold K A hδ
    (fun W _ _ B => ∃ G : RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
      ∀ i, Set.range (G.external.torusMap (e i)) = B.component i) hno
  obtain ⟨N, hN⟩ := @hseq W hW g B fun n => ⟨(hdata n).1, (hdata n).2.1⟩
  obtain ⟨E, ⟨Dc⟩, -⟩ := hN N le_rfl
  have := hW N
  exact (hdata N).2.2
    (exists_boundary_presentation_of_certificate_of_consumer consumer (W N) (B N) Dc)

theorem boundary_graph_threshold_of_sequence_binding_rimProduct_BQ (K : ℕ) (A : ℝ → ℝ)
    {δStar : ℝ} (hδ : 0 < δStar)
    (hseq : ∀ (W : ℕ → CompactCarrier.{u}) [∀ n, ConnectedSpace (W n).Carrier]
      (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
      (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δStar (n + 1))),
      (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δStar (n + 1)) ∧
        curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δStar (n + 1))) →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ E : BoundaryTori (W n) (B n).count,
        (∃ Dc : DecompositionCertificate (W n) E, Dc.RimProduct) ∧
        ∀ i, Set.range (E.torusMap i) = (B n).component i)
    (consumer : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ}
      {E : BoundaryTori W n} (D : DecompositionCertificate W E), D.RimProduct →
        Nonempty (RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelow g' 0)) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier)
        (B : NearlyCuspidalBoundary W g K w₀),
        boundaryVolumeCollapsed W g w₀ → curvatureDerivativesControlled g K A w₀ →
        ∃ G : RawGraphPresentation W,
          ∃ e : Fin B.count ≃ Fin G.externalCount,
            ∀ i, Set.range (G.external.torusMap (e i)) = B.component i := by
  by_contra hno
  obtain ⟨W, hW, g, B, hdata⟩ := exists_boundary_counterexample_sequence_of_no_threshold K A hδ
    (fun W _ _ B => ∃ G : RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
      ∀ i, Set.range (G.external.torusMap (e i)) = B.component i) hno
  obtain ⟨N, hN⟩ := @hseq W hW g B fun n => ⟨(hdata n).1, (hdata n).2.1⟩
  obtain ⟨E, ⟨Dc, hDc⟩, -⟩ := hN N le_rfl
  have := hW N
  exact (hdata N).2.2
    (exists_boundary_presentation_of_rimProduct_of_consumer consumer (W N) (B N) Dc hDc)

theorem closed_graph_threshold_of_sequence_binding_rimProduct_BQ (K : ℕ) (A : ℝ → ℝ)
    (hseq : ∀ (W : ℕ → CompactCarrier.{u}) [∀ m, ConnectedSpace (W m).Carrier]
      (g : ∀ m, SmoothRiemannianMetric (W m).model (W m).Carrier),
      (∀ m, (∀ p, curvatureRadius (g m) p ≠ ⊤) ∧
        closedCollapseHypotheses (W m) (g m) K A (closedCounterexampleRatio (m + 2))) →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ Dc : ClosedDecompositionCertificate (W m), Dc.cert.RimProduct)
    (consumer : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ}
      {E : BoundaryTori W n} (D : DecompositionCertificate W E), D.RimProduct →
        Nonempty (RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelow g' 0)) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, curvatureRadius g p ≠ ⊤) → closedCollapseHypotheses W g K A w₀ →
        Nonempty (RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelow g' 0) := by
  by_contra hno
  obtain ⟨W, hW, g, hdata⟩ := exists_closed_standing_sequence_of_no_threshold K A
    (fun W => Nonempty (RawGraphPresentation W) ∨
      (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
        DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelow g' 0)) hno
  obtain ⟨N, hN⟩ := @hseq W hW g fun m => ⟨(hdata m).1, (hdata m).2.1⟩
  obtain ⟨Dc, hDc⟩ := hN N le_rfl
  have := hW N
  exact (hdata N).2.2.1 (consumer (W N) Dc.cert hDc)

theorem exists_graph_threshold_disj_of_rimProduct_sequence_bindings_BQ (K : ℕ) (A : ℝ → ℝ)
    (closedSeq : ∀ (W : ℕ → CompactCarrier.{u}) [∀ m, ConnectedSpace (W m).Carrier]
      (g : ∀ m, SmoothRiemannianMetric (W m).model (W m).Carrier),
      (∀ m, (∀ p, curvatureRadius (g m) p ≠ ⊤) ∧
        closedCollapseHypotheses (W m) (g m) K A (closedCounterexampleRatio (m + 2))) →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ Dc : ClosedDecompositionCertificate (W m), Dc.cert.RimProduct)
    (boundarySeq : ∃ δStar : ℝ, 0 < δStar ∧
      ∀ (W : ℕ → CompactCarrier.{u}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δStar (n + 1))),
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δStar (n + 1)) ∧
          curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δStar (n + 1))) →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ E : BoundaryTori (W n) (B n).count,
          (∃ Dc : DecompositionCertificate (W n) E, Dc.RimProduct) ∧
          ∀ i, Set.range (E.torusMap i) = (B n).component i)
    (consumer : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ}
      {E : BoundaryTori W n} (D : DecompositionCertificate W E), D.RimProduct →
        Nonempty (RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelow g' 0)) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        staticCollapseHypotheses W g K A w₀ →
          Nonempty (RawGraphPresentation W) ∨
            (W.model.boundary W.Carrier = ∅ ∧
              ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
                G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) := by
  obtain ⟨δStar, hδ, hbs⟩ := boundarySeq
  obtain ⟨wc, hwc, hwcl, hDI⟩ := closed_graph_threshold_of_sequence_binding_rimProduct_BQ K A
    closedSeq consumer
  exact exists_graph_threshold_disj_of_closed_disj
    (exists_closed_graph_threshold_disj_of_finite_scales_disj
      ⟨wc, hwc, hwcl, finite_scales_disj_of_raw_or_aux_nonneg hDI⟩)
    (boundary_graph_threshold_of_sequence_binding_rimProduct_BQ K A hδ hbs consumer)

theorem exists_graph_threshold_disj_of_rimProduct_sequence_bindings_fc42_BQ (K : ℕ) (A : ℝ → ℝ)
    (closedSeq : ∀ (W : ℕ → CompactCarrier.{u}) [∀ m, ConnectedSpace (W m).Carrier]
      (g : ∀ m, SmoothRiemannianMetric (W m).model (W m).Carrier),
      (∀ m, (∀ p, curvatureRadius (g m) p ≠ ⊤) ∧
        closedCollapseHypotheses (W m) (g m) K A (closedCounterexampleRatio (m + 2))) →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ Dc : ClosedDecompositionCertificate (W m), Dc.cert.RimProduct)
    (boundarySeq : ∃ δStar : ℝ, 0 < δStar ∧
      ∀ (W : ℕ → CompactCarrier.{u}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δStar (n + 1))),
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δStar (n + 1)) ∧
          curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δStar (n + 1))) →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ E : BoundaryTori (W n) (B n).count,
          (∃ Dc : DecompositionCertificate (W n) E, Dc.RimProduct) ∧
          ∀ i, Set.range (E.torusMap i) = (B n).component i) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        staticCollapseHypotheses W g K A w₀ →
          Nonempty (RawGraphPresentation W) ∨
            (W.model.boundary W.Carrier = ∅ ∧
              ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
                G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) :=
  exists_graph_threshold_disj_of_rimProduct_sequence_bindings_BQ K A closedSeq boundarySeq
    fun W _ _ _ D hp =>
      exists_rawGraphPresentation_or_aux_nonneg_of_certificate_of_rimProduct W D hp

theorem boundary_sequence_binding_of_boundary_binding_BQ (K : ℕ) (A : ℝ → ℝ)
    (boundaryBinding : ∃ D : BoundaryEarlyData, ∃ T : BoundaryThresholds D,
      ∀ (R : BoundaryRegister D T) (n : ℕ), max 2 R.tail ≤ n →
        ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
          (g : SmoothRiemannianMetric W.model W.Carrier)
          (B : NearlyCuspidalBoundary W g K (boundaryCounterexampleRatio D.δStar n)),
          boundaryVolumeCollapsed W g (boundaryCounterexampleRatio D.δStar n) →
          curvatureDerivativesControlled g K A (boundaryCounterexampleRatio D.δStar n) →
          ∃ E : BoundaryTori W B.count,
            (∃ Dc : DecompositionCertificate W E, Dc.RimProduct) ∧
            ∀ i, Set.range (E.torusMap i) = B.component i) :
    ∃ δStar : ℝ, 0 < δStar ∧
      ∀ (W : ℕ → CompactCarrier.{u}) [∀ n, ConnectedSpace (W n).Carrier]
        (g : ∀ n, SmoothRiemannianMetric (W n).model (W n).Carrier)
        (B : ∀ n, NearlyCuspidalBoundary (W n) (g n) K (boundaryCounterexampleRatio δStar (n + 1))),
        (∀ n, boundaryVolumeCollapsed (W n) (g n) (boundaryCounterexampleRatio δStar (n + 1)) ∧
          curvatureDerivativesControlled (g n) K A (boundaryCounterexampleRatio δStar (n + 1))) →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ E : BoundaryTori (W n) (B n).count,
          (∃ Dc : DecompositionCertificate (W n) E, Dc.RimProduct) ∧
          ∀ i, Set.range (E.torusMap i) = (B n).component i := by
  obtain ⟨D, T, hbb⟩ := boundaryBinding
  obtain ⟨R⟩ := exists_boundaryRegister D T
  refine ⟨D.δStar, D.δStar_pos, fun W _ g B hdata => ⟨max 2 R.tail, fun n hn => ?_⟩⟩
  exact hbb R (n + 1) (by omega) (W n) (g n) (B n) (hdata n).1 (hdata n).2

theorem closed_sequence_binding_of_closed_binding_BQ (K : ℕ) (A : ℝ → ℝ)
    (closedBinding : ∃ D : ClosedEarlyData, ∃ T : ClosedThresholds D,
      ∀ (R : ClosedRegister D T) (n : ℕ), max 2 R.later.tail ≤ n →
        ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
          (g : SmoothRiemannianMetric W.model W.Carrier),
          (∀ p, curvatureRadius g p ≠ ⊤) →
          closedCollapseHypotheses W g K A (closedCounterexampleRatio n) →
          ∃ Dc : ClosedDecompositionCertificate W, Dc.cert.RimProduct) :
    ∀ (W : ℕ → CompactCarrier.{u}) [∀ m, ConnectedSpace (W m).Carrier]
      (g : ∀ m, SmoothRiemannianMetric (W m).model (W m).Carrier),
      (∀ m, (∀ p, curvatureRadius (g m) p ≠ ⊤) ∧
        closedCollapseHypotheses (W m) (g m) K A (closedCounterexampleRatio (m + 2))) →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        ∃ Dc : ClosedDecompositionCertificate (W m), Dc.cert.RimProduct := by
  obtain ⟨D, T, hcb⟩ := closedBinding
  obtain ⟨R⟩ := exists_closedRegister D T
  intro W _ g hdata
  exact ⟨max 2 R.later.tail, fun m hm =>
    hcb R (m + 2) (by omega) (W m) (g m) (hdata m).1 (hdata m).2⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
