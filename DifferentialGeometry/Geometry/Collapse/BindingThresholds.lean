module

public import DifferentialGeometry.Geometry.Collapse.StaticCounterexamples
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Certificate

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem rawGraphPresentation_or_sectionalBoundedBelow_of_closedCertificate
    (consumer : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ}
      {E : Geometrization.GraphPresentation.BoundaryTori W n}, DecompositionCertificate W E →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            Comparison.SectionalBoundedBelow g' 0))
    (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] (D : ClosedDecompositionCertificate W) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
      (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
        Comparison.SectionalBoundedBelow g' 0) :=
  consumer W D.cert

theorem exists_boundary_presentation_of_certificate
    (consumer : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ}
      {E : Geometrization.GraphPresentation.BoundaryTori W n}, DecompositionCertificate W E →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            Comparison.SectionalBoundedBelow g' 0))
    (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ) {E : Geometrization.GraphPresentation.BoundaryTori W B.count}
    (D : DecompositionCertificate W E) :
    ∃ G : Geometrization.GraphPresentation.RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
      ∀ i, Set.range (G.external.torusMap (e i)) = B.component i := by
  rcases consumer W D with hG | ⟨hclosed, -⟩
  · obtain ⟨G⟩ := hG
    exact ⟨G, G.external_matching B⟩
  · have hi : B.component ⟨0, B.count_pos⟩ ⊆ W.model.boundary W.Carrier := by
      rw [← B.covers]
      exact Set.subset_iUnion _ _
    rw [hclosed, Set.subset_empty_iff] at hi
    exact ((B.connected ⟨0, B.count_pos⟩).nonempty.ne_empty hi).elim

theorem closed_graph_threshold_at_register (K : ℕ) (A : ℝ → ℝ)
    {D : ClosedEarlyData} {T : ClosedThresholds D} (R : ClosedRegister D T)
    (hbind : ∀ n : ℕ, max 2 R.later.tail ≤ n →
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, Curvature.CurvatureRadius.curvatureRadius g p ≠ ⊤) →
        closedCollapseHypotheses W g K A (closedCounterexampleRatio n) →
        Nonempty (ClosedDecompositionCertificate W))
    (consumer : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ}
      {E : Geometrization.GraphPresentation.BoundaryTori W n}, DecompositionCertificate W E →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            Comparison.SectionalBoundedBelow g' 0)) :
    0 < closedCounterexampleRatio (max 2 R.later.tail) ∧
      closedCounterexampleRatio (max 2 R.later.tail) < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, Curvature.CurvatureRadius.curvatureRadius g p ≠ ⊤) →
        closedCollapseHypotheses W g K A (closedCounterexampleRatio (max 2 R.later.tail)) →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            Comparison.SectionalBoundedBelow g' 0) := by
  refine ⟨closedCounterexampleRatio_pos (by omega), closedCounterexampleRatio_lt_volume _, ?_⟩
  intro W _ g hfin hcol
  obtain ⟨Dc⟩ := hbind _ le_rfl W g hfin hcol
  exact rawGraphPresentation_or_sectionalBoundedBelow_of_closedCertificate consumer W Dc

theorem boundary_graph_threshold_at_register (K : ℕ) (A : ℝ → ℝ)
    {D : BoundaryEarlyData} {T : BoundaryThresholds D} (R : BoundaryRegister D T)
    (hbind : ∀ n : ℕ, max 2 R.tail ≤ n →
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier)
        (B : NearlyCuspidalBoundary W g K (boundaryCounterexampleRatio D.δStar n)),
        boundaryVolumeCollapsed W g (boundaryCounterexampleRatio D.δStar n) →
        Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled g K A (boundaryCounterexampleRatio D.δStar n) →
        ∃ E : Geometrization.GraphPresentation.BoundaryTori W B.count,
          Nonempty (DecompositionCertificate W E) ∧
          ∀ i, Set.range (E.torusMap i) = B.component i)
    (consumer : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ}
      {E : Geometrization.GraphPresentation.BoundaryTori W n}, DecompositionCertificate W E →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            Comparison.SectionalBoundedBelow g' 0)) :
    0 < boundaryCounterexampleRatio D.δStar (max 2 R.tail) ∧
      boundaryCounterexampleRatio D.δStar (max 2 R.tail) < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier)
        (B : NearlyCuspidalBoundary W g K (boundaryCounterexampleRatio D.δStar (max 2 R.tail))),
        boundaryVolumeCollapsed W g (boundaryCounterexampleRatio D.δStar (max 2 R.tail)) →
        Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled g K A (boundaryCounterexampleRatio D.δStar (max 2 R.tail)) →
        ∃ G : Geometrization.GraphPresentation.RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
          ∀ i, Set.range (G.external.torusMap (e i)) = B.component i := by
  refine ⟨boundaryCounterexampleRatio_pos D.δStar_pos (by omega),
    boundaryCounterexampleRatio_lt_volume _ _, ?_⟩
  intro W _ g B hvol hder
  obtain ⟨E, ⟨Dc⟩, -⟩ := hbind _ le_rfl W g B hvol hder
  exact exists_boundary_presentation_of_certificate consumer W B Dc

theorem exists_closed_graph_threshold_of_finite_scales_or_aux_nonneg_of_binding_weak
    (K : ℕ) (A : ℝ → ℝ)
    (binding : ∃ D : ClosedEarlyData, ∃ T : ClosedThresholds D, ∃ R : ClosedRegister D T,
      ∀ n : ℕ, max 2 R.later.tail ≤ n →
        ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
          (g : SmoothRiemannianMetric W.model W.Carrier),
          (∀ p, Curvature.CurvatureRadius.curvatureRadius g p ≠ ⊤) →
          closedCollapseHypotheses W g K A (closedCounterexampleRatio n) →
          Nonempty (ClosedDecompositionCertificate W))
    (consumer : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ}
      {E : Geometrization.GraphPresentation.BoundaryTori W n}, DecompositionCertificate W E →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            Comparison.SectionalBoundedBelow g' 0)) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, Curvature.CurvatureRadius.curvatureRadius g p ≠ ⊤) → closedCollapseHypotheses W g K A w₀ →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            Comparison.SectionalBoundedBelow g' 0) := by
  obtain ⟨_, _, R, hbind⟩ := binding
  exact ⟨_, closed_graph_threshold_at_register K A R hbind consumer⟩

theorem exists_boundary_graph_threshold_of_boundary_binding (K : ℕ) (A : ℝ → ℝ)
    (binding : ∃ D : BoundaryEarlyData, ∃ T : BoundaryThresholds D,
      ∀ (R : BoundaryRegister D T) (n : ℕ), max 2 R.tail ≤ n →
        ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
          (g : SmoothRiemannianMetric W.model W.Carrier)
          (B : NearlyCuspidalBoundary W g K (boundaryCounterexampleRatio D.δStar n)),
          boundaryVolumeCollapsed W g (boundaryCounterexampleRatio D.δStar n) →
          Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled g K A (boundaryCounterexampleRatio D.δStar n) →
          ∃ E : Geometrization.GraphPresentation.BoundaryTori W B.count,
            Nonempty (DecompositionCertificate W E) ∧
            ∀ i, Set.range (E.torusMap i) = B.component i)
    (consumer : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ}
      {E : Geometrization.GraphPresentation.BoundaryTori W n}, DecompositionCertificate W E →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            Comparison.SectionalBoundedBelow g' 0)) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier)
        (B : NearlyCuspidalBoundary W g K w₀),
        boundaryVolumeCollapsed W g w₀ → Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled g K A w₀ →
        ∃ G : Geometrization.GraphPresentation.RawGraphPresentation W,
          ∃ e : Fin B.count ≃ Fin G.externalCount,
            ∀ i, Set.range (G.external.torusMap (e i)) = B.component i := by
  obtain ⟨D, T, hbind⟩ := binding
  obtain ⟨R⟩ := exists_boundaryRegister D T
  exact ⟨_, boundary_graph_threshold_at_register K A R (hbind R) consumer⟩

theorem closed_graph_threshold_of_sequence_binding (K : ℕ) (A : ℝ → ℝ)
    (hseq : ∀ (W : ℕ → CompactCarrier.{u}) [∀ m, ConnectedSpace (W m).Carrier]
      (g : ∀ m, SmoothRiemannianMetric (W m).model (W m).Carrier),
      (∀ m, (∀ p, Curvature.CurvatureRadius.curvatureRadius (g m) p ≠ ⊤) ∧
        closedCollapseHypotheses (W m) (g m) K A (closedCounterexampleRatio (m + 2))) →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m + 2 → Nonempty (ClosedDecompositionCertificate (W m)))
    (consumer : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ}
      {E : Geometrization.GraphPresentation.BoundaryTori W n}, DecompositionCertificate W E →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            Comparison.SectionalBoundedBelow g' 0)) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, Curvature.CurvatureRadius.curvatureRadius g p ≠ ⊤) → closedCollapseHypotheses W g K A w₀ →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            Comparison.SectionalBoundedBelow g' 0) := by
  by_contra hno
  obtain ⟨W, hW, g, hdata⟩ := exists_closed_standing_sequence_of_no_threshold K A
    (fun W => Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
      (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
        Comparison.SectionalBoundedBelow g' 0)) hno
  obtain ⟨N, hN⟩ := @hseq W hW g fun m => ⟨(hdata m).1, (hdata m).2.1⟩
  obtain ⟨Dc⟩ := hN N (by omega)
  have := hW N
  exact (hdata N).2.2.1 (rawGraphPresentation_or_sectionalBoundedBelow_of_closedCertificate consumer (W N) Dc)

end DifferentialGeometry.Geometry.Collapse
