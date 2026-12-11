module

public import DifferentialGeometry.Geometry.Collapse.BindingThresholds
public import DifferentialGeometry.Geometry.Collapse.ThresholdDisjunctive
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ThresholdDisjunctive

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

universe u

theorem closed_graph_threshold_at_register_disj (K : ℕ) (A : ℝ → ℝ)
    {D : Collapse.ClosedEarlyData} {T : Collapse.ClosedThresholds D} (R : Collapse.ClosedRegister D T)
    (hbind : ∀ n : ℕ, max 2 R.later.tail ≤ n →
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, Curvature.CurvatureRadius.curvatureRadius g p ≠ ⊤) →
        Collapse.closedCollapseHypotheses W g K A (Collapse.closedCounterexampleRatio n) →
        Nonempty (ClosedDecompositionCertificate W))
    (consumer : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ}
      {E : Geometrization.GraphPresentation.BoundaryTori W n}, DecompositionCertificate W E →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            Comparison.SectionalBoundedBelow g' 0)) :
    0 < Collapse.closedCounterexampleRatio (max 2 R.later.tail) ∧
      Collapse.closedCounterexampleRatio (max 2 R.later.tail) < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, Curvature.CurvatureRadius.curvatureRadius g p ≠ ⊤) →
        Collapse.closedCollapseHypotheses W g K A (Collapse.closedCounterexampleRatio (max 2 R.later.tail)) →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
            G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean := by
  obtain ⟨hpos, hlt, hDI⟩ := Collapse.closed_graph_threshold_at_register K A R hbind consumer
  exact ⟨hpos, hlt, finite_scales_disj_of_raw_or_aux_nonneg hDI⟩

theorem exists_closed_graph_threshold_of_finite_scales_disj_of_binding_weak
    (K : ℕ) (A : ℝ → ℝ)
    (binding : ∃ D : Collapse.ClosedEarlyData, ∃ T : Collapse.ClosedThresholds D, ∃ R : Collapse.ClosedRegister D T,
      ∀ n : ℕ, max 2 R.later.tail ≤ n →
        ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
          (g : SmoothRiemannianMetric W.model W.Carrier),
          (∀ p, Curvature.CurvatureRadius.curvatureRadius g p ≠ ⊤) →
          Collapse.closedCollapseHypotheses W g K A (Collapse.closedCounterexampleRatio n) →
          Nonempty (ClosedDecompositionCertificate W))
    (consumer : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ}
      {E : Geometrization.GraphPresentation.BoundaryTori W n}, DecompositionCertificate W E →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            Comparison.SectionalBoundedBelow g' 0)) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, Curvature.CurvatureRadius.curvatureRadius g p ≠ ⊤) →
        Collapse.closedCollapseHypotheses W g K A w₀ →
          Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
            ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
              G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean := by
  obtain ⟨_, _, R, hbind⟩ := binding
  exact ⟨_, closed_graph_threshold_at_register_disj K A R hbind consumer⟩

theorem exists_closed_graph_threshold_of_finite_scales_disj_of_binding (K : ℕ) (A : ℝ → ℝ)
    (binding : ∃ D : Collapse.ClosedEarlyData, ∃ T : Collapse.ClosedThresholds D,
      ∀ (R : Collapse.ClosedRegister D T) (n : ℕ), max 2 R.later.tail ≤ n →
        ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
          (g : SmoothRiemannianMetric W.model W.Carrier),
          (∀ p, Curvature.CurvatureRadius.curvatureRadius g p ≠ ⊤) →
          Collapse.closedCollapseHypotheses W g K A (Collapse.closedCounterexampleRatio n) →
          Nonempty (ClosedDecompositionCertificate W))
    (consumer : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ}
      {E : Geometrization.GraphPresentation.BoundaryTori W n}, DecompositionCertificate W E →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            Comparison.SectionalBoundedBelow g' 0)) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, Curvature.CurvatureRadius.curvatureRadius g p ≠ ⊤) →
        Collapse.closedCollapseHypotheses W g K A w₀ →
          Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
            ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
              G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean := by
  obtain ⟨D, T, hbind⟩ := binding
  obtain ⟨R⟩ := Collapse.exists_closedRegister D T
  exact ⟨_, closed_graph_threshold_at_register_disj K A R (hbind R) consumer⟩

theorem closed_graph_threshold_of_sequence_binding_disj (K : ℕ) (A : ℝ → ℝ)
    (hseq : ∀ (W : ℕ → CompactCarrier.{u}) [∀ m, ConnectedSpace (W m).Carrier]
      (g : ∀ m, SmoothRiemannianMetric (W m).model (W m).Carrier),
      (∀ m, (∀ p, Curvature.CurvatureRadius.curvatureRadius (g m) p ≠ ⊤) ∧
        Collapse.closedCollapseHypotheses (W m) (g m) K A (Collapse.closedCounterexampleRatio (m + 2))) →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m + 2 → Nonempty (ClosedDecompositionCertificate (W m)))
    (consumer : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ}
      {E : Geometrization.GraphPresentation.BoundaryTori W n}, DecompositionCertificate W E →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            Comparison.SectionalBoundedBelow g' 0)) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, Curvature.CurvatureRadius.curvatureRadius g p ≠ ⊤) →
        Collapse.closedCollapseHypotheses W g K A w₀ →
          Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
            ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
              G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean := by
  obtain ⟨w₀, hw₀, hwc, hDI⟩ := Collapse.closed_graph_threshold_of_sequence_binding K A hseq consumer
  exact ⟨w₀, hw₀, hwc, finite_scales_disj_of_raw_or_aux_nonneg hDI⟩

theorem exists_graph_threshold_disj_of_bindings (K : ℕ) (A : ℝ → ℝ)
    (closedBinding : ∃ D : Collapse.ClosedEarlyData, ∃ T : Collapse.ClosedThresholds D,
      ∀ (R : Collapse.ClosedRegister D T) (n : ℕ), max 2 R.later.tail ≤ n →
        ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
          (g : SmoothRiemannianMetric W.model W.Carrier),
          (∀ p, Curvature.CurvatureRadius.curvatureRadius g p ≠ ⊤) →
          Collapse.closedCollapseHypotheses W g K A (Collapse.closedCounterexampleRatio n) →
          Nonempty (ClosedDecompositionCertificate W))
    (boundaryBinding : ∃ D : Collapse.BoundaryEarlyData, ∃ T : Collapse.BoundaryThresholds D,
      ∀ (R : Collapse.BoundaryRegister D T) (n : ℕ), max 2 R.tail ≤ n →
        ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
          (g : SmoothRiemannianMetric W.model W.Carrier)
          (B : Collapse.NearlyCuspidalBoundary W g K (Collapse.boundaryCounterexampleRatio D.δStar n)),
          Collapse.boundaryVolumeCollapsed W g (Collapse.boundaryCounterexampleRatio D.δStar n) →
          Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled g K A (Collapse.boundaryCounterexampleRatio D.δStar n) →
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
        (g : SmoothRiemannianMetric W.model W.Carrier),
        Collapse.staticCollapseHypotheses W g K A w₀ →
          Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
            (W.model.boundary W.Carrier = ∅ ∧
              ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
                G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) :=
  Collapse.exists_graph_threshold_disj_of_closed_disj
    (exists_closed_graph_threshold_disj_of_finite_scales_disj
      (exists_closed_graph_threshold_of_finite_scales_disj_of_binding K A closedBinding consumer))
    (Collapse.exists_boundary_graph_threshold_of_boundary_binding K A boundaryBinding consumer)

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
