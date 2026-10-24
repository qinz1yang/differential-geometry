import DifferentialGeometry.Geometry.Collapse.StaticCounterexamples
import DifferentialGeometry.Geometry.Collapse.ThresholdDisjunctive
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Certificate
import DifferentialGeometry.Geometry.Collapse.AssemblyBindingThresholds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ThresholdDisjunctive

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem closed_graph_threshold_at_register_disj (K : ℕ) (A : ℝ → ℝ)
    {D : ClosedEarlyData} {T : ClosedThresholds D} (R : ClosedRegister D T)
    (hbind : ∀ n : ℕ, max 2 R.later.tail ≤ n →
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, curvatureRadius g p ≠ ⊤) →
        closedCollapseHypotheses W g K A (closedCounterexampleRatio n) →
        Nonempty (ClosedDecompositionCertificate W))
    (consumer : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ}
      {E : BoundaryTori W n}, DecompositionCertificate W E →
        Nonempty (RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            Riemannian.SectionalBoundedBelow g' 0)) :
    0 < closedCounterexampleRatio (max 2 R.later.tail) ∧
      closedCounterexampleRatio (max 2 R.later.tail) < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, curvatureRadius g p ≠ ⊤) →
        closedCollapseHypotheses W g K A (closedCounterexampleRatio (max 2 R.later.tail)) →
        Nonempty (RawGraphPresentation W) ∨
          ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
            G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean := by
  obtain ⟨hpos, hlt, hDI⟩ := closed_graph_threshold_at_register_of_consumer K A R hbind consumer
  exact ⟨hpos, hlt, finite_scales_disj_of_raw_or_aux_nonneg hDI⟩

theorem exists_closed_graph_threshold_of_finite_scales_disj_of_binding_weak
    (K : ℕ) (A : ℝ → ℝ)
    (binding : ∃ D : ClosedEarlyData, ∃ T : ClosedThresholds D, ∃ R : ClosedRegister D T,
      ∀ n : ℕ, max 2 R.later.tail ≤ n →
        ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
          (g : SmoothRiemannianMetric W.model W.Carrier),
          (∀ p, curvatureRadius g p ≠ ⊤) →
          closedCollapseHypotheses W g K A (closedCounterexampleRatio n) →
          Nonempty (ClosedDecompositionCertificate W))
    (consumer : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ}
      {E : BoundaryTori W n}, DecompositionCertificate W E →
        Nonempty (RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            Riemannian.SectionalBoundedBelow g' 0)) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, curvatureRadius g p ≠ ⊤) →
        closedCollapseHypotheses W g K A w₀ →
          Nonempty (RawGraphPresentation W) ∨
            ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
              G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean := by
  obtain ⟨_, _, R, hbind⟩ := binding
  exact ⟨_, closed_graph_threshold_at_register_disj K A R hbind consumer⟩

theorem exists_closed_graph_threshold_of_finite_scales_disj_of_binding (K : ℕ) (A : ℝ → ℝ)
    (binding : ∃ D : ClosedEarlyData, ∃ T : ClosedThresholds D,
      ∀ (R : ClosedRegister D T) (n : ℕ), max 2 R.later.tail ≤ n →
        ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
          (g : SmoothRiemannianMetric W.model W.Carrier),
          (∀ p, curvatureRadius g p ≠ ⊤) →
          closedCollapseHypotheses W g K A (closedCounterexampleRatio n) →
          Nonempty (ClosedDecompositionCertificate W))
    (consumer : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ}
      {E : BoundaryTori W n}, DecompositionCertificate W E →
        Nonempty (RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            Riemannian.SectionalBoundedBelow g' 0)) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, curvatureRadius g p ≠ ⊤) →
        closedCollapseHypotheses W g K A w₀ →
          Nonempty (RawGraphPresentation W) ∨
            ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
              G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean := by
  obtain ⟨D, T, hbind⟩ := binding
  obtain ⟨R⟩ := exists_closedRegister D T
  exact ⟨_, closed_graph_threshold_at_register_disj K A R (hbind R) consumer⟩

theorem closed_graph_threshold_of_sequence_binding_disj (K : ℕ) (A : ℝ → ℝ)
    (hseq : ∀ (W : ℕ → CompactCarrier.{u}) [∀ m, ConnectedSpace (W m).Carrier]
      (g : ∀ m, SmoothRiemannianMetric (W m).model (W m).Carrier),
      (∀ m, (∀ p, curvatureRadius (g m) p ≠ ⊤) ∧
        closedCollapseHypotheses (W m) (g m) K A (closedCounterexampleRatio (m + 2))) →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m + 2 → Nonempty (ClosedDecompositionCertificate (W m)))
    (consumer : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ}
      {E : BoundaryTori W n}, DecompositionCertificate W E →
        Nonempty (RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            Riemannian.SectionalBoundedBelow g' 0)) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, curvatureRadius g p ≠ ⊤) →
        closedCollapseHypotheses W g K A w₀ →
          Nonempty (RawGraphPresentation W) ∨
            ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
              G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean := by
  obtain ⟨w₀, hw₀, hwc, hDI⟩ := closed_graph_threshold_of_sequence_binding_of_consumer K A hseq consumer
  exact ⟨w₀, hw₀, hwc, finite_scales_disj_of_raw_or_aux_nonneg hDI⟩

end DifferentialGeometry.Geometry.Collapse
