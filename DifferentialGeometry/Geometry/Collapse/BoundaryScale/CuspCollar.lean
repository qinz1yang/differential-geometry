module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspCollarPinching
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspCollarVolumeApplications

public section

set_option autoImplicit false

noncomputable section

open Set Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.Manifold DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem NearlyCuspidalBoundary.boundary_curvature_and_volume_bounds_of_pinching_of_volume_transfer
    {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ) (hδ : δ ≤ 1 / 100)
    (hpinch : ∀ (i : Fin B.count), ∀ q ∈ cuspDomain, q.2.val 0 ≤ 98 →
      ∀ u w : TangentSpace W.model ((B.collar i).toFun q),
        -(1 / 2) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2) ≤
            metricRm04StandardAt g ((B.collar i).toFun q) u w w u ∧
          metricRm04StandardAt g ((B.collar i).toFun q) u w w u ≤
            -(1 / 8) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2))
    (hV : ∀ (i : Fin B.count) (S : Set (Topology.Torus × ℝ)), MeasurableSet[borel (Topology.Torus × ℝ)] S →
      (∀ q ∈ S, 0 ≤ q.2 ∧ q.2 < cuspDepth) →
      riemannianVolumeMeasure W.model W.Carrier g
          ((B.collar i).toFun '' ((fun q : Topology.Torus × ℝ => (q.1, halfSpaceOneLift q.2)) '' S)) ≤
        ENNReal.ofReal ((1 + δ) ^ ((3 : ℝ) / 2)) *
          (@Measure.prod Topology.Torus ℝ (borel Topology.Torus) _
            (riemannianVolumeMeasure torusModel Topology.Torus (B.collar i).cusp.torusMetric)
              volume).withDensity (fun q => ENNReal.ofReal (Real.exp (-q.2))) S) :
    (∀ p, distanceToBoundary W g p ≤ ENNReal.ofReal 10 →
        1 ≤ CurvatureRadius.curvatureRadius g p ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
          DifferentialGeometry.Geometry.Measure.ballVolume g p a ≤ ENNReal.ofReal (1000 * δ ^ 2 * a)) ∧
      (ConnectedSpace W.Carrier → ∀ p, distanceToBoundary W g p < ⊤ ∧
        CurvatureRadius.curvatureRadius g p ≤ distanceToBoundary W g p + ENNReal.ofReal 3) :=
  ⟨fun _ hp => ⟨B.one_le_curvatureRadius_of_distanceToBoundary_le_ten hδ
      (fun i q hq hz u w => (hpinch i q hq hz u w).1) hp,
    B.ballVolume_le_of_distanceToBoundary_le_ten hδ hV hp⟩,
   fun _ p => ⟨B.distanceToBoundary_lt_top p,
    B.curvatureRadius_le_distanceToBoundary_add_three_of_pinching hδ
      (fun i q hq hz u w => (hpinch i q hq hz u w).2) p⟩⟩

theorem boundary_curvature_and_volume_bounds_of_pinching_of_volume_transfer
    (hpinch : ∃ δ₁ > 0, ∀ (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)
      (K : ℕ) (δ : ℝ) (X : Set W.Carrier) (e : CuspEmbedding W g K δ X), 2 ≤ K → 0 ≤ δ →
      δ ≤ δ₁ → ∀ q ∈ cuspDomain, q.2.val 0 ≤ 98 → ∀ u w : TangentSpace W.model (e.toFun q),
        -(1 / 2) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2) ≤
            metricRm04StandardAt g (e.toFun q) u w w u ∧
          metricRm04StandardAt g (e.toFun q) u w w u ≤
            -(1 / 8) * (g.inner _ u u * g.inner _ w w - g.inner _ u w ^ 2))
    (hV : ∀ (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier) (K : ℕ)
      (δ : ℝ) (X : Set W.Carrier) (e : CuspEmbedding W g K δ X), 0 ≤ δ → δ < 1 →
      ∀ S : Set (Topology.Torus × ℝ), MeasurableSet[borel (Topology.Torus × ℝ)] S →
      (∀ q ∈ S, 0 ≤ q.2 ∧ q.2 < cuspDepth) →
      riemannianVolumeMeasure W.model W.Carrier g
          (e.toFun '' ((fun q : Topology.Torus × ℝ => (q.1, halfSpaceOneLift q.2)) '' S)) ≤
        ENNReal.ofReal ((1 + δ) ^ ((3 : ℝ) / 2)) *
          (@Measure.prod Topology.Torus ℝ (borel Topology.Torus) _
            (riemannianVolumeMeasure torusModel Topology.Torus e.cusp.torusMetric) volume).withDensity
              (fun q => ENNReal.ofReal (Real.exp (-q.2))) S) :
    ∃ δStar > 0, ∀ (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)
      (K : ℕ) (δ : ℝ), 2 ≤ K → 0 ≤ δ → δ ≤ δStar → NearlyCuspidalBoundary W g K δ →
      (∀ p, distanceToBoundary W g p ≤ ENNReal.ofReal 10 →
        1 ≤ CurvatureRadius.curvatureRadius g p ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
          DifferentialGeometry.Geometry.Measure.ballVolume g p a ≤ ENNReal.ofReal (1000 * δ ^ 2 * a)) ∧
      (ConnectedSpace W.Carrier → ∀ p, distanceToBoundary W g p < ⊤ ∧
        CurvatureRadius.curvatureRadius g p ≤ distanceToBoundary W g p + ENNReal.ofReal 3) := by
  obtain ⟨δ₁, hδ₁, hpin⟩ := hpinch
  refine ⟨min (1 / 100) δ₁, lt_min (by norm_num) hδ₁, fun W g K δ hK hδ0 hδ B => ?_⟩
  have hδa : δ ≤ 1 / 100 := hδ.trans (min_le_left _ _)
  exact B.boundary_curvature_and_volume_bounds_of_pinching_of_volume_transfer hδa
    (fun i => hpin W g K δ _ (B.collar i) hK hδ0 (hδ.trans (min_le_right _ _)))
    (fun i => hV W g K δ _ (B.collar i) hδ0 (by linarith))

end DifferentialGeometry.Geometry.Collapse
