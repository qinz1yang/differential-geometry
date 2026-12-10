module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspCollarLocalization
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspCollarVolume

public section

set_option autoImplicit false

noncomputable section

open Set Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.Manifold DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem NearlyCuspidalBoundary.ballVolume_le_of_distanceToBoundary_le_ten
    {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ) (hδ : δ ≤ 1 / 100)
    (hV : ∀ (i : Fin B.count) (S : Set (Topology.Torus × ℝ)), MeasurableSet[borel (Topology.Torus × ℝ)] S →
      (∀ q ∈ S, 0 ≤ q.2 ∧ q.2 < cuspDepth) →
      riemannianVolumeMeasure W.model W.Carrier g
          ((B.collar i).toFun '' ((fun q : Topology.Torus × ℝ => (q.1, halfSpaceOneLift q.2)) '' S)) ≤
        ENNReal.ofReal ((1 + δ) ^ ((3 : ℝ) / 2)) *
          (@Measure.prod Topology.Torus ℝ (borel Topology.Torus) _
            (riemannianVolumeMeasure torusModel Topology.Torus (B.collar i).cusp.torusMetric)
              volume).withDensity (fun q => ENNReal.ofReal (Real.exp (-q.2))) S)
    {p : W.Carrier} (hp : distanceToBoundary W g p ≤ ENNReal.ofReal 10) :
    ∀ a : ℝ, 0 < a → a ≤ 1 → DifferentialGeometry.Geometry.Measure.ballVolume g p a ≤ ENNReal.ofReal (1000 * δ ^ 2 * a) := by
  intro a _ ha
  obtain ⟨i, x, z, hz0, hz, rfl⟩ := B.exists_collar_height_lt_eleven hδ hp
  refine B.ballVolume_le_of_volume_transfer hδ i (hV i) ?_ ha
  change (halfSpaceOneLift z).val 0 ≤ 96
  rw [halfSpaceOneLift_val_zero, max_eq_left hz0]
  linarith

end DifferentialGeometry.Geometry.Collapse
