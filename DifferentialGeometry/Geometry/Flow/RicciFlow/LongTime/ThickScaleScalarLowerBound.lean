import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorRicciShift
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitSectionalLowerBound
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Curvature.DimensionThree.HamiltonIvey.Pinching

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow.LongTime Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem scalar_ge_of_not_sectionalBoundedBelow {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (H : AnalyticSurgeryProfile F δ)
    (s : RegularSlice F.observation) (y : s.stage.Carrier) {Λ : ℝ}
    (hΛ : Real.exp 3 ≤ 2 * Λ)
    (hnot : ¬ SectionalBoundedBelowAt s.normalizedMetric y (-Λ)) :
    2 * Λ * (Real.log (2 * Λ) - 3) ≤ metricScalarAt s.normalizedMetric y := by
  have ht := s.positive
  have hdim : Module.finrank ℝ (TangentSpace ThreeModel y) = 3 := by
    change Module.finrank ℝ ThreeSpace = 3
    simp [ThreeSpace]
  have hmem := (inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion s.metric
    (H.pinchingShift + s.time) y).mp (slice_inFixedHamiltonIveyRegion H s y)
  have hnot' : ¬ SectionalBoundedBelowAt
      (scaleMetric s.time⁻¹ (inv_pos.mpr ht) s.metric) y (-Λ) := by
    simpa only [RegularSlice.normalizedMetric] using hnot
  have hmain := DifferentialGeometry.Geometry.Curvature.DimensionThree.scalar_ge_of_not_sectionalBoundedBelow (I := ThreeModel)
    (M := s.stage.Carrier) s.metric y hdim (s := s.time)
    (a := H.pinchingShift + s.time) (Λ := Λ) ht
    (by linarith [H.pinchingShift_pos]) hmem hΛ hnot'
  simpa only [RegularSlice.normalizedMetric] using hmain

end DifferentialGeometry.RicciFlow.LongTime
