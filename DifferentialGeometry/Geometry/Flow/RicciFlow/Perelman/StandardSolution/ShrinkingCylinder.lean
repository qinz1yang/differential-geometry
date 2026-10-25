import Mathlib.Topology.Sequences
import DifferentialGeometry.Geometry.Curvature.RoundCylinder
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Regularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.StandardSolution.ShrinkingCylinder
import DifferentialGeometry.Geometry.Metric.Completeness.Cylinder

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow

section Completeness

end Completeness

section ShrinkingCylinder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2 + 1)]

private local instance : FiniteDimensional ℝ E :=
  FiniteDimensional.of_fact_finrank_eq_succ 2

theorem shrinkingCylinderMetric_eq_prod {t : ℝ} (ht : t < 1) :
    shrinkingCylinderMetric (E := E) t =
      (scaleMetric (2 * (1 - t)) (mul_pos (by norm_num) (sub_pos.mpr ht))
        (roundMetric (E := E) (n := 2))).prod (euclideanMetric (E := ℝ)) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [shrinkingCylinderMetric_inner ht, SmoothRiemannianMetric.prod_inner]
  erw [scaleMetric_inner]
  change _ + v.2 * w.2 = _ + inner ℝ (v.2 : ℝ) (w.2 : ℝ)
  rw [RCLike.inner_apply, conj_trivial]
  ring

theorem shrinkingCylinderMetric_affine {t : ℝ} (ht : t < 1) :
    (shrinkingCylinderMetric (E := E) t).inner =
      fun x => (shrinkingCylinderMetric (E := E) 0).inner x -
        (2 * t) • ricciTensor (shrinkingCylinderMetric (E := E) 0) x := by
  funext x
  ext v w
  change (shrinkingCylinderMetric (E := E) t).inner x v w =
    (shrinkingCylinderMetric (E := E) 0).inner x v w -
      (2 * t) * ricciTensor (shrinkingCylinderMetric (E := E) 0) x v w
  rw [shrinkingCylinderMetric_inner ht,
    shrinkingCylinderMetric_inner (by norm_num : (0 : ℝ) < 1),
    ricciTensor_shrinkingCylinderMetric]
  ring

def shrinkingCylinderSolutionOn :
    SolutionOn (I := (𝓡 2).prod 𝓘(ℝ)) (M := Metric.sphere (0 : E) 1 × ℝ)
      (RealTimeInterval.closedOpen 0 1 (by norm_num)) where
  base := { metric := shrinkingCylinderMetric (E := E) }

theorem shrinkingCylinderSolutionOn_isSolutionOn :
    IsSolutionOn (shrinkingCylinderSolutionOn (E := E)) :=
  shrinkingCylinderMetric_isSolutionOn_interval (by norm_num) le_rfl

theorem shrinkingCylinderMetric_complete (t : ℝ) :
    RiemannianMetricComplete (shrinkingCylinderMetric (E := E) t) := by
  let : CompactSpace (Metric.sphere (0 : E) 1) := inferInstance
  exact RiemannianMetricComplete.cylinderMetric_of_compact
    (scaleMetric (sphereScale t) (sphereScale_pos t) (roundMetric (E := E) (n := 2)))

theorem shrinkingCylinderMetric_scalar_pos {t : ℝ} (ht : t < 1)
    (x : Metric.sphere (0 : E) 1 × ℝ) :
    0 < metricScalarAt (shrinkingCylinderMetric (E := E) t) x := by
  rw [shrinkingCylinderMetric_scalar ht]
  exact inv_pos.mpr (sub_pos.mpr ht)

theorem shrinkingCylinderMetric_scalar_le_one {t : ℝ} (ht : t ≤ 0)
    (x : Metric.sphere (0 : E) 1 × ℝ) :
    metricScalarAt (shrinkingCylinderMetric (E := E) t) x ≤ 1 := by
  rw [shrinkingCylinderMetric_scalar (ht.trans_lt zero_lt_one)]
  exact inv_le_one_of_one_le₀ (by linarith)

theorem shrinkingCylinderMetric_scalar_zero (x : Metric.sphere (0 : E) 1 × ℝ) :
    metricScalarAt (shrinkingCylinderMetric (E := E) 0) x = 1 := by
  rw [shrinkingCylinderMetric_zero]
  convert (metricScalarAt_roundCylinder (n := 2) x) using 1
  norm_num

theorem shrinkingCylinderSolutionOn_initial_complete :
    (shrinkingCylinderSolutionOn (E := E)).base.metric 0 =
        roundCylinderMetric (E := E) (n := 2) ∧
      ∀ t ∈ (RealTimeInterval.closedOpen 0 1 (by norm_num)).carrier,
        RiemannianMetricComplete ((shrinkingCylinderSolutionOn (E := E)).base.metric t) := by
  constructor
  · exact shrinkingCylinderMetric_zero
  · intro t _ht
    exact shrinkingCylinderMetric_complete t

end ShrinkingCylinder

end DifferentialGeometry.RicciFlow

end
