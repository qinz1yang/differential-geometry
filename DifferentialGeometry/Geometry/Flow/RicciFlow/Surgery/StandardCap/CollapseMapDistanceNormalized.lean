module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.QuotientCollapse
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CollapseMapDistance
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.Manifold.Attachment
open DifferentialGeometry.RicciFlow.StandardCap
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Neck.normalizedDatum

abbrev CollapseMapDistanceNormalized.E3 := EuclideanSpace ℝ (Fin 3)
private local instance : Fact (Module.finrank ℝ CollapseMapDistanceNormalized.E3 = 2 + 1) := ⟨by simp⟩
local instance quotientChartedSpace {B : ℝ} {hB : 0 < B} :
    ChartedSpace CollapseMapDistanceNormalized.E3 (InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
local instance quotientIsManifold {B : ℝ} {hB : 0 < B} :
    IsManifold (𝓡 3) ∞ (InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB
attribute [local instance] quotientT2Space

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}

theorem positiveSideCollapseMap_riemannianEDistOf_le (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (p q : d.controlledImage) :
    riemannianEDistOf (d.positiveSideCollapseMetric hA hAB)
        (d.positiveSideCollapseMap hA hAB p) (d.positiveSideCollapseMap hA hAB q) ≤
      riemannianEDistOf (g.restrictOpen d.controlledImage) p q := by
  have hmodel :=
    DifferentialGeometry.RicciFlow.StandardCap.collapseMap_riemannianEDistOf_le_of_cylinder_lower
      hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric
      d.controlledMetric_cylinder_lower.2 (d.controlledChart.symm p) (d.controlledChart.symm q)
  have hscale : ENNReal.ofReal (Real.sqrt (metricScalarAt g x₀)⁻¹) *
      ENNReal.ofReal (Real.sqrt (metricScalarAt g x₀)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← Real.sqrt_mul (inv_nonneg.mpr d.scalar_pos.le), inv_mul_cancel₀ d.scalar_pos.ne',
      Real.sqrt_one, _root_.ENNReal.ofReal_one]
  calc riemannianEDistOf (d.positiveSideCollapseMetric hA hAB)
        (d.positiveSideCollapseMap hA hAB p) (d.positiveSideCollapseMap hA hAB q)
      = ENNReal.ofReal (Real.sqrt (metricScalarAt g x₀)⁻¹) *
          riemannianEDistOf
            (insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric)
            (collapseMap hA hAB (d.controlledChart.symm p))
            (collapseMap hA hAB (d.controlledChart.symm q)) := by
        rw [positiveSideCollapseMap, positiveSideCollapseMetric, Function.comp_apply]
        exact DifferentialGeometry.edistOf_scale (metricScalarAt g x₀)⁻¹
          (inv_pos.mpr d.scalar_pos)
          (insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric)
          (collapseMap hA hAB (d.controlledChart.symm p))
          (collapseMap hA hAB (d.controlledChart.symm q))
    _ ≤ ENNReal.ofReal (Real.sqrt (metricScalarAt g x₀)⁻¹) *
          riemannianEDistOf d.controlledMetric
            (d.controlledChart.symm p) (d.controlledChart.symm q) :=
        mul_le_mul_right hmodel _
    _ = ENNReal.ofReal (Real.sqrt (metricScalarAt g x₀)⁻¹) *
          (ENNReal.ofReal (Real.sqrt (metricScalarAt g x₀)) *
            riemannianEDistOf (g.restrictOpen d.controlledImage) p q) := by
        rw [controlledChart_symm_edist]
    _ = riemannianEDistOf (g.restrictOpen d.controlledImage) p q := by
        rw [← mul_assoc, hscale, one_mul]

theorem positiveSideQuotientCollapseMap_riemannianEDistOf_le (d : normalizedDatum g x₀ δ k)
    {A : ℝ} (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (p q : d.controlledImage) :
    letI := radialCapAttachmentChartedSpace transitionEnd_pos (inv_pos.mpr d.precision_pos)
    riemannianEDistOf (d.positiveSideInsertionMetric hA hAB)
        (d.positiveSideQuotientCollapseMap hA hAB p)
        (d.positiveSideQuotientCollapseMap hA hAB q) ≤
      riemannianEDistOf (g.restrictOpen d.controlledImage) p q := by
  rw [d.positiveSideQuotientCollapseMap_edist hA hAB p q]
  exact d.positiveSideCollapseMap_riemannianEDistOf_le hA hAB p q

end DifferentialGeometry.Geometry.Neck.normalizedDatum
