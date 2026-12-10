module

public import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
public import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel
public import DifferentialGeometry.Geometry.Metric.CompletenessPullback
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Hyperbolic

universe u v

theorem hyperbolicMetric_pullback (H : FiniteVolumeHyperbolicModel.{u})
    {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (D : Diffeomorph (𝓡 3) (𝓡 3) M H.Carrier ∞) :
    let g := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross H.metric D
    hasConstantSectionalCurvature g (-(1 / 4 : ℝ)) ∧
      DifferentialGeometry.RiemannianMetricComplete g ∧
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) M g univ =
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) H.Carrier H.metric univ ∧
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) M g univ < ⊤ := by
  dsimp only
  have hvol : Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) M
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross H.metric D) univ =
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (𝓡 3) H.Carrier H.metric univ := by
    let : MeasurableSpace M := borel M
    let : MeasurableSpace H.Carrier := borel H.Carrier
    let : BorelSpace M := ⟨rfl⟩
    let : BorelSpace H.Carrier := ⟨rfl⟩
    rw [Analysis.Integration.Measure.riemannianVolumeMeasure_pullback_cross,
      MeasureTheory.Measure.map_apply D.symm.continuous.measurable MeasurableSet.univ]
    rfl
  refine ⟨?_, DifferentialGeometry.Geometry.Metric.riemannianMetricComplete_pullbackMetricCross
    H.complete D, hvol, hvol.symm ▸ H.finite_volume⟩
  intro p v w hvw
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric,
    DifferentialGeometry.Geometry.Curvature.Riemann.sectionalCurvature_pullback]
  apply H.curvature
  let A := D.mfderivToContinuousLinearEquiv (by decide) p
  have hm := hvw.map' A.toLinearMap (LinearMap.ker_eq_bot.mpr A.injective)
  convert hm using 1
  ext j
  fin_cases j <;> rfl

end DifferentialGeometry.Geometry.Hyperbolic
