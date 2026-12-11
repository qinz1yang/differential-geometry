module

public import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
public import DifferentialGeometry.Geometry.Flow.CurveShortening.DiskArea.DiffeomorphismTransport
public import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel
public import DifferentialGeometry.Topology.Manifold.ULift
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
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Evolution

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic Set Manifold
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

open DifferentialGeometry.Topology in
attribute [local instance] uliftChartedSpace isManifold_ulift

def uliftModel (M : FiniteVolumeHyperbolicModel.{0}) :
    FiniteVolumeHyperbolicModel.{u} :=
  let Φ : ULift.{u} M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.Carrier :=
    (uliftDiffeomorph (𝓡 3) M.Carrier).symm
  { Carrier := ULift.{u} M.Carrier
    topology := inferInstance
    charts := uliftChartedSpace _ _
    smooth := isManifold_ulift _ _
    hausdorff := inferInstance
    sigmaCompact := inferInstance
    connected := (Homeomorph.ulift : ULift.{u} M.Carrier ≃ₜ M.Carrier).connectedSpace_iff.mpr
      inferInstance
    orientation := uliftOrientation _ _ M.orientation
    metric := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross M.metric Φ
    basepoint := ULift.up M.basepoint
    curvature := by
      intro x v w hvw
      rw [DifferentialGeometry.Geometry.Curvature.Riemann.sectionalCurvature_pullbackMetricCross]
      refine M.curvature _ _ _ ?_
      let f := Φ.mfderivToContinuousLinearEquiv (by simp) x
      have h := hvw.map' (f.toLinearEquiv.toLinearMap)
        (LinearMap.ker_eq_bot.mpr f.injective)
      convert h using 1
      ext i
      fin_cases i <;> rfl
    complete := DifferentialGeometry.Geometry.Metric.riemannianMetricComplete_pullbackMetricCross
      M.complete Φ
    finite_volume := by
      let : MeasurableSpace M.Carrier := borel _
      have : BorelSpace M.Carrier := ⟨rfl⟩
      let : MeasurableSpace (ULift.{u} M.Carrier) := borel _
      have : BorelSpace (ULift.{u} M.Carrier) := ⟨rfl⟩
      rw [Analysis.Integration.Measure.riemannianVolumeMeasure_pullback_cross M.metric Φ,
        MeasureTheory.Measure.map_apply Φ.symm.continuous.measurable MeasurableSet.univ]
      exact M.finite_volume }

end DifferentialGeometry.RicciFlow.LongTime
