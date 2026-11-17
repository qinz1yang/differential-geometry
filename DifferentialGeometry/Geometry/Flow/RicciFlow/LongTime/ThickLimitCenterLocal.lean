module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitCenterDeficit
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Geometry.Metric.Volume.DeficitRealization
public import DifferentialGeometry.Geometry.Hyperbolic.Rigidity
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

section Realization

variable {W : Type*} [TopologicalSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold ThreeModel ∞ W] [T2Space W] [SigmaCompactSpace W]

local instance measurableSpaceW : MeasurableSpace W := borel W
private local instance borelW_O7 : BorelSpace W := ⟨rfl⟩

theorem deficit_ge_of_pullback {X : OrientedThreeStage.{u}} (m : X.Metric) {c T t : ℝ}
    (hTc : 0 < T + c) (ht : 0 < t)
    (hRlow : ∀ x, -(3 / (2 * (T + c))) ≤ metricScalarAt m x)
    (f : W → X.Carrier) (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f)
    (hinj : Function.Injective f) {B : Set W} (hB : MeasurableSet B) {κ : ℝ} (hκ : 0 ≤ κ)
    (hκB : ∀ y ∈ B, κ ≤ metricScalarAt (scaleMetric t⁻¹ (inv_pos.mpr ht)
      (localPullMetric m f hf)) y + 3 * t / (2 * (T + c))) :
    Real.sqrt t * κ * (riemannianVolumeMeasure ThreeModel W (scaleMetric t⁻¹ (inv_pos.mpr ht)
      (localPullMetric m f hf)) B).toReal ≤ metricDeficit m c T := by
  have h := DifferentialGeometry.Geometry.Metric.sqrt_mul_scalar_mul_volume_le_deficit (I := ThreeModel) (W := W)
    (X := X.Carrier) (m := m) (c := c) (T := T) (t := t) (hdim := by simp)
    hTc ht hRlow f hf hinj hB hκ hκB
  simpa only [metricDeficit] using h


end Realization

end DifferentialGeometry.RicciFlow.LongTime
