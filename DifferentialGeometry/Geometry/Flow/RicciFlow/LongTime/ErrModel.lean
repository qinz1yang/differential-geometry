import Mathlib
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ChartJets
import DifferentialGeometry.Geometry.Metric.Convergence.ReferenceChange
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CompGeometry
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HChart_O43
import DifferentialGeometry.Geometry.Metric.Pullback.PullbackModel
import DifferentialGeometry.Geometry.Exponential.ChartJetBound
import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.CompBridge_S60

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.TensorLieDeriv
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Manifold
open Bundle Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem errModel_eq_O43 (H : FiniteVolumeHyperbolicModel.{u}) (c : H.Carrier)
    {F : H.Carrier → H.Carrier} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ (extChartAt (𝓡 3) c).target)
    (hF : MDifferentiableAt (𝓡 3) (𝓡 3) F ((extChartAt (𝓡 3) c).symm y))
    (hFy : F ((extChartAt (𝓡 3) c).symm y) ∈ (extChartAt (𝓡 3) c).source) :
    tensor0SModelInChart (I := 𝓡 3) 2 c (fun q : H.Carrier =>
        ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) q) ℝ).symm.toContinuousLinearMap.comp
          ((1 : ℝ) • localPullInner H.metric F q - H.metric.inner q)).uncurryLeft) y =
      pullbackErrorExpression_O43 H.metric H.metric c c
        (y, y + chartDisplacement_CX3 (I := 𝓡 3) c F y,
          fderiv ℝ (extChartAt (𝓡 3) c ∘ F ∘ (extChartAt (𝓡 3) c).symm) y) := by
  have hy' : y ∈ (interiorChart (𝓡 3) ∞ c).target := by
    rw [interiorChart_target, (isOpen_extChartAt_target c).interior_eq]
    exact hy
  have hFy' : F ((extChartAt (𝓡 3) c).symm y) ∈ (interiorChart (𝓡 3) ∞ c).source := by
    rw [interiorChart_source, (isOpen_extChartAt_target c).interior_eq]
    exact ⟨by rwa [extChartAt_source] at hFy, (extChartAt (𝓡 3) c).map_source hFy⟩
  have h := pullbackError_model_eq_O43 H.metric H.metric F c c hy' hF hFy'
  have hu : y + chartDisplacement_CX3 (I := 𝓡 3) c F y =
      (extChartAt (𝓡 3) c ∘ F ∘ (extChartAt (𝓡 3) c).symm) y := by
    simp only [chartDisplacement_CX3, Function.comp_apply]
    abel
  rw [hu, ← h]
  simp only [one_smul]

end DifferentialGeometry.RicciFlow.LongTime
