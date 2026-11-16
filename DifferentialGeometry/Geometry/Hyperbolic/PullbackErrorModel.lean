module

public import DifferentialGeometry.Geometry.Metric.Pullback.PullbackModel
public import DifferentialGeometry.Geometry.Exponential.ChartJetBound
public import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Multilinear.Alternating.Wedge
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalSplitting
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

open DifferentialGeometry.Geometry.Riemannian.Exponential

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.TensorLieDeriv
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Manifold
open Bundle Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Hyperbolic

universe u

theorem errModel_eq (H : FiniteVolumeHyperbolicModel.{u}) (c : H.Carrier)
    {F : H.Carrier → H.Carrier} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ (extChartAt (𝓡 3) c).target)
    (hF : MDifferentiableAt (𝓡 3) (𝓡 3) F ((extChartAt (𝓡 3) c).symm y))
    (hFy : F ((extChartAt (𝓡 3) c).symm y) ∈ (extChartAt (𝓡 3) c).source) :
    tensor0SModelInChart (I := 𝓡 3) 2 c (fun q : H.Carrier =>
        ((continuousMultilinearCurryFin1 ℝ (TangentSpace (𝓡 3) q) ℝ).symm.toContinuousLinearMap.comp
          ((1 : ℝ) • localPullInner H.metric F q - H.metric.inner q)).uncurryLeft) y =
      Geometry.Metric.Pullback.pullbackErrorExpression H.metric H.metric c c
        (y, y + chartDisplacement (I := 𝓡 3) c F y,
          fderiv ℝ (extChartAt (𝓡 3) c ∘ F ∘ (extChartAt (𝓡 3) c).symm) y) := by
  have hy' : y ∈ (interiorChart (𝓡 3) ∞ c).target := by
    rw [interiorChart_target, (isOpen_extChartAt_target c).interior_eq]
    exact hy
  have hFy' : F ((extChartAt (𝓡 3) c).symm y) ∈ (interiorChart (𝓡 3) ∞ c).source := by
    rw [interiorChart_source, (isOpen_extChartAt_target c).interior_eq]
    exact ⟨by rwa [extChartAt_source] at hFy, (extChartAt (𝓡 3) c).map_source hFy⟩
  have h := Geometry.Metric.Pullback.pullbackError_model_eq H.metric H.metric F c c hy' hF hFy'
  have hu : y + chartDisplacement (I := 𝓡 3) c F y =
      (extChartAt (𝓡 3) c ∘ F ∘ (extChartAt (𝓡 3) c).symm) y := by
    simp only [chartDisplacement, Function.comp_apply]
    abel
  rw [hu, ← h]
  simp only [one_smul]

end DifferentialGeometry.Geometry.Hyperbolic
