module

public import DifferentialGeometry.Geometry.Curvature.Metric.Relowering
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Energy.Basic
public import DifferentialGeometry.Geometry.Metric.Family.MetricDifference
public import DifferentialGeometry.Geometry.Curvature.Estimates
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

noncomputable section
open Bundle Filter Set
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

end DifferentialGeometry.RicciFlow

end

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

theorem tendsto_forwardUniqueDensity_zero_of_connectionDifferenceSq_tendsto
    {D₁ D₂ : RealTimeInterval}
    (S₁ : SolutionOn (I := I) (M := M) D₁)
    (S₂ : SolutionOn (I := I) (M := M) D₂)
    (hS₁ : IsSolutionOn S₁) (hS₂ : IsSolutionOn S₂)
    {a b : ℝ} (hab : a < b)
    (hcarrier₁ : Icc a b ⊆ D₁.carrier) (hcarrier₂ : Icc a b ⊆ D₂.carrier)
    (hinit : S₁.base.metric a = S₂.base.metric a) (x : M)
    (hconn : Tendsto
      (fun t => connectionDifferenceSq (S₁.base.metric t) (S₂.base.metric t) x)
      (𝓝[Ioo a b] a) (𝓝 0)) :
    Tendsto (fun t => forwardUniqueDensity S₁.base.metric S₂.base.metric t x)
      (𝓝[Ioo a b] a) (𝓝 0) := by
  have hg₁ : tensor0SFamilyContinuousOnSet 2 (Icc a b)
      (fun t y => metricTensorField (S₁.base.metric t) y) :=
    hS₁.smoothMetric.metricTensor_cont.mono hcarrier₁
  have hg₂ : tensor0SFamilyContinuousOnSet 2 (Icc a b)
      (fun t y => metricTensorField (S₂.base.metric t) y) :=
    hS₂.smoothMetric.metricTensor_cont.mono hcarrier₂
  have hmetric := Geometry.Metric.Family.tendsto_metricDiffSq_of_metricTensor_continuous
    S₁.base.metric S₂.base.metric hg₁ hg₂ (left_mem_Icc.mpr hab.le) hinit x
  have hmetric' := hmetric.mono_left (nhdsWithin_mono a Ioo_subset_Icc_self)
  have hrm₁ : tensor0SFamilyContinuousOnSet 4 (Icc a b)
      (fun t y => metricRm04At (S₁.base.metric t) y) :=
    hS₁.rm04Cont.mono hcarrier₁
  have hrm₂ : tensor0SFamilyContinuousOnSet 4 (Icc a b)
      (fun t y => metricRm04At (S₂.base.metric t) y) :=
    hS₂.rm04Cont.mono hcarrier₂
  have hcurv := DifferentialGeometry.Geometry.tendsto_rmDiffSq_of_metricTensor_continuous
    S₁.base.metric S₂.base.metric hg₁ hg₂ hrm₁ hrm₂
    (left_mem_Icc.mpr hab.le) hinit x
  have hcurv' := hcurv.mono_left (nhdsWithin_mono a Ioo_subset_Icc_self)
  simpa only [forwardUniqueDensity, zero_add] using (hmetric'.add hconn).add hcurv'

end DifferentialGeometry.RicciFlow

end
