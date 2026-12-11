module

public import DifferentialGeometry.Geometry.Curvature.Metric.Relowering
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Energy.Basic
public import DifferentialGeometry.Geometry.Metric.Family.MetricDifference
public import DifferentialGeometry.Geometry.Curvature.Estimates
public import Mathlib.Topology.Instances.Matrix

public section

noncomputable section
open Bundle Filter Set
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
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
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

theorem tendsto_forwardUniqueDensity_zero_of_connectionDifferenceSq_tendsto
    {D₁ D₂ : Analysis.TimeInterval.RealTimeInterval}
    (S₁ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (S₂ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS₁ : IsSolutionOn S₁ D₁) (hS₂ : IsSolutionOn S₂ D₂)
    {a b : ℝ} (hab : a < b)
    (hcarrier₁ : Icc a b ⊆ D₁.carrier) (hcarrier₂ : Icc a b ⊆ D₂.carrier)
    (hinit : S₁.metric a = S₂.metric a) (x : M)
    (hconn : Tendsto
      (fun t => connectionDifferenceSq (S₁.metric t) (S₂.metric t) x)
      (𝓝[Ioo a b] a) (𝓝 0)) :
    Tendsto (fun t => forwardUniqueDensity S₁.metric S₂.metric t x)
      (𝓝[Ioo a b] a) (𝓝 0) := by
  have hg₁ : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet 2 (Icc a b)
      (fun t y => metricTensorField (S₁.metric t) y) :=
    hS₁.smoothMetric.metricTensor_cont.mono hcarrier₁
  have hg₂ : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet 2 (Icc a b)
      (fun t y => metricTensorField (S₂.metric t) y) :=
    hS₂.smoothMetric.metricTensor_cont.mono hcarrier₂
  have hmetric := Geometry.Metric.Family.tendsto_metricDiffSq_of_metricTensor_continuous
    S₁.metric S₂.metric hg₁ hg₂ (left_mem_Icc.mpr hab.le) hinit x
  have hmetric' := hmetric.mono_left (nhdsWithin_mono a Ioo_subset_Icc_self)
  have hrm₁ : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet 4 (Icc a b)
      (fun t y => metricRm04At (S₁.metric t) y) :=
    hS₁.rm04Cont.mono hcarrier₁
  have hrm₂ : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet 4 (Icc a b)
      (fun t y => metricRm04At (S₂.metric t) y) :=
    hS₂.rm04Cont.mono hcarrier₂
  have hcurv := DifferentialGeometry.Geometry.tendsto_rmDiffSq_of_metricTensor_continuous
    S₁.metric S₂.metric hg₁ hg₂ hrm₁ hrm₂
    (left_mem_Icc.mpr hab.le) hinit x
  have hcurv' := hcurv.mono_left (nhdsWithin_mono a Ioo_subset_Icc_self)
  simpa only [forwardUniqueDensity, zero_add] using (hmetric'.add hconn).add hcurv'

end DifferentialGeometry.RicciFlow

end
