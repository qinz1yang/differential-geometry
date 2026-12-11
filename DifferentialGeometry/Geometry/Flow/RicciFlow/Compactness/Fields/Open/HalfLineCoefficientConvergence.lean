module

public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.ClosedHalfLineSolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.ClosedRegularity
public import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.WithinSmoothness
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.Pseudo.Pi
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.UniformSpace.Pi
import all Mathlib.Topology.VectorBundle.Constructions

public section

noncomputable section


open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData

open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem tendstoUniformlyOn_chart_coefficients_at_zero
    (Phi : Foundations.PointedCGHMaps X P subseq) {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi} (htgt : TargetIsSigmaCompact Phi)
    (co : HalfLineMetricConvergenceData Phi R bf hsrc)
    (hcarrier : X.D.carrier = Iic 0) (hregular : Iio 0 ⊆ X.D.regular)
    (α : P.M) {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (extChartAt I α).target)
    {a : ℝ} (ha : a < 0) (tau : ℕ → ℝ)
    (htau : ∀ n, tau n ∈ Icc a 0) (htend : Tendsto tau atTop (𝓝 0)) :
    TendstoUniformlyOn
      (fun n y (ijk : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
          Fin (Module.finrank ℝ E)) =>
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (co.gInf (tau n)) α ijk.1 ijk.2.1 y,
          chartRicciTensor (co.gInf (tau n)) α ijk.1 ijk.2.1 y,
          ChartBridge.Christoffel.chartChristoffel (co.gInf (tau n)) α ijk.1 ijk.2.1 ijk.2.2 y))
      (fun y (ijk : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
          Fin (Module.finrank ℝ E)) =>
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (co.gInf 0) α ijk.1 ijk.2.1 y,
          chartRicciTensor (co.gInf 0) α ijk.1 ijk.2.1 y,
          ChartBridge.Christoffel.chartChristoffel (co.gInf 0) α ijk.1 ijk.2.1 ijk.2.2 y))
      atTop K := by
  classical
  let S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := P.M) := { metric := co.gInf }
  have hS : IsSolutionOn S (X.D) := co.isSolutionOn (htgt := htgt) Phi hcarrier hregular
  have hslab : Icc (a - 1) 0 ⊆ X.D.carrier := by
    rw [hcarrier]
    exact Icc_subset_Iic_self
  have hreg : Ioo (a - 1) 0 ⊆ X.D.regular :=
    Ioo_subset_Iio_self.trans hregular
  have hmet := solution_metricCLMSection_contMDiffOn_closed S hS
    (sub_lt_self a zero_lt_one) ha hslab hreg
  have hgram (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
      (fun z : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (co.gInf z.1) α i j z.2)
      (Icc a 0 ×ˢ interior (extChartAt I α).target) :=
    DifferentialGeometry.Geometry.Metric.Family.Regularity.chartGramOnE_contDiffOn_of_contMDiffOn co.gInf hmet α i j
  have hwithin : DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.chartGramFamilySmoothWithinOn co.gInf α (Icc a 0) := by
    intro i j t y ht hy
    exact hgram i j (t, y) ⟨ht, hy⟩
  let V : ℝ × E → (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
      Fin (Module.finrank ℝ E) → ℝ × ℝ × ℝ) := fun z ijk =>
    (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (co.gInf z.1) α ijk.1 ijk.2.1 z.2,
      chartRicciTensor (co.gInf z.1) α ijk.1 ijk.2.1 z.2,
      ChartBridge.Christoffel.chartChristoffel (co.gInf z.1) α ijk.1 ijk.2.1 ijk.2.2 z.2)
  have hV : ContinuousOn V (Icc a 0 ×ˢ interior (extChartAt I α).target) := by
    apply continuousOn_pi.mpr
    intro ijk
    apply (hgram ijk.1 ijk.2.1).continuousOn.prodMk
    apply ContinuousOn.prodMk
    · intro z hz
      exact (DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.chartRicciTensor_contDiffWithinAt co.gInf α hwithin
        ijk.1 ijk.2.1 hz.1 hz.2).continuousWithinAt
    · intro z hz
      exact (DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.chartChristoffel_contDiffWithinAt co.gInf α hwithin
        ijk.1 ijk.2.1 ijk.2.2 hz.1 hz.2).continuousWithinAt
  have hKi : K ⊆ interior (extChartAt I α).target := by
    rwa [(isOpen_extChartAt_target (I := I) α).interior_eq]
  have hzero : (0 : ℝ) ∈ Icc a 0 := ⟨ha.le, le_rfl⟩
  have htendWithin : Tendsto tau atTop (𝓝[Icc a 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨htend, Eventually.of_forall htau⟩
  change TendstoUniformlyOn (fun n y => V (tau n, y)) (fun y => V (0, y)) atTop K
  rw [Metric.tendstoUniformlyOn_iff]
  intro epsilon hepsilon
  obtain ⟨W, hW, hsmall⟩ := hK.mem_uniformity_of_prod
    (f := fun t y => V (t, y)) (hV.mono (prod_mono Subset.rfl hKi)) hzero
    (Metric.dist_mem_uniformity hepsilon)
  filter_upwards [htendWithin.eventually hW] with n hn
  intro y hy
  have hsmall' := hsmall (tau n) hn y hy
  change dist (V (tau n, y)) (V (0, y)) < epsilon at hsmall'
  rw [dist_comm]
  exact hsmall'

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData
