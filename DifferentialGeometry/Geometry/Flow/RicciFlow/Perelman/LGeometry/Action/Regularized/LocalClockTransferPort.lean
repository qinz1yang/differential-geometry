import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.VelocityComposition
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Continuity.CarrierBaseTime
import DifferentialGeometry.Geometry.Metric.Family.Comparison
import DifferentialGeometry.Geometry.Metric.Family.TimeDerivative
import DifferentialGeometry.Geometry.Metric.Defs
import DifferentialGeometry.Analysis.Calculus.Variation.ClockReparametrization
import DifferentialGeometry.Geometry.Metric.Family.ExponentialComparison
import DifferentialGeometry.Geometry.Metric.Family.TimeComposition
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Defs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology Interval

namespace DifferentialGeometry.RicciFlow.Perelman

variable {E F M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace F] {I : ModelWithCorners ℝ E F}
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {D : RealTimeInterval}

private def clockInterval (D : RealTimeInterval) (T c : ℝ)
    (hc : T - c ^ 2 ∈ D.carrier) : RealTimeInterval where
  carrier := (fun s => T - s ^ 2) ⁻¹' D.carrier
  regular := (fun s => T - s ^ 2) ⁻¹' D.regular
  initial := c
  initial_mem := hc
  regular_subset := fun s hs => D.regular_subset hs
  regular_isOpen := D.regular_isOpen.preimage (by fun_prop)
  regular_mem_nhds := by
    intro s hs
    exact (by fun_prop : Continuous (fun s : ℝ => T - s ^ 2)).continuousAt.preimage_mem_nhds
      (D.regular_mem_nhds hs)

private theorem exists_clock_metric_exp_comparison
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T c d : ℝ} (hc : 0 < c) (hcd : c ≤ d)
    (hreg : ∀ s ∈ Icc c d, T - s ^ 2 ∈ D.regular) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc c d, ∀ t ∈ Icc c d,
      ∀ y : M, ∀ z : TangentSpace I y,
        (S.base.metric (T - s ^ 2)).inner y z z ≤
          Real.exp (K * |s - t|) * (S.base.metric (T - t ^ 2)).inner y z z := by
  have _ : 0 < c := hc
  let D' : RealTimeInterval := clockInterval D T c
    (D.regular_subset (hreg c ⟨le_rfl, hcd⟩))
  have hreg' : Icc c d ⊆ D'.regular := fun s hs => hreg s hs
  have hg' : MetricFamilySmoothOn (I := I) (M := M) D'
      (fun s => S.base.metric (T - s ^ 2)) := by
    have h : MetricFamilySmoothOn (I := I) (M := M) D'
        (S.family.metric ∘ fun s => T - s ^ 2) :=
      hS.smoothMetric.comp_time (D' := D') (f := fun s => T - s ^ 2)
        (by fun_prop) (by fun_prop) (fun s hs => hs) (fun s hs => hs)
    change MetricFamilySmoothOn (I := I) (M := M) D'
      (S.family.metric ∘ fun s => T - s ^ 2)
    exact h
  obtain ⟨K, hK, hbound⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_exp_mul_inner_le_of_smoothMetricFamily
      (I := I) (M := M) hg' hreg'
  exact ⟨K, hK, hbound⟩

private theorem eventually_exists_contDiff_clock_warp_action_le
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T c v d : ℝ} (hc : 0 < c) (hcv : c < v) (hvd : v < d)
    (hreg : ∀ s ∈ Icc c d, T - s ^ 2 ∈ D.regular)
    (E₀ ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 v, c < w ∧ w < d ∧
      ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ EqOn θ id (Iic c) ∧ θ v = w ∧
        ∀ (α : ℝ → M), ContMDiff 𝓘(ℝ, ℝ) I 1 α →
          lRegularizedAction S T α c w ≤ E₀ →
          lRegularizedAction S T (α ∘ θ) c v ≤ lRegularizedAction S T α c w + ε := by
  have _ : 0 < c := hc
  have hcdle : c ≤ d := hcv.le.trans hvd.le
  let D' : RealTimeInterval := clockInterval D T c
    (D.regular_subset (hreg c ⟨le_rfl, hcdle⟩))
  let g : ℝ → SmoothRiemannianMetric I M := fun s => S.base.metric (T - s ^ 2)
  let φ : ℝ → M → ℝ := fun s y => 2 * s ^ 2 * S.scalar (T - s ^ 2) y
  have hreg' : Icc c d ⊆ D'.regular := fun s hs => hreg s hs
  have hg' : MetricFamilySmoothOn (I := I) (M := M) D' g := by
    have h : MetricFamilySmoothOn (I := I) (M := M) D'
        (S.family.metric ∘ fun s => T - s ^ 2) :=
      hS.smoothMetric.comp_time (D' := D') (f := fun s => T - s ^ 2)
        (by fun_prop) (by fun_prop) (fun s hs => hs) (fun s hs => hs)
    change MetricFamilySmoothOn (I := I) (M := M) D' g
    exact h
  have hφ : ContinuousOn (fun p : ℝ × M => φ p.1 p.2) (D'.regular ×ˢ univ) := by
    have hscalar : ContinuousOn (fun p : ℝ × M => S.scalar (T - p.1 ^ 2) p.2)
        (D'.regular ×ˢ univ) := by
      apply hS.scalarCont.comp (f := fun p : ℝ × M => (T - p.1 ^ 2, p.2))
        ((by fun_prop : Continuous (fun p : ℝ × M => (T - p.1 ^ 2, p.2))).continuousOn)
      intro p hp
      exact ⟨D.regular_subset hp.1, mem_univ _⟩
    have htime : Continuous (fun p : ℝ × M => 2 * p.1 ^ 2) := by fun_prop
    exact htime.continuousOn.mul hscalar
  obtain ⟨K, hK, hexp⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_exp_mul_inner_le_of_smoothMetricFamily
      (I := I) (M := M) hg' hreg'
  have hmain :=
    DifferentialGeometry.Analysis.Calculus.eventually_exists_contDiff_clock_reparametrization_action_le
      (I := I) (M := M) (D := D') (g := g) (φ := φ) (c := c) (d := d) (v := v)
      (E₀ := E₀) (ε := ε) hg' D'.regular_isOpen hreg' subset_rfl hφ hc hcv hvd
      ⟨K, hK, hexp⟩ hε
  have hact_eq : ∀ (β : ℝ → M) (a b : ℝ),
      DifferentialGeometry.Analysis.Calculus.action g φ β a b =
        lRegularizedAction S T β a b := by
    intro β a b
    unfold DifferentialGeometry.Analysis.Calculus.action
      DifferentialGeometry.Analysis.Calculus.lagrangian
      lRegularizedAction lRegularizedLagrangian lVelocity g φ
      DifferentialGeometry.Geometry.Riemannian.Variation.curveVelocity
    apply intervalIntegral.integral_congr
    intro s hs
    rfl
  filter_upwards [hmain] with w hw
  obtain ⟨hcw, hwd, θ, hθ, hid, hvθ, hbound⟩ := hw
  refine ⟨hcw, hwd, θ, hθ, hid, hvθ, ?_⟩
  intro α hα hact
  have h1 := hact_eq α c w
  have h2 := hact_eq (α ∘ θ) c v
  rw [← h1] at hact
  have hb := hbound α hα hact
  rwa [h1, h2] at hb

end DifferentialGeometry.RicciFlow.Perelman
