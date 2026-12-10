module

public import Mathlib.Analysis.ODE.Gronwall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Energy.Vanishing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Measure.DensityRegularity
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity
public import DifferentialGeometry.Geometry.Metric.DensityUniqueness

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra
  (metricDiffAt metricDiffAt_apply metricDiffSq metricDiffSq_def)

open _root_.Bundle _root_.Manifold MeasureTheory Set DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped _root_.Manifold _root_.Topology ContDiff BigOperators

open DifferentialGeometry.Analysis.Integration.Measure.Family

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

theorem metric_eq_of_energy_zero_noncompact
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) {t : ℝ}
    (hdcont : Continuous (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x))
    (hidens : Integrable (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x)
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hE : forwardUniqueEnergy (I := I) (M := M) g₁ g₂ t = 0) :
    g₁ t = g₂ t := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  rw [forwardUniqueEnergy] at hE
  have hden_ae : (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x)
      =ᵐ[riemannianMeasureFamily (I := I) (M := M) g₁ t] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg
      (fun x => density_nonneg (I := I) g₁ g₂ t x) hidens).mp hE
  let : (riemannianMeasureFamily (I := I) (M := M) g₁ t).IsOpenPosMeasure := by
    rw [riemannianMeasureFamily_def]
    exact Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) (g₁ t)
  have hden : (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x) = 0 :=
    (Continuous.ae_eq_iff_eq (riemannianMeasureFamily (I := I) (M := M) g₁ t)
      hdcont continuous_const).mp hden_ae
  have hpoint : ∀ x : M, metricDiffSq (I := I) (g₁ t) (g₂ t) x = 0 := by
    intro x
    have hmnn : (0 : ℝ) ≤ metricDiffSq (I := I) (g₁ t) (g₂ t) x := by
      rw [metricDiffSq_def]
      exact DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_nonneg (g₁ t) x 2 _
    have hmle := metricDiffSq_le_dens g₁ g₂ t x
    rw [congrFun hden x] at hmle
    exact le_antisymm hmle hmnn
  have hcont : Continuous (fun x => metricDiffSq (I := I) (g₁ t) (g₂ t) x) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_cont (I := I) (M := M) (g₁ t) (metricTensorField (g₁ t) - metricTensorField (g₂ t))
  have hfun : (fun x => metricDiffSq (I := I) (g₁ t) (g₂ t) x) = fun _ => (0 : ℝ) :=
    funext hpoint
  refine DifferentialGeometry.metric_eq_of_integral_density_eq_zero (I := I) (M := M)
    (g₁ := g₁ t) (g₂ := g₂ t) hcont ?_ ?_
  · rw [hfun]
    exact integrable_zero M ℝ (riemannianMeasureFamily (I := I) (M := M) g₁ t)
  · rw [hfun]
    simp

theorem metric_eq_on_of_energy_deriv_bound
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (K : ℝ)
    (hcont : ContinuousOn
      (forwardUniqueEnergy (I := I) (M := M) g₁ g₂) (Set.Icc a b))
    (henergy' : ℝ → ℝ)
    (hderiv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (forwardUniqueEnergy (I := I) (M := M) g₁ g₂)
        (henergy' t) t)
    (hbound : ∀ t ∈ Set.Ioo a b,
      henergy' t ≤ K * forwardUniqueEnergy (I := I) (M := M) g₁ g₂ t)
    (hinitial : g₁ a = g₂ a)
    (hdcont : ∀ t ∈ Set.Icc a b,
      Continuous (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x))
    (hden : ∀ t ∈ Set.Icc a b,
      Integrable (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x)
        (riemannianMeasureFamily (I := I) (M := M) g₁ t)) :
    ∀ t ∈ Set.Icc a b, g₁ t = g₂ t := by
  have hzero : ∀ t ∈ Set.Icc a b,
      forwardUniqueEnergy (I := I) (M := M) g₁ g₂ t = 0 := by
    apply DifferentialGeometry.Analysis.ODE.gronwall_zero_on hab
      (forwardUniqueEnergy (I := I) (M := M) g₁ g₂) henergy' hcont
      (by
        simp only [forwardUniqueEnergy,
          density_eq_zero_of_eq (I := I) g₁ g₂ hinitial, integral_zero])
      (fun t _ => integral_nonneg fun x =>
        density_nonneg (I := I) g₁ g₂ t x)
      hderiv hbound
  intro t ht
  exact metric_eq_of_energy_zero_noncompact (I := I) g₁ g₂
    (hdcont t ht) (hden t ht) (hzero t ht)

structure NoncompactForwardUniquenessCriterion
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) (a b K : ℝ) (energy' : ℝ → ℝ) : Prop where
  interval : a < b
  energyCont : ContinuousOn
    (forwardUniqueEnergy (I := I) (M := M) g₁ g₂) (Set.Icc a b)
  energyDerivative : ∀ t ∈ Set.Ioo a b,
    HasDerivAt (forwardUniqueEnergy (I := I) (M := M) g₁ g₂) (energy' t) t
  energyBound : ∀ t ∈ Set.Ioo a b,
    energy' t ≤ K * forwardUniqueEnergy (I := I) (M := M) g₁ g₂ t
  initial : g₁ a = g₂ a
  densityCont : ∀ t ∈ Set.Icc a b,
    Continuous (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x)
  densityIntegrable : ∀ t ∈ Set.Icc a b,
    Integrable (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x)
      (riemannianMeasureFamily (I := I) (M := M) g₁ t)

theorem forward_unique_of_noncompact_criterion
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) {a b K : ℝ} {energy' : ℝ → ℝ}
    (h : NoncompactForwardUniquenessCriterion (I := I) g₁ g₂ a b K energy') :
    ∀ t ∈ Set.Icc a b, g₁ t = g₂ t := by
  exact metric_eq_on_of_energy_deriv_bound (I := I) g₁ g₂ h.interval K h.energyCont
    energy' h.energyDerivative h.energyBound h.initial h.densityCont h.densityIntegrable

end DifferentialGeometry.RicciFlow

end
