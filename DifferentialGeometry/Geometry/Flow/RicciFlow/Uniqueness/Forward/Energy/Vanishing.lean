module

public import DifferentialGeometry.Analysis.ODE.Gronwall.ClosedEdge
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Energy.Inequality
public import DifferentialGeometry.Analysis.Integration.Measure.PositiveWeight

public section

open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra
  (metricDiffAt metricDiffAt_apply metricDiffAt_self metricDiffSq metricDiffSq_def)

open Bundle _root_.Manifold MeasureTheory Set DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold _root_.Topology ContDiff BigOperators

open DifferentialGeometry.Analysis.Integration.Measure.Family
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M]
variable [CompactSpace M] [I.Boundaryless]

section EdgeValue

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
private theorem normSq0S_zero (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ) :
    normSq0S (I := I) g x s 0 = 0 :=
  ((tensor0SMetricData (I := I) g x s).inner_self_eq_zero_iff 0).2 rfl

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
private theorem eq_zero_of_normSq0S (g : SmoothRiemannianMetric I M) (x : M) (s : ℕ)
    {A : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace s I x} (h : normSq0S (I := I) g x s A = 0) : A = 0 :=
  ((tensor0SMetricData (I := I) g x s).inner_self_eq_zero_iff A).1 h

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem energy_nonneg (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) (t : ℝ) :
    0 ≤ forwardUniqueEnergy (I := I) (M := M) g₁ g₂ t :=
  integral_nonneg fun x => density_nonneg (I := I) g₁ g₂ t x

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem density_eq_zero_of_eq (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) {t : ℝ}
    (h : g₁ t = g₂ t) (x : M) :
    forwardUniqueDensity (I := I) g₁ g₂ t x = 0 := by
  rw [forwardUniqueDensity, metricDiffSq_def, connectionDifferenceSq_def, rmDiffSq_def, h]
  rw [metricDiffAt_self, connectionDifferenceLowAt_self, rmDiffLowAt_self,
    normSq0S_zero, normSq0S_zero, normSq0S_zero]
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem energy_eq_zero_of_eq (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) {t : ℝ}
    (h : g₁ t = g₂ t) :
    forwardUniqueEnergy (I := I) (M := M) g₁ g₂ t = 0 := by
  simp only [forwardUniqueEnergy, density_eq_zero_of_eq (I := I) g₁ g₂ h, integral_zero]

end EdgeValue

section EnergyZero

theorem energy_zero_on
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)
    (Adot : ℝ → (x : M) → DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x)
    (Sdot : ℝ → (x : M) → DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x)
    (Sfield : ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (Uflux : ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 5)
    (rem : ℝ → (x : M) → DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x)
    {a c ε δ C_A C_R C_Ric C_V C_U C_rem : ℝ}
    (hac : a < c)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (Ioo a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hdens : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => forwardUniqueDensity (I := I) g₁ g₂ p.1 p.2)
      (Ioo a c ×ˢ (Set.univ : Set M)))
    (hPDE₁ : ∀ t ∈ Ioo a c, ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun r : ℝ => (g₁ r).inner x X Y)
        ((-2 : ℝ) * metricRicciAt (I := I) (g₁ t) x
          (fun i : Fin 2 => if i = 0 then X else Y)) t)
    (hPDE₂ : ∀ t ∈ Ioo a c, ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun r : ℝ => (g₂ r).inner x X Y)
        ((-2 : ℝ) * metricRicciAt (I := I) (g₂ t) x
          (fun i : Fin 2 => if i = 0 then X else Y)) t)
    (hA : ∀ t ∈ Ioo a c, ∀ (x : M) (v : Fin 3 → TangentSpace I x),
      HasDerivAt (fun r : ℝ => connectionDifferenceLowAt (I := I) (g₁ r) (g₂ r) x v) (Adot t x v) t)
    (hS : ∀ t ∈ Ioo a c, ∀ (x : M) (v : Fin 4 → TangentSpace I x),
      HasDerivAt (fun r : ℝ => rmDiffLowAt (I := I) (g₁ r) (g₂ r) x v) (Sdot t x v) t)
    (hε : 0 < ε) (hδ : 0 < δ) (habs : δ * C_A + ε ≤ 1)
    (hcar : ∀ t ∈ Ioo a c, ∀ x, Sfield t x = rmDiffLowAt (I := I) (g₁ t) (g₂ t) x)
    (hSdec : ∀ t ∈ Ioo a c, ∀ x, Sdot t x =
      DifferentialGeometry.Geometry.Operator.roughLap0SField (I := I) (g₁ t) (Sfield t) x +
        DifferentialGeometry.Geometry.Operator.covDiv0SField (I := I) (g₁ t) (Uflux t) x + rem t x)
    (hUb : ∀ t ∈ Ioo a c, ∀ x, normSq0S (I := I) (g₁ t) x 5 (Uflux t x) ≤
      C_U * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hrem : ∀ t ∈ Ioo a c, ∀ x, normSq0S (I := I) (g₁ t) x 4 (rem t x) ≤
      C_rem * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hreact : ∀ t ∈ Ioo a c, ∀ x,
      movingReact0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₁ t) x)
          (metricDiffAt (I := I) (g₁ t) (g₂ t) x) +
        movingReact0S (I := I) (g₁ t) x 3 (metricRicciAt (I := I) (g₁ t) x)
          (connectionDifferenceLowAt (I := I) (g₁ t) (g₂ t) x) +
        movingReact0S (I := I) (g₁ t) x 4 (metricRicciAt (I := I) (g₁ t) x)
          (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x) ≤
      C_R * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hRic : ∀ t ∈ Ioo a c, ∀ x, normSq0S (I := I) (g₁ t) x 2
        (metricRicciAt (I := I) (g₁ t) x - metricRicciAt (I := I) (g₂ t) x) ≤
      C_Ric * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hAdot : ∀ t ∈ Ioo a c, ∀ x, normSq0S (I := I) (g₁ t) x 3 (Adot t x) ≤
      C_A * (forwardUniqueDensity (I := I) g₁ g₂ t x +
        normSq0S (I := I) (g₁ t) x 5 (DifferentialGeometry.Geometry.Operator.metricNabla0S (I := I) (g₁ t) (Sfield t) x)))
    (hvol : ∀ t ∈ Ioo a c, ∀ x, (1 / 2 : ℝ) * traceTimeDerivMetric (I := I) g₁ t x ≤ C_V)
    (hirest : ∀ t ∈ Ioo a c, Integrable (fun x => rateRest (I := I) g₁ g₂ Adot t x)
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hipair : ∀ t ∈ Ioo a c, Integrable
      (fun x => 2 * inner0S (I := I) (g₁ t) x 4 (Sdot t x)
        (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hilap : ∀ t ∈ Ioo a c, Integrable (fun x => inner0S (I := I) (g₁ t) x 4
        (DifferentialGeometry.Geometry.Operator.roughLap0SField (I := I) (g₁ t) (Sfield t) x) (Sfield t x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hidiv : ∀ t ∈ Ioo a c, Integrable (fun x => inner0S (I := I) (g₁ t) x 4
        (DifferentialGeometry.Geometry.Operator.covDiv0SField (I := I) (g₁ t) (Uflux t) x) (Sfield t x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hirem : ∀ t ∈ Ioo a c, Integrable
      (fun x => inner0S (I := I) (g₁ t) x 4 (rem t x) (Sfield t x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hinab : ∀ t ∈ Ioo a c, Integrable (fun x => inner0S (I := I) (g₁ t) x 5
        (DifferentialGeometry.Geometry.Operator.metricNabla0S (I := I) (g₁ t) (Sfield t) x) (Uflux t x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hidis : ∀ t ∈ Ioo a c, Integrable (fun x => normSq0S (I := I) (g₁ t) x 5
        (DifferentialGeometry.Geometry.Operator.metricNabla0S (I := I) (g₁ t) (Sfield t) x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hidens : ∀ t ∈ Ioo a c, Integrable (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x)
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hinit : g₁ a = g₂ a)
    (hcont : ContinuousOn (forwardUniqueEnergy (I := I) (M := M) g₁ g₂) (Icc a c)) :
    ∀ t ∈ Icc a c, forwardUniqueEnergy (I := I) (M := M) g₁ g₂ t = 0 := by
  refine DifferentialGeometry.Analysis.ODE.gronwall_zero_on
    (K := C_R + 4 * C_Ric + 2 + δ * C_A + δ⁻¹ + C_V + ε⁻¹ * C_U + C_rem) hac
    (forwardUniqueEnergy (I := I) (M := M) g₁ g₂)
    (forwardUniqueRate (I := I) (M := M) g₁ g₂ Adot Sdot)
    hcont (energy_eq_zero_of_eq (I := I) g₁ g₂ hinit)
    (fun t _ => energy_nonneg (I := I) g₁ g₂ t)
    (fun t ht => forwardUniqueEnergy_hasDerivAt (I := I) g₁ g₂ Adot Sdot isOpen_Ioo ht
      hgram hdens (hPDE₁ t ht) (hPDE₂ t ht) (hA t ht) (hS t ht))
    (fun t ht => ?_)
  have hle := forwardUniqueRate_le (I := I) g₁ g₂ Adot Sdot (Sfield t) (Uflux t) (rem t)
    hε hδ habs (hcar t ht) (hSdec t ht) (hUb t ht) (hrem t ht) (hreact t ht) (hRic t ht)
    (hAdot t ht) (hvol t ht) (hirest t ht) (hipair t ht) (hilap t ht) (hidiv t ht)
    (hirem t ht) (hinab t ht) (hidis t ht) (hidens t ht)
  have hD := dissipation_nonneg (I := I) (M := M) g₁ (Sfield t) t
  linarith

end EnergyZero

section IntegralZero

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem metric_eq_of_energy_zero (g₁ g₂ : ℝ → SmoothRiemannianMetric I M) {t : ℝ}
    (hdcont : Continuous (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x))
    (hidens : Integrable (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x)
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hE : forwardUniqueEnergy (I := I) (M := M) g₁ g₂ t = 0) :
    g₁ t = g₂ t := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  rw [forwardUniqueEnergy] at hE
  have hdenzero : ∀ x : M,
      forwardUniqueDensity (I := I) g₁ g₂ t x = 0 := by
    let : (riemannianMeasureFamily (I := I) (M := M) g₁ t).IsOpenPosMeasure := by
      rw [riemannianMeasureFamily_def]
      exact Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) (g₁ t)
    apply DifferentialGeometry.Analysis.Integration.Measure.eq_zero_of_integral_mul_pos_weight_eq_zero
      (μ := riemannianMeasureFamily (I := I) (M := M) g₁ t)
      (ρ := fun _ => (1 : ℝ))
      (Sq := fun x => forwardUniqueDensity (I := I) g₁ g₂ t x)
      continuous_const (fun _ => zero_lt_one)
      (by simpa only [one_mul] using hdcont)
      (fun x => density_nonneg (I := I) g₁ g₂ t x)
    · simpa only [one_mul] using hidens
    · simpa only [one_mul] using hE
  refine SmoothRiemannianMetric.ext_inner ?_
  intro x X Y
  have hx : forwardUniqueDensity (I := I) g₁ g₂ t x = 0 := hdenzero x
  have hmnn : (0 : ℝ) ≤ metricDiffSq (I := I) (g₁ t) (g₂ t) x := by
    rw [metricDiffSq_def]
    exact normSq0S_nonneg (I := I) (g₁ t) x 2 _
  have hmle := metricDiffSq_le_dens (I := I) g₁ g₂ t x
  have hm : normSq0S (I := I) (g₁ t) x 2
      (metricDiffAt (I := I) (g₁ t) (g₂ t) x) = 0 := by
    rw [← metricDiffSq_def]
    linarith
  have h0 : metricDiffAt (I := I) (g₁ t) (g₂ t) x = 0 :=
    eq_zero_of_normSq0S (I := I) (g₁ t) x 2 hm
  have hval := congrArg (fun A : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x =>
    A (fun i : Fin 2 => if i = 0 then X else Y)) h0
  simp only [metricDiffAt_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.zero_apply] at hval
  norm_num at hval
  linarith [hval]

end IntegralZero

section Capstone

theorem metrics_eq_on
    (g₁ g₂ : ℝ → SmoothRiemannianMetric I M)
    (Adot : ℝ → (x : M) → DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x)
    (Sdot : ℝ → (x : M) → DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x)
    (Sfield : ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4)
    (Uflux : ℝ → DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 5)
    (rem : ℝ → (x : M) → DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x)
    {a c ε δ C_A C_R C_Ric C_V C_U C_rem : ℝ}
    (hac : a < c)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g₁ p.1) x₀ p.2 i j)
        (Ioo a c ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    (hdens : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => forwardUniqueDensity (I := I) g₁ g₂ p.1 p.2)
      (Ioo a c ×ˢ (Set.univ : Set M)))
    (hPDE₁ : ∀ t ∈ Ioo a c, ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun r : ℝ => (g₁ r).inner x X Y)
        ((-2 : ℝ) * metricRicciAt (I := I) (g₁ t) x
          (fun i : Fin 2 => if i = 0 then X else Y)) t)
    (hPDE₂ : ∀ t ∈ Ioo a c, ∀ (x : M) (X Y : TangentSpace I x),
      HasDerivAt (fun r : ℝ => (g₂ r).inner x X Y)
        ((-2 : ℝ) * metricRicciAt (I := I) (g₂ t) x
          (fun i : Fin 2 => if i = 0 then X else Y)) t)
    (hA : ∀ t ∈ Ioo a c, ∀ (x : M) (v : Fin 3 → TangentSpace I x),
      HasDerivAt (fun r : ℝ => connectionDifferenceLowAt (I := I) (g₁ r) (g₂ r) x v) (Adot t x v) t)
    (hS : ∀ t ∈ Ioo a c, ∀ (x : M) (v : Fin 4 → TangentSpace I x),
      HasDerivAt (fun r : ℝ => rmDiffLowAt (I := I) (g₁ r) (g₂ r) x v) (Sdot t x v) t)
    (hε : 0 < ε) (hδ : 0 < δ) (habs : δ * C_A + ε ≤ 1)
    (hcar : ∀ t ∈ Ioo a c, ∀ x, Sfield t x = rmDiffLowAt (I := I) (g₁ t) (g₂ t) x)
    (hSdec : ∀ t ∈ Ioo a c, ∀ x, Sdot t x =
      DifferentialGeometry.Geometry.Operator.roughLap0SField (I := I) (g₁ t) (Sfield t) x +
        DifferentialGeometry.Geometry.Operator.covDiv0SField (I := I) (g₁ t) (Uflux t) x + rem t x)
    (hUb : ∀ t ∈ Ioo a c, ∀ x, normSq0S (I := I) (g₁ t) x 5 (Uflux t x) ≤
      C_U * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hrem : ∀ t ∈ Ioo a c, ∀ x, normSq0S (I := I) (g₁ t) x 4 (rem t x) ≤
      C_rem * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hreact : ∀ t ∈ Ioo a c, ∀ x,
      movingReact0S (I := I) (g₁ t) x 2 (metricRicciAt (I := I) (g₁ t) x)
          (metricDiffAt (I := I) (g₁ t) (g₂ t) x) +
        movingReact0S (I := I) (g₁ t) x 3 (metricRicciAt (I := I) (g₁ t) x)
          (connectionDifferenceLowAt (I := I) (g₁ t) (g₂ t) x) +
        movingReact0S (I := I) (g₁ t) x 4 (metricRicciAt (I := I) (g₁ t) x)
          (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x) ≤
      C_R * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hRic : ∀ t ∈ Ioo a c, ∀ x, normSq0S (I := I) (g₁ t) x 2
        (metricRicciAt (I := I) (g₁ t) x - metricRicciAt (I := I) (g₂ t) x) ≤
      C_Ric * forwardUniqueDensity (I := I) g₁ g₂ t x)
    (hAdot : ∀ t ∈ Ioo a c, ∀ x, normSq0S (I := I) (g₁ t) x 3 (Adot t x) ≤
      C_A * (forwardUniqueDensity (I := I) g₁ g₂ t x +
        normSq0S (I := I) (g₁ t) x 5 (DifferentialGeometry.Geometry.Operator.metricNabla0S (I := I) (g₁ t) (Sfield t) x)))
    (hvol : ∀ t ∈ Ioo a c, ∀ x, (1 / 2 : ℝ) * traceTimeDerivMetric (I := I) g₁ t x ≤ C_V)
    (hirest : ∀ t ∈ Ioo a c, Integrable (fun x => rateRest (I := I) g₁ g₂ Adot t x)
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hipair : ∀ t ∈ Ioo a c, Integrable
      (fun x => 2 * inner0S (I := I) (g₁ t) x 4 (Sdot t x)
        (rmDiffLowAt (I := I) (g₁ t) (g₂ t) x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hilap : ∀ t ∈ Ioo a c, Integrable (fun x => inner0S (I := I) (g₁ t) x 4
        (DifferentialGeometry.Geometry.Operator.roughLap0SField (I := I) (g₁ t) (Sfield t) x) (Sfield t x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hidiv : ∀ t ∈ Ioo a c, Integrable (fun x => inner0S (I := I) (g₁ t) x 4
        (DifferentialGeometry.Geometry.Operator.covDiv0SField (I := I) (g₁ t) (Uflux t) x) (Sfield t x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hirem : ∀ t ∈ Ioo a c, Integrable
      (fun x => inner0S (I := I) (g₁ t) x 4 (rem t x) (Sfield t x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hinab : ∀ t ∈ Ioo a c, Integrable (fun x => inner0S (I := I) (g₁ t) x 5
        (DifferentialGeometry.Geometry.Operator.metricNabla0S (I := I) (g₁ t) (Sfield t) x) (Uflux t x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hidis : ∀ t ∈ Ioo a c, Integrable (fun x => normSq0S (I := I) (g₁ t) x 5
        (DifferentialGeometry.Geometry.Operator.metricNabla0S (I := I) (g₁ t) (Sfield t) x))
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hidens : ∀ t ∈ Icc a c, Integrable (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x)
      (riemannianMeasureFamily (I := I) (M := M) g₁ t))
    (hdcont : ∀ t ∈ Icc a c, Continuous (fun x => forwardUniqueDensity (I := I) g₁ g₂ t x))
    (hinit : g₁ a = g₂ a)
    (hcont : ContinuousOn (forwardUniqueEnergy (I := I) (M := M) g₁ g₂) (Icc a c)) :
    ∀ t ∈ Icc a c, g₁ t = g₂ t := by
  have hzero := energy_zero_on (I := I) g₁ g₂ Adot Sdot Sfield Uflux rem hac hgram hdens
    hPDE₁ hPDE₂ hA hS hε hδ habs hcar hSdec hUb hrem hreact hRic hAdot hvol hirest hipair
    hilap hidiv hirem hinab hidis (fun t ht => hidens t (Ioo_subset_Icc_self ht)) hinit hcont
  exact fun t ht => metric_eq_of_energy_zero (I := I) g₁ g₂ (hdcont t ht) (hidens t ht)
    (hzero t ht)

end Capstone

end DifferentialGeometry.RicciFlow

end
