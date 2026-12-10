module

public import Mathlib.Analysis.Calculus.MeanValue
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Family
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.Family
public import DifferentialGeometry.Analysis.Integration.Measure.Family.VolumeVariation

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic

open MeasureTheory Set
open DifferentialGeometry.Analysis.Integration.Measure.Family
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem hasDerivAt_integral_eq_zero_of_conjugate_heat
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) ℝ)
    (σ u : ℝ → M → ℝ) {t : ℝ}
    (hg : MetricFamilyRegularAt (I := I) (metricFamilyForMeasure G))
    (hu : FunctionRegularAt u)
    (huSmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (htrace : ∀ x, traceTimeDerivMetricAt (I := I) G t x = -2 * σ t x)
    (hconj : ∀ x,
      deriv (fun s => u s x) t =
        -ΔG (I := I) (G.metric t) ⟨u t, huSmooth⟩ x + σ t x * u t x) :
    HasDerivAt
      (fun s => ∫ x, u s x ∂(volumeMeasureFamily (I := I) (M := M) G s)) 0 t := by
  have hvariation := DifferentialGeometry.Analysis.Integration.Measure.Family.volume_variation_formula
    (I := I) (M := M) (g_fam := metricFamilyForMeasure G) (f := u) (t₀ := t)
    hg hu
  have hvariation' : HasDerivAt
      (fun s => ∫ x, u s x ∂(volumeMeasureFamily (I := I) (M := M) G s))
      (∫ x, (deriv (fun s => u s x) t - σ t x * u t x)
        ∂(volumeMeasureFamily (I := I) (M := M) G t)) t := by
    refine hvariation.congr_deriv ?_
    apply integral_congr_ae
    filter_upwards with x
    have htrace' : traceTimeDerivMetric (I := I)
        (metricFamilyForMeasure (I := I) (M := M) G) t x = -2 * σ t x :=
      htrace x
    rw [htrace']
    ring
  have hgreen := integral_smul_laplacian_sub_eq_zero_family
    (I := I) (M := M) (fun s : ℝ => G.metric s)
    (f := fun _ : M => (1 : ℝ)) (h := u t) contMDiff_const huSmooth t
  have hlap :
      (∫ x, ΔG (I := I) (G.metric t) ⟨u t, huSmooth⟩ x
        ∂(volumeMeasureFamily (I := I) (M := M) G t)) = 0 := by
    have hconst (x : M) :
        ΔG (I := I) (G.metric t) ⟨fun _ : M => (1 : ℝ), contMDiff_const⟩ x = 0 := by
      convert Δ_g_const (I := I) (G.metric t) 1 x
      rfl
    simp only [one_mul, hconst, mul_zero, sub_zero] at hgreen
    change (∫ x, ΔG (I := I) (G.metric t) ⟨u t, huSmooth⟩ x
      ∂(riemannianMeasureFamily (I := I) (M := M) (fun s => G.metric s) t)) = 0
    exact hgreen
  have hmass :
      (∫ x, (deriv (fun s => u s x) t - σ t x * u t x)
        ∂(volumeMeasureFamily (I := I) (M := M) G t)) = 0 := by
    calc
      (∫ x, (deriv (fun s => u s x) t - σ t x * u t x)
          ∂(volumeMeasureFamily (I := I) (M := M) G t)) =
          ∫ x, -ΔG (I := I) (G.metric t) ⟨u t, huSmooth⟩ x
            ∂(volumeMeasureFamily (I := I) (M := M) G t) := by
        apply integral_congr_ae
        filter_upwards with x
        rw [hconj x]
        ring
      _ = 0 := by rw [integral_neg, hlap, neg_zero]
  exact hvariation'.congr_deriv hmass

theorem integral_eq_of_conjugate_heat
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) ℝ)
    (σ u : ℝ → M → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hg : MetricFamilyRegularAt (I := I) (metricFamilyForMeasure G))
    (hu : FunctionRegularAt u)
    (huSmooth : ∀ t ∈ Icc a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (htrace : ∀ t ∈ Icc a b, ∀ x,
      traceTimeDerivMetricAt (I := I) G t x = -2 * σ t x)
    (hconj : ∀ (t : ℝ) (ht : t ∈ Icc a b) (x : M),
      deriv (fun s => u s x) t =
        -ΔG (I := I) (G.metric t) ⟨u t, huSmooth t ht⟩ x + σ t x * u t x) :
    (∫ x, u b x ∂(volumeMeasureFamily (I := I) (M := M) G b)) =
      ∫ x, u a x ∂(volumeMeasureFamily (I := I) (M := M) G a) := by
  let mass : ℝ → ℝ := fun t =>
    ∫ x, u t x ∂(volumeMeasureFamily (I := I) (M := M) G t)
  have huRegularityAt : ∀ t : ℝ, FunctionRegularAt u := fun _ =>
    { hasDerivAt_time := hu.hasDerivAt_time
      continuous_joint := hu.continuous_joint
      continuous_deriv_joint := hu.continuous_deriv_joint }
  have hderiv : ∀ t ∈ Icc a b, HasDerivAt mass 0 t := by
    intro t ht
    simpa only [mass] using
      hasDerivAt_integral_eq_zero_of_conjugate_heat (I := I) (M := M) G σ u
        hg (huRegularityAt t) (huSmooth t ht) (htrace t ht) (hconj t ht)
  have hdiff : DifferentiableOn ℝ mass (Icc a b) := by
    intro t ht
    exact (hderiv t ht).differentiableAt.differentiableWithinAt
  have hconst : ∀ t ∈ Icc a b, mass t = mass a :=
    constant_of_has_deriv_right_zero hdiff.continuousOn (fun t ht =>
      (hderiv t ⟨ht.1, le_of_lt ht.2⟩).hasDerivWithinAt)
  simpa only [mass] using hconst b (right_mem_Icc.mpr hab)

end DifferentialGeometry.Analysis.Parabolic
