module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.VolumeVariation
public import DifferentialGeometry.Analysis.Integration.Measure.Family.NormalizedVolume

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Evolution
  (compact_ricciFlow_volumeVariation_on_regular)
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {D : Analysis.TimeInterval.RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

namespace SolutionFamily
theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.hasDerivAt_volume (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {t : ℝ} (ht : t ∈ D.regular) :
    HasDerivAt
      (fun s : ℝ => (riemannianVolumeMeasure I M (S.metric s) univ).toReal)
      (-(∫ x, S.scalar t x ∂riemannianVolumeMeasure I M (S.metric t))) t := by
  have h := compact_ricciFlow_volumeVariation_on_regular S hS
    (fun _ _ => (1 : ℝ)) contMDiffOn_const ht
  simpa only [deriv_const, mul_one, zero_sub, integral_neg, integral_const,
    smul_eq_mul, Measure.real_def] using h

theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.hasDerivAt_exp_mul_volume (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) (K : ℝ) {t : ℝ} (ht : t ∈ D.regular) :
    HasDerivAt
      (fun s : ℝ => Real.exp (-K * s) *
        (riemannianVolumeMeasure I M (S.metric s) univ).toReal)
      (∫ x, (Real.exp (-K * t) * (-K) - S.scalar t x * Real.exp (-K * t))
        ∂riemannianVolumeMeasure I M (S.metric t)) t := by
  have hweight : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1
      (fun s : ℝ => Real.exp (-K * s)) := by
    rw [contMDiff_iff_contDiff]
    exact Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hweight' : HasDerivAt (fun s : ℝ => Real.exp (-K * s))
      (Real.exp (-K * t) * (-K)) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (-K)).exp
  have h := compact_ricciFlow_volumeVariation_on_regular S hS
    (fun s _ => Real.exp (-K * s)) (hweight.comp contMDiff_fst).contMDiffOn ht
  simp only [hweight'.deriv, integral_const, smul_eq_mul, Measure.real_def] at h
  convert h using 1
  funext s
  exact mul_comm _ _

theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.antitoneOn_exp_mul_volume (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) (K : ℝ) {J : Set ℝ} (hJ : Convex ℝ J)
    (hregular : J ⊆ D.regular) (hscalar : ∀ t ∈ J, ∀ x : M, -K ≤ S.scalar t x) :
    AntitoneOn
      (fun t : ℝ => Real.exp (-K * t) *
        (riemannianVolumeMeasure I M (S.metric t) univ).toReal) J := by
  apply DifferentialGeometry.Analysis.Integration.Measure.Family.antitoneOn_exp_mul_volume_of_scalar_lower_bound
    (mu := fun t => riemannianVolumeMeasure I M (S.metric t))
    (V := fun t =>
      (riemannianVolumeMeasure I M (S.metric t) univ).toReal)
    (s := fun t x => S.scalar t x) hJ
  · intro t ht
    exact (S.hasDerivAt_volume hS (hregular ht)).continuousAt.continuousWithinAt
  · intro t ht
    exact riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (S.metric t)
  · intro t ht
    simp only [integral_const, smul_eq_mul, mul_one, Measure.real_def]
  · intro t ht
    exact S.hasDerivAt_volume hS (hregular (interior_subset ht))
  · intro t ht
    exact hscalar t (interior_subset ht)
  · intro t ht
    let : IsFiniteMeasure
        (riemannianVolumeMeasure I M (S.metric t)) :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
        (S.metric t)
    exact (metricScalar_smooth (S.metric t)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end SolutionFamily
end DifferentialGeometry.RicciFlow
