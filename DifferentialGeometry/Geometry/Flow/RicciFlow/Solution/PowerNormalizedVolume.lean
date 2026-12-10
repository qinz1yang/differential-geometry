module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.VolumeContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.VolumeGrowth

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Integration.Measure.Riemannian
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
theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.hasDerivAt_rpow_mul_volume (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) (α c : ℝ) {t : ℝ} (ht : t ∈ D.regular)
    (hpos : 0 < t + c) :
    HasDerivAt
      (fun s : ℝ => (s + c) ^ (-α) *
        (riemannianVolumeMeasure I M (S.metric s) univ).toReal)
      (-(t + c) ^ (-α) *
        ∫ x, (S.scalar t x + α / (t + c))
          ∂riemannianVolumeMeasure I M (S.metric t)) t := by
  let μ := riemannianVolumeMeasure I M (S.metric t)
  let : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (S.metric t)
  have hscalar : Integrable (S.scalar t) μ :=
    (metricScalar_smooth (S.metric t)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpower : HasDerivAt (fun s : ℝ => (s + c) ^ (-α))
      ((-α) * (t + c) ^ (-α - 1)) t := by
    simpa only [one_mul] using
      ((hasDerivAt_id' t).add_const c).rpow_const (p := -α) (Or.inl hpos.ne')
  have hproduct := hpower.mul (S.hasDerivAt_volume hS ht)
  refine hproduct.congr_deriv ?_
  change (-α) * (t + c) ^ (-α - 1) * (μ univ).toReal +
      (t + c) ^ (-α) * (-(∫ x, S.scalar t x ∂μ)) =
    -(t + c) ^ (-α) * ∫ x, (S.scalar t x + α / (t + c)) ∂μ
  rw [integral_add hscalar (integrable_const _), integral_const]
  simp only [smul_eq_mul, Measure.real_def, Real.rpow_sub_one hpos.ne']
  ring

theorem _root_.DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.antitoneOn_rpow_mul_volume (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) (α c : ℝ) {J : Set ℝ} (hJ : Convex ℝ J)
    (hcarrier : J ⊆ D.carrier) (hregular : interior J ⊆ D.regular)
    (hpos : ∀ t ∈ J, 0 < t + c)
    (hscalar : ∀ t ∈ interior J, ∀ x : M, -α / (t + c) ≤ S.scalar t x) :
    AntitoneOn
      (fun t : ℝ => (t + c) ^ (-α) *
        (riemannianVolumeMeasure I M (S.metric t) univ).toReal) J := by
  apply DifferentialGeometry.Analysis.Integration.Measure.Family.antitoneOn_rpow_mul_volume_of_scalar_lower_bound
    (mu := fun t => riemannianVolumeMeasure I M (S.metric t))
    (V := fun t =>
      (riemannianVolumeMeasure I M (S.metric t) univ).toReal)
    (s := fun t x => S.scalar t x) hJ
  · exact (S.continuousOn_volume hS).mono hcarrier
  · exact hpos
  · intro t ht
    exact riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (S.metric t)
  · intro t ht
    simp only [integral_const, smul_eq_mul, mul_one, Measure.real_def]
  · intro t ht
    exact S.hasDerivAt_volume hS (hregular ht)
  · exact hscalar
  · intro t ht
    let : IsFiniteMeasure
        (riemannianVolumeMeasure I M (S.metric t)) :=
      riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
        (S.metric t)
    exact (metricScalar_smooth (S.metric t)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end SolutionFamily
end DifferentialGeometry.RicciFlow
