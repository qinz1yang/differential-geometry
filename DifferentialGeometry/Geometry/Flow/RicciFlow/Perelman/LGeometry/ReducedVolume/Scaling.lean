module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedVolumeNormalization

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.RicciFlow.Perelman.LGeometry.ReducedVolume
open MeasureTheory
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ContDiff
open DifferentialGeometry.Geometry.Metric.RicciSoliton
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {D : Analysis.TimeInterval.RealTimeInterval}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem intrinsicReducedVolume_eq_normalizedShrinkerMass
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : ℝ) (p : M) {tau : ℝ} (htau : 0 < tau) :
    KappaSolutions.intrinsicReducedVolume S T p tau =
      normalizedShrinkerMass (scaleMetric tau⁻¹ (inv_pos.mpr htau) (S.metric (T - tau)))
        (fun q => redLength S T p q tau) := by
  rw [KappaSolutions.normalizedShrinkerMass_scaleMetric_inv_eq_lintegral_perelmanDensity _ htau]
  apply lintegral_congr
  intro q
  apply congrArg ENNReal.ofReal
  rw [perelmanDensity, ← Real.exp_log (prefactor_pos (Module.finrank ℝ E) htau),
    log_prefactor (Module.finrank ℝ E) htau, ← Real.exp_add,
    Real.log_mul (show 4 * Real.pi ≠ 0 by positivity) htau.ne']
  congr 1
  dsimp only [redLength]
  ring

theorem intrinsicReducedVolume_eq_lintegral_perelmanDensity_scaled
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : ℝ) (p : M)
    {c tau : ℝ} (hc : 0 < c) (htau : 0 < tau) :
    KappaSolutions.intrinsicReducedVolume S T p (c * tau) =
      ∫⁻ x, ENNReal.ofReal (perelmanDensity (Module.finrank ℝ E) tau
        (fun y => redLength S T p y (c * tau)) x)
        ∂riemannianVolumeMeasure (I := I) (M := M)
          (scaleMetric c⁻¹ (inv_pos.mpr hc) (S.metric (T - c * tau))) := by
  let g := scaleMetric (c * tau)⁻¹ (inv_pos.mpr (mul_pos hc htau))
    (S.metric (T - c * tau))
  have hg : scaleMetric c⁻¹ (inv_pos.mpr hc) (S.metric (T - c * tau)) =
      scaleMetric tau htau g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [g, scaleMetric_inner]
    field_simp
  rw [intrinsicReducedVolume_eq_normalizedShrinkerMass S T p (mul_pos hc htau),
    KappaSolutions.normalizedShrinkerMass_eq_lintegral_perelmanDensity_one, hg]
  have h := setLIntegral_perelmanDensity_scaleMetric g htau zero_lt_one
    (fun y => redLength S T p y (c * tau)) Set.univ
  simpa only [mul_one, setLIntegral_univ] using h.symm

end DifferentialGeometry.RicciFlow.Perelman.LGeometry.ReducedVolume
