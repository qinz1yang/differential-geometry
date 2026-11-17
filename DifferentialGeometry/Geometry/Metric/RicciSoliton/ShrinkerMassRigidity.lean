module

public import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.GaussianMass
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.GaussianHamiltonNormalization
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ShrinkerMass

@[expose] public section

set_option autoImplicit false
noncomputable section

open MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Metric.RicciSoliton

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem normalizedShrinkerMass_eq_one_of_isGaussian_of_hamiltonNormalized
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hgaussian : isGaussianGradientRicciSoliton (E := E) g f 1)
    (hnormal : hamiltonNormalized (I := I) g f 1) :
    normalizedShrinkerMass (I := I) g f = 1 := by
  obtain ⟨hone, Psi, hmetric, hpotential⟩ :=
    isGaussianGradientRicciSoliton_exists_diffeomorph_of_hamiltonNormalized
      hgaussian hnormal
  have hmetric' : Diffeomorph.pullbackMetricCross euclideanMetric Psi = g := by
    rw [hmetric]
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    simp only [scaleMetric_inner, one_mul]
  have hpotential' (x : M) : f x = gaussianPotential (Psi x) :=
    congrArg (fun q : C^∞⟮I, M; ℝ⟯ => q x) hpotential
  have hmass : normalizedShrinkerMass (I := I) g f =
      normalizedShrinkerMass (I := 𝓘(ℝ, E)) (euclideanMetric (E := E))
        (gaussianPotential (E := E)) := by
    unfold normalizedShrinkerMass
    rw [← hmetric', riemannianVolumeMeasure_pullback_cross]
    have hmeas : Measurable (fun y : M => ENNReal.ofReal (Real.exp
        (-f y - ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)))) :=
      ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (f.contMDiff.continuous.measurable.neg.sub measurable_const))
    rw [lintegral_map hmeas Psi.symm.contMDiff.continuous.measurable]
    apply lintegral_congr
    intro x
    rw [hpotential', Psi.apply_symm_apply]
  rw [hmass, normalizedShrinkerMass_gaussian]

theorem normalizedShrinkerMass_eq_one_of_isGaussian
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hGaussian : isGaussianGradientRicciSoliton (E := E) g f 1)
    (hnormal : hamiltonNormalized g f 1) :
    normalizedShrinkerMass g f = 1 := by
  rw [normalizedShrinkerMass_eq_const_mul_lintegral,
    isGaussianGradientRicciSoliton_lintegral_exp_neg_of_hamiltonNormalized hGaussian hnormal,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi) _),
    ← Real.rpow_add (by positivity : (0 : ℝ) < 4 * Real.pi)]
  simp only [neg_div, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]

variable [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]

theorem normalizedShrinkerMass_eq_one_of_scalar_eq_zero
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f)
    {x : M} (hx : metricScalarAt g x = 0) :
    normalizedShrinkerMass g f = 1 :=
  normalizedShrinkerMass_eq_one_of_isGaussian
    (normalizedGradientRicciSoliton_isGaussian_of_scalar_eq_zero h hx)
    (normalizedGradientRicciSoliton_hamilton_normalized h)

theorem scalar_pos_of_normalizedShrinkerMass_ne_one
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f)
    (hmass : normalizedShrinkerMass g f ≠ 1) (x : M) :
    0 < metricScalarAt g x :=
  lt_of_le_of_ne (normalizedGradientRicciSoliton_scalar_nonneg h x)
    (fun hx => hmass (normalizedShrinkerMass_eq_one_of_scalar_eq_zero h hx.symm))

theorem normalizedGradientRicciSoliton_scalar_pos_of_mass_lt_one
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hsol : normalizedGradientRicciSoliton (I := I) g f)
    (hmass : normalizedShrinkerMass (I := I) g f < 1) (x : M) :
    0 < metricScalarAt (I := I) g x := by
  apply normalizedGradientRicciSoliton_scalar_pos_of_not_isGaussian hsol
  intro hgaussian
  have heq := normalizedShrinkerMass_eq_one_of_isGaussian_of_hamiltonNormalized
    hgaussian (normalizedGradientRicciSoliton_hamilton_normalized hsol)
  rw [heq] at hmass
  exact (lt_irrefl (1 : ℝ≥0∞)) hmass

end DifferentialGeometry.Geometry.Metric.RicciSoliton
