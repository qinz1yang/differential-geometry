module

public import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ShrinkerMass

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry

open MeasureTheory
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]

omit [I.Boundaryless] in
theorem normalizedShrinkerMass_pullbackMetricCross
    (hfin : Module.finrank ℝ E = Module.finrank ℝ E')
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (e : N ≃ₘ⟮J, I⟯ M) :
    normalizedShrinkerMass (I := I) (M := M) g f =
      normalizedShrinkerMass (I := J) (M := N) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g e)
        (fun y => f (e y)) := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace N := borel N
  let _ : BorelSpace N := ⟨rfl⟩
  unfold normalizedShrinkerMass
  rw [hfin]
  rw [DifferentialGeometry.Analysis.Integration.Measure.riemannianVolumeMeasure_pullback_cross
    (I := J) (J := I) (M := N) (N := M) g e]
  have hmeas : Measurable (fun y : N => ENNReal.ofReal (Real.exp
      (-(f (e y)) - ((Module.finrank ℝ E' : ℝ) / 2) * Real.log (4 * Real.pi)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (((f.contMDiff.continuous.measurable.comp e.contMDiff.continuous.measurable).neg).sub
        measurable_const))
  rw [MeasureTheory.lintegral_map
    (μ := DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g)
    (g := (e.symm : M → N)) hmeas e.symm.contMDiff.continuous.measurable]
  refine MeasureTheory.lintegral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Diffeomorph.apply_symm_apply]

end DifferentialGeometry.Geometry
