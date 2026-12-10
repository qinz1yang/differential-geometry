module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Analysis.Integration.Measure.ModelChange

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.RicciSoliton

open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def normalizedShrinkerMass (g : SmoothRiemannianMetric I M) (f : M → ℝ) : ENNReal :=
  ∫⁻ x, ENNReal.ofReal (Real.exp
    (-f x - ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)))
    ∂riemannianVolumeMeasure (I := I) (M := M) g

theorem normalizedShrinkerMass_scaleMetric (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) {c : ℝ} (hc : 0 < c) :
    normalizedShrinkerMass (scaleMetric c hc g) f =
      ENNReal.ofReal (Real.sqrt c) ^ Module.finrank ℝ E * normalizedShrinkerMass g f := by
  unfold normalizedShrinkerMass
  rw [volume_scaleMetric, lintegral_smul_measure, smul_eq_mul]


theorem normalizedShrinkerMass_add_const
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (c : ℝ) :
    normalizedShrinkerMass g (fun x => f x + c) =
      ENNReal.ofReal (Real.exp (-c)) * normalizedShrinkerMass g f := by
  unfold normalizedShrinkerMass
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

theorem normalizedShrinkerMass_eq_const_mul_lintegral
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) :
    normalizedShrinkerMass (I := I) (M := M) g f =
      ENNReal.ofReal ((4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (-f x)) ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  unfold normalizedShrinkerMass
  have hrpow : (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2) =
      Real.exp (-((Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi))) := by
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)]
    congr 1
    ring_nf
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity : (0:ℝ) ≤ 4 * Real.pi) _)]
  congr 1
  rw [hrpow, ← Real.exp_add]
  congr 1
  ring_nf

theorem normalizedShrinkerMass_transContinuousLinearEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F) (f : M → ℝ) :
    normalizedShrinkerMass (g.transContinuousLinearEquiv e) f = normalizedShrinkerMass g f := by
  unfold normalizedShrinkerMass
  rw [← e.toLinearEquiv.finrank_eq,
    DifferentialGeometry.Analysis.Integration.Measure.riemannianVolumeMeasure_transContinuousLinearEquiv]

end DifferentialGeometry.Geometry.Metric.RicciSoliton
