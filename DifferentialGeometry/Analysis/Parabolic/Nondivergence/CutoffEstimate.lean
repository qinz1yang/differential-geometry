import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import DifferentialGeometry.Analysis.Integration.Lp.CutoffResidualEstimate

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Parabolic

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem eLpNorm_cutoff_residual_le
    {μ : Measure E} {Ω : Set E} (hΩ : MeasurableSet Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u du f : E → V} {a η : E → ℝ}
    (hu : AEStronglyMeasurable u (μ.restrict Ω))
    (hdu : AEStronglyMeasurable du (μ.restrict Ω))
    (hf : AEStronglyMeasurable f (μ.restrict Ω))
    (et ex : E) (hηs : tsupport η ⊆ Ω)
    (hrmeas : AEStronglyMeasurable (fun x => η x • f x + fderiv ℝ η x et • u x -
      a x • ((2 * fderiv ℝ η x ex) • du x +
        fderiv ℝ (fun y => fderiv ℝ η y ex) x ex • u x)) (μ.restrict Ω))
    {A K0 Kt Kx Kxx : ℝ≥0}
    (ha : ∀ᵐ x ∂μ.restrict Ω, ‖a x‖ ≤ A)
    (hη : ∀ᵐ x ∂μ.restrict Ω, ‖η x‖ ≤ K0)
    (hηt : ∀ᵐ x ∂μ.restrict Ω, ‖fderiv ℝ η x et‖ ≤ Kt)
    (hηx : ∀ᵐ x ∂μ.restrict Ω, ‖fderiv ℝ η x ex‖ ≤ Kx)
    (hηxx : ∀ᵐ x ∂μ.restrict Ω,
      ‖fderiv ℝ (fun y => fderiv ℝ η y ex) x ex‖ ≤ Kxx) :
    eLpNorm (fun x => η x • f x + fderiv ℝ η x et • u x -
      a x • ((2 * fderiv ℝ η x ex) • du x +
        fderiv ℝ (fun y => fderiv ℝ η y ex) x ex • u x)) p μ ≤
      (K0 : ℝ≥0∞) * eLpNorm f p (μ.restrict Ω) +
      ((Kt + A * Kxx : ℝ≥0) : ℝ≥0∞) * eLpNorm u p (μ.restrict Ω) +
      ((2 * A * Kx : ℝ≥0) : ℝ≥0∞) * eLpNorm du p (μ.restrict Ω) := by
  exact DifferentialGeometry.Analysis.eLpNorm_cutoff_residual_le
    hΩ hp hu hdu hf et ex hηs hrmeas ha hη hηt hηx hηxx

end DifferentialGeometry.Analysis.Parabolic
