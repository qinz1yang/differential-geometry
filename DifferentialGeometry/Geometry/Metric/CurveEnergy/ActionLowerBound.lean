module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import DifferentialGeometry.Geometry.Metric.Comparison.ActionCoercivity
public import DifferentialGeometry.Geometry.Metric.CurveEnergy

public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.CurveEnergy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem riemannianEDistOf_sq_div_add_integral_le
    (g : SmoothRiemannianMetric I M) (h : ℝ → SmoothRiemannianMetric I M)
    (V : ℝ → M → ℝ) (alpha : ℝ → M) {a b c C : ℝ}
    (hab : a < b) (hc : 0 ≤ c)
    (halpha : ContMDiffOn 𝓘(ℝ, ℝ) I 1 alpha (Set.Icc a b))
    (hmetric : ∀ s ∈ Set.Ioo a b,
      c * g.inner (alpha s) (mfderiv 𝓘(ℝ, ℝ) I alpha s (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I alpha s (1 : ℝ)) ≤
        (h s).inner (alpha s) (mfderiv 𝓘(ℝ, ℝ) I alpha s (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I alpha s (1 : ℝ)))
    (hpot : ∀ s ∈ Set.Ioo a b, C ≤ 2 * s ^ 2 * V s (alpha s))
    (href : IntervalIntegrable (fun s =>
      g.inner (alpha s) (mfderiv 𝓘(ℝ, ℝ) I alpha s (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I alpha s (1 : ℝ))) volume a b)
    (hint : IntervalIntegrable (fun s =>
      (1 / 2) * (h s).inner (alpha s) (mfderiv 𝓘(ℝ, ℝ) I alpha s (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I alpha s (1 : ℝ)) + 2 * s ^ 2 * V s (alpha s)) volume a b) :
    c * (riemannianEDistOf g (alpha a) (alpha b)).toReal ^ 2 / (2 * (b - a)) +
        C * (b - a) ≤
      ∫ s in a..b,
        (1 / 2) * (h s).inner (alpha s) (mfderiv 𝓘(ℝ, ℝ) I alpha s (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I alpha s (1 : ℝ)) + 2 * s ^ 2 * V s (alpha s) := by
  have hE := Comparison.integrableOn_inner_mfderiv_self_of_contMDiffOn g halpha
  have hcoerc := DifferentialGeometry.Geometry.Metric.action_ge_reference_energy_add_constant
    (g := h) g (V := V) (γ := alpha)
    (v := fun s => mfderiv 𝓘(ℝ, ℝ) I alpha s (1 : ℝ))
    hab.le hmetric hpot href hint
  rw [intervalIntegral.integral_const_mul] at hcoerc
  change c / 2 * Comparison.curveEnergy g alpha a b + C * (b - a) ≤
    ∫ s in a..b,
      (1 / 2) * (h s).inner (alpha s) (mfderiv 𝓘(ℝ, ℝ) I alpha s (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I alpha s (1 : ℝ)) + 2 * s ^ 2 * V s (alpha s) at hcoerc
  have hd := riemannianEDistOf_toReal_sq_le_curveEnergy g hab.le halpha hE
  have hdist : c * (riemannianEDistOf g (alpha a) (alpha b)).toReal ^ 2 / (2 * (b - a)) ≤
      c / 2 * Comparison.curveEnergy g alpha a b := by
    apply (div_le_iff₀ (by linarith : 0 < 2 * (b - a))).mpr
    nlinarith [mul_le_mul_of_nonneg_left hd hc]
  exact (add_le_add hdist le_rfl).trans hcoerc

end DifferentialGeometry.Geometry.Metric.CurveEnergy
