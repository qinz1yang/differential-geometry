module

public import DifferentialGeometry.Geometry.Metric.ChainDistance
public import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
public import DifferentialGeometry.Geometry.Metric.CurveSpeedCalculus
public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import DifferentialGeometry.Geometry.Metric.Scaling
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

open DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem riemannianCurveELength_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : ℝ → M) (a b : ℝ) :
    riemannianCurveELength (scaleMetric c hc g) γ a b =
      ENNReal.ofReal (Real.sqrt c) * riemannianCurveELength g γ a b := by
  unfold riemannianCurveELength
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun t => ?_
  rw [show riemannianCurveSpeed (scaleMetric c hc g) γ t =
      Real.sqrt c * riemannianCurveSpeed g γ t by
    unfold riemannianCurveSpeed
    rw [scaleMetric_inner, Real.sqrt_mul hc.le]]
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

theorem riemannianEDistOf_toReal_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x y : M) :
    (riemannianEDistOf (scaleMetric c hc g) x y).toReal =
      Real.sqrt c * (riemannianEDistOf g x y).toReal := by
  rw [edistOf_scale (I := 𝓘(ℝ, E)) c hc g x y, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg c)]

theorem chainEDist_scale {α : Type*} {S : Set α} (c : ℝ) (hc : 0 < c)
    (L Lc : α → α → ℝ≥0∞)
    (hL : ∀ p q, Lc p q = ENNReal.ofReal c * L p q) (z w : α) :
    chainEDist S Lc z w = ENNReal.ofReal c * chainEDist S L z w := by
  have h0 : ENNReal.ofReal c ≠ 0 := by
    simpa using hc
  unfold chainEDist
  simp_rw [hL, ← Finset.mul_sum, ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]

theorem chainEDist_scaleMetric (c : ℝ) (hc : 0 < c) {α : Type*}
    (S : Set α) (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : α → α → ℝ → M) (a b : ℝ) (z w : α) :
    chainEDist S (fun p q => riemannianCurveELength (scaleMetric c hc g) (γ p q) a b) z w =
      ENNReal.ofReal (Real.sqrt c) *
        chainEDist S (fun p q => riemannianCurveELength g (γ p q) a b) z w := by
  exact chainEDist_scale (S := S) (Real.sqrt c) (Real.sqrt_pos.mpr hc)
    (fun p q => riemannianCurveELength g (γ p q) a b)
    (fun p q => riemannianCurveELength (scaleMetric c hc g) (γ p q) a b)
    (fun p q => riemannianCurveELength_scaleMetric c hc g (γ p q) a b) z w

end DifferentialGeometry.Geometry
