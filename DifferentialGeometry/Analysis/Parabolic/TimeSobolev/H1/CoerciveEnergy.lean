module

public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Regularity.AbsolutelyContinuous

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X]

namespace timeH1

theorem exists_of_absolutelyContinuousOnInterval_of_integrable_coercive_energy
    {T : ℝ} {f : ℝ → X} {A : ℝ → X →L[ℝ] X} {c : ℝ}
    (hc : 0 < c)
    (hf : AbsolutelyContinuousOnInterval f 0 T)
    (hcoer : ∀ᵐ t ∂timeMeasure T, ∀ v : X,
      c * ‖v‖ ^ 2 ≤ inner ℝ (A t v) v)
    (hint : Integrable (fun t => inner ℝ (A t (_root_.deriv f t)) (_root_.deriv f t))
      (timeMeasure T)) :
    ∃ u : timeH1 X T,
      EqOn u.toFun f (Icc 0 T) ∧
        u.deriv =ᵐ[timeMeasure T] _root_.deriv f := by
  have hdmeas : AEStronglyMeasurable (_root_.deriv f) (timeMeasure T) :=
    aestronglyMeasurable_deriv f (timeMeasure T)
  have hsqBound : ∀ᵐ t ∂timeMeasure T,
      ‖_root_.deriv f t‖ ^ 2 ≤
        |inner ℝ (A t (_root_.deriv f t)) (_root_.deriv f t)| / c := by
    filter_upwards [hcoer] with t ht
    have hnonneg : 0 ≤ inner ℝ (A t (_root_.deriv f t)) (_root_.deriv f t) :=
      (mul_nonneg hc.le (sq_nonneg (‖_root_.deriv f t‖))).trans (ht (_root_.deriv f t))
    rw [abs_of_nonneg hnonneg]
    exact (le_div_iff₀ hc).2 (by
      simpa only [mul_comm] using ht (_root_.deriv f t))
  have hsqInt : Integrable (fun t => ‖_root_.deriv f t‖ ^ 2) (timeMeasure T) :=
    (hint.abs.div_const c).mono_nonneg (hdmeas.norm.pow 2)
      (Eventually.of_forall fun t => sq_nonneg (‖_root_.deriv f t‖)) hsqBound
  have hderiv : MemLp (_root_.deriv f) 2 (timeMeasure T) :=
    (memLp_two_iff_integrable_sq_norm hdmeas).2 hsqInt
  exact timeH1.exists_of_absolutelyContinuousOnInterval f hf hderiv

end timeH1

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
