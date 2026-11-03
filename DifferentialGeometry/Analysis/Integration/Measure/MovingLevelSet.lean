module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis

theorem measurable_integral_superlevel
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (nu : Measure X) [IsFiniteMeasure nu]
    {rho : ℝ → X → ℝ}
    (hrho : Continuous (fun p : ℝ × X => rho p.1 p.2))
    (hrho0 : ∀ t x, 0 ≤ rho t x)
    {w : X → ℝ} {u : ℝ → X → ℝ} {level : ℝ → ℝ}
    (hw : Continuous w)
    (hu : Continuous (fun p : ℝ × X => u p.1 p.2))
    (hl : Continuous level) :
    Measurable (fun t => ∫ x in {x : X | level t < u t x}, w x
      ∂(nu.withDensity (fun x => ENNReal.ofReal (rho t x)))) := by
  let S : Set (ℝ × X) := {p | level p.1 < u p.1 p.2}
  let F : ℝ × X → ℝ := S.indicator (fun p => w p.2 * rho p.1 p.2)
  have hS : MeasurableSet S :=
    (isOpen_lt (hl.comp continuous_fst) hu).measurableSet
  have hbase : StronglyMeasurable (fun p : ℝ × X => w p.2 * rho p.1 p.2) :=
    ((hw.comp continuous_snd).stronglyMeasurable.mul hrho.stronglyMeasurable)
  have hF : StronglyMeasurable F := hbase.indicator hS
  have hmain : Measurable (fun t => ∫ x, F (t, x) ∂nu) :=
    hF.integral_prod_right'.measurable
  have hpoint (t : ℝ) :
      (∫ x, F (t, x) ∂nu) =
        ∫ x in {x : X | level t < u t x}, w x
          ∂(nu.withDensity (fun x => ENNReal.ofReal (rho t x))) := by
    have hSt : MeasurableSet {x : X | level t < u t x} :=
      (isOpen_lt (hl.comp continuous_const)
        (hu.comp (continuous_const.prodMk continuous_id))).measurableSet
    rw [← integral_indicator hSt]
    rw [integral_withDensity_eq_integral_toReal_smul₀]
    · apply integral_congr_ae
      filter_upwards with x
      by_cases hx : level t < u t x
      · simp [F, S, hx, ENNReal.toReal_ofReal (hrho0 t x), mul_comm]
      · simp [F, S, hx]
    · exact (ENNReal.measurable_ofReal.comp
        (hrho.comp (continuous_const.prodMk continuous_id)).measurable).aemeasurable
    · exact Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  rwa [show (fun t => ∫ x, F (t, x) ∂nu) =
      (fun t => ∫ x in {x : X | level t < u t x}, w x
        ∂(nu.withDensity (fun x => ENNReal.ofReal (rho t x)))) by
    funext t
    exact hpoint t] at hmain

end DifferentialGeometry.Analysis
