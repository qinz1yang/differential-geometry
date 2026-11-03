module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.MetricSpace.Holder

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace MeasureTheory

variable {V F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem norm_convolution_sub_le_holder_moment
    (eta : V → ℝ) (heta : Integrable eta)
    (heta0 : ∀ y, 0 ≤ eta y) (heta1 : ∫ y, eta y = 1)
    {α K : ℝ≥0} {u : V → F} (hu_cont : Continuous u)
    (hu : HolderWith K α u) (x : V)
    (hmom : Integrable fun y => ‖y‖ ^ (α : ℝ) * eta y) :
    ‖(∫ y, eta y • u (x - y)) - u x‖ ≤
      (K : ℝ) * ∫ y, ‖y‖ ^ (α : ℝ) * eta y := by
  have hshift : Continuous fun y : V => u (x - y) :=
    hu_cont.comp (continuous_const.sub continuous_id)
  have hmeas : AEStronglyMeasurable
      (fun y : V => eta y • (u (x - y) - u x)) :=
    heta.aestronglyMeasurable.smul
      (hshift.aestronglyMeasurable.sub aestronglyMeasurable_const)
  have hbound : ∀ y : V, ‖eta y • (u (x - y) - u x)‖ ≤
      (K : ℝ) * (‖y‖ ^ (α : ℝ) * eta y) := by
    intro y
    have hxy : dist (x - y) x = ‖y‖ := by
      rw [dist_eq_norm]
      have h : (x - y) - x = -y := by abel
      rw [h, norm_neg]
    have hd : dist (u (x - y)) (u x) ≤ (K : ℝ) * dist (x - y) x ^ (α : ℝ) :=
      hu.dist_le (x - y) x
    rw [hxy, dist_eq_norm] at hd
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (heta0 y)]
    calc
      eta y * ‖u (x - y) - u x‖ ≤ eta y * ((K : ℝ) * ‖y‖ ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left hd (heta0 y)
      _ = (K : ℝ) * (‖y‖ ^ (α : ℝ) * eta y) := by ring
  have h_int : Integrable (fun y : V => eta y • (u (x - y) - u x)) :=
    (hmom.const_mul (K : ℝ)).mono' hmeas (Filter.Eventually.of_forall hbound)
  have h_int_u : Integrable (fun y : V => eta y • u (x - y)) := by
    refine (h_int.add (heta.smul_const (u x))).congr ?_
    filter_upwards with y
    rw [Pi.add_apply, smul_sub]
    abel
  have hconst : ∫ y : V, eta y • u x = u x := by
    rw [integral_smul_const, heta1, one_smul]
  have hsub : (∫ y, eta y • u (x - y)) - u x =
      ∫ y, eta y • (u (x - y) - u x) := by
    have h1 : (∫ y, eta y • u (x - y)) - u x =
        (∫ y, eta y • u (x - y)) - ∫ y, eta y • u x := by rw [hconst]
    rw [h1, ← integral_sub h_int_u (heta.smul_const (u x))]
    apply integral_congr_ae
    filter_upwards with y
    rw [smul_sub]
  rw [hsub]
  calc
    ‖∫ y, eta y • (u (x - y) - u x)‖ ≤
        ∫ y, (K : ℝ) * (‖y‖ ^ (α : ℝ) * eta y) :=
      norm_integral_le_of_norm_le (hmom.const_mul (K : ℝ))
        (Filter.Eventually.of_forall hbound)
    _ = (K : ℝ) * ∫ y, ‖y‖ ^ (α : ℝ) * eta y := by
      rw [integral_const_mul]

end MeasureTheory
