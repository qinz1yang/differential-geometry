module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import DifferentialGeometry.Analysis.Integration.RadialIntegral

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace DifferentialGeometry.Analysis.Sobolev

private lemma aestronglyMeasurable_norm_sub_rpow
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [instNontrivial : Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    (α : ℝ) (x : E) :
    AEStronglyMeasurable (fun y : E => ‖x - y‖ ^ α) μ := by
  have hcont : ContinuousOn (fun y : E => ‖x - y‖ ^ α) ({x} : Set E)ᶜ := by
    refine ContinuousOn.rpow_const ?_ ?_
    · exact (continuous_const.sub continuous_id').norm.continuousOn
    · intro y hy
      left
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hy (h ▸ rfl))
  have hcompl : MeasurableSet ({x} : Set E)ᶜ := (measurableSet_singleton x).compl
  have hnull : μ ({x} : Set E) = 0 := measure_singleton x
  have hae : AEStronglyMeasurable (fun y : E => ‖x - y‖ ^ α) (μ.restrict ({x} : Set E)ᶜ) :=
    hcont.aestronglyMeasurable hcompl
  rw [show μ = μ.restrict ({x} : Set E)ᶜ from by
    rw [Measure.restrict_eq_self_of_ae_mem]
    exact compl_mem_ae_iff.mpr hnull]
  exact hae

theorem memLp_norm_sub_rpow_ball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {α q : ℝ} (hd : 0 < Module.finrank ℝ E) (hq : 0 < q)
    (hα : -(Module.finrank ℝ E : ℝ) < α * q) {z x : E} {R : ℝ} (hR : 0 < R) :
    MemLp (fun y : E => ‖x - y‖ ^ α) (ENNReal.ofReal q)
      (μ.restrict (Metric.ball z R)) := by
  let S : ℝ := R + dist x z
  have hS : 0 < S := by
    have := dist_nonneg (x := x) (y := z)
    linarith
  have hsub : Metric.ball z R ⊆ Metric.ball x S := by
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    calc
      dist y x ≤ dist y z + dist z x := dist_triangle y z x
      _ < R + dist z x := by linarith
      _ = R + dist x z := by rw [dist_comm]
      _ = S := rfl
  have h_origin : IntegrableOn (fun w : E => ‖w‖ ^ (α * q)) (Metric.ball (0 : E) S) μ :=
    (MeasureTheory.integral_norm_rpow_ball (E := E) (μ := μ) hd hα hS).1
  have h_at_x : IntegrableOn (fun y : E => ‖x - y‖ ^ (α * q)) (Metric.ball x S) μ := by
    have hmp := measurePreserving_add_right μ x
    have hemb := (MeasurableEquiv.addRight x : E ≃ᵐ E).measurableEmbedding
    have hpre : ((· + x) ⁻¹' Metric.ball x S) = Metric.ball (0 : E) S := by
      ext w
      simp [Metric.mem_ball]
    have h_eq : ∀ w : E, ‖x - (w + x)‖ ^ (α * q) = ‖w‖ ^ (α * q) := by
      intro w
      congr 1
      rw [show x - (w + x) = -w from by abel, norm_neg]
    have htrans : IntegrableOn (fun w : E => ‖x - (w + x)‖ ^ (α * q))
        (Metric.ball (0 : E) S) μ :=
      h_origin.congr (ae_of_all _ fun w => (h_eq w).symm)
    have hcomp : (fun y : E => ‖x - y‖ ^ (α * q)) ∘ (· + x) =
        fun w : E => ‖x - (w + x)‖ ^ (α * q) := rfl
    have h := (hmp.integrableOn_comp_preimage (β := E) (e := (· + x))
      (f := fun y : E => ‖x - y‖ ^ (α * q)) (s := Metric.ball x S) hemb).mp
    apply h
    rw [hcomp, hpre]
    exact htrans
  have hint : IntegrableOn (fun y : E => ‖x - y‖ ^ (α * q)) (Metric.ball z R) μ :=
    h_at_x.mono_set hsub
  have haesm : AEStronglyMeasurable (fun y : E => ‖x - y‖ ^ α)
      (μ.restrict (Metric.ball z R)) :=
    (aestronglyMeasurable_norm_sub_rpow (μ := μ)
      (instNontrivial := Module.nontrivial_of_finrank_pos hd) α x).restrict
  have hq_ne_zero : ENNReal.ofReal q ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero]
    exact not_le.mpr hq
  have hlin : ∫⁻ y in Metric.ball z R, ‖‖x - y‖ ^ α‖ₑ ^ q ∂μ ≠ ⊤ := by
    have heq : ∫⁻ y in Metric.ball z R, ‖‖x - y‖ ^ α‖ₑ ^ q ∂μ =
        ∫⁻ y in Metric.ball z R, ENNReal.ofReal (‖x - y‖ ^ (α * q)) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards with y
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq.le]
      congr 1
      rw [← Real.rpow_mul (norm_nonneg _)]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y =>
      Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_ne_top
  change eLpNorm (fun y : E => ‖x - y‖ ^ α) (ENNReal.ofReal q)
      (μ.restrict (Metric.ball z R)) < ⊤
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne_zero ENNReal.ofReal_ne_top haesm,
    ENNReal.toReal_ofReal hq.le]
  refine ENNReal.rpow_lt_top_of_nonneg ?_ ?_
  · positivity
  exact hlin

end DifferentialGeometry.Analysis.Sobolev
