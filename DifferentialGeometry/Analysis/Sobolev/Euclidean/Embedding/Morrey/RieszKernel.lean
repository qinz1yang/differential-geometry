module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Integral.Average
public import DifferentialGeometry.External.DeGiorgi.Poincare
public import DifferentialGeometry.Analysis.Integration.RadialIntegral
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible

@[expose] public section

section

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
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hq.le]
      congr 1
      rw [← Real.rpow_mul (norm_nonneg _)]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun y =>
      Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_ne_top
  change eLpNorm (fun y : E => ‖x - y‖ ^ α) (ENNReal.ofReal q)
      (μ.restrict (Metric.ball z R)) < ⊤
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne_zero ENNReal.ofReal_ne_top haesm,
    ENNReal.toReal_ofReal hq.le]
  refine ENNReal.rpow_lt_top_of_nonneg ?_ ?_
  · positivity
  exact hlin

end DifferentialGeometry.Analysis.Sobolev

end

end

noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean.Embedding.Morrey
variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

def meanLebesgueOnBall (B : Set E) (u : E → ℝ) : ℝ :=
  ⨍ z in B, u z ∂(volume : Measure E)

theorem riesz_kernel_integrable_of_gt_neg_dim
    {α : ℝ} (hα : -(d : ℝ) < α) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x : E => ‖x‖ ^ α) (Metric.ball (0 : E) R) volume := by
  have hd : 0 < Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]
    exact Nat.pos_of_ne_zero (NeZero.ne d)
  exact (MeasureTheory.integral_norm_rpow_ball (μ := volume) (α := α) (R := R) hd
    (by simpa [finrank_euclideanSpace_fin] using hα) hR).1

private theorem integral_norm_rpow_ball_of_gt_neg_dim
    {α : ℝ} (hα : -(d : ℝ) < α) {R : ℝ} (hR : 0 < R) :
    ∫ x in Metric.ball (0 : E) R, ‖x‖ ^ α ∂volume =
      (d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal *
        R ^ ((d : ℝ) + α) / ((d : ℝ) + α) := by
  have hd : 0 < Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]
    exact Nat.pos_of_ne_zero (NeZero.ne d)
  have h := MeasureTheory.integral_norm_rpow_ball (μ := volume)
    (α := α) (R := R) hd (by simpa [finrank_euclideanSpace_fin] using hα) hR
  simpa [finrank_euclideanSpace_fin] using h.2

private theorem integral_norm_sub_rpow_ball_of_gt_neg_dim
    {α : ℝ} (hα : -(d : ℝ) < α) {R : ℝ} (hR : 0 < R) (x : E) :
    ∫ y in Metric.ball x R, ‖x - y‖ ^ α ∂volume =
      (d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal *
        R ^ ((d : ℝ) + α) / ((d : ℝ) + α) := by
  have hmp := measurePreserving_add_right (volume : Measure E) x
  have hemb := (MeasurableEquiv.addRight x : E ≃ᵐ E).measurableEmbedding
  have hpre : ((· + x) ⁻¹' Metric.ball x R) = Metric.ball (0 : E) R := by
    ext z; simp [Metric.mem_ball]
  rw [← hmp.setIntegral_preimage_emb hemb, hpre]
  rw [show (fun z => ‖x - (z + x)‖ ^ α) = (fun z => ‖z‖ ^ α) from by
    funext z; congr 1
    rw [show x - (z + x) = -z from by abel]
    simp]
  exact integral_norm_rpow_ball_of_gt_neg_dim hα hR

omit [NeZero d] in
private lemma setIntegral_ball_translate {f : E → ℝ} {x₀ : E} {R : ℝ} :
    ∫ y in Metric.ball x₀ R, f y ∂volume =
      ∫ z in Metric.ball (0 : E) R, f (x₀ + z) ∂volume := by
  have hmp := measurePreserving_add_left (volume : Measure E) x₀
  have hemb := (MeasurableEquiv.addLeft x₀).measurableEmbedding
  have h_image : (x₀ + ·) '' Metric.ball (0 : E) R = Metric.ball x₀ R := by
    simp
  have key := hmp.setIntegral_image_emb hemb f (Metric.ball (0 : E) R)
  rw [h_image] at key
  rw [← key]

private lemma average_ball_translate {f : E → ℝ} {x₀ : E} {R : ℝ} :
    ⨍ y in Metric.ball x₀ R, f y ∂volume =
      ⨍ z in Metric.ball (0 : E) R, f (x₀ + z) ∂volume := by
  by_cases hR : 0 ≤ R
  · have hvol_eq : (volume : Measure E) (Metric.ball x₀ R) =
        (volume : Measure E) (Metric.ball (0 : E) R) := by
      rw [Measure.addHaar_ball (volume : Measure E) x₀ hR,
        Measure.addHaar_ball (volume : Measure E) (0 : E) hR]
    simp only [average_eq, measureReal_def]
    rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    rw [hvol_eq]
    congr 1
    exact setIntegral_ball_translate
  · have hR_lt : R < 0 := lt_of_not_ge hR
    have h_empty1 : Metric.ball x₀ R = ∅ :=
      Metric.ball_eq_empty.mpr hR_lt.le
    have h_empty2 : Metric.ball (0 : E) R = ∅ :=
      Metric.ball_eq_empty.mpr hR_lt.le
    rw [h_empty1, h_empty2]
    simp [average]

theorem representation_formula_smooth_translated
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    {x : E} (hx : x ∈ Metric.ball x₀ R) :
    ‖u x - ⨍ y in Metric.ball x₀ R, u y ∂volume‖ ≤
      (2 : ℝ) ^ d / ((d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal) *
        ∫ y in Metric.ball x₀ R, ‖fderiv ℝ u y‖ * ‖x - y‖ ^ (1 - (d : ℝ)) ∂volume := by
  set v : E → ℝ := fun z => u (x₀ + z) with hv_def
  have hv : ContDiff ℝ (⊤ : ℕ∞) v := hu.comp (contDiff_const.add contDiff_id)
  have hx_t : x - x₀ ∈ Metric.ball (0 : E) R := by
    rw [Metric.mem_ball, dist_zero_right]
    have := hx
    rw [Metric.mem_ball, dist_eq_norm] at this
    exact this
  have hkey :=
    DeGiorgi.representation_formula_smooth (d := d) hR (u := v) hv (x - x₀) hx_t
  have hv_x_t : v (x - x₀) = u x := by simp [v]
  rw [hv_x_t] at hkey
  have havg_eq : ⨍ z in Metric.ball (0 : E) R, v z ∂volume =
      ⨍ y in Metric.ball x₀ R, u y ∂volume := by
    rw [show (fun z => v z) = (fun z => u (x₀ + z)) from rfl]
    exact (average_ball_translate (f := u) (x₀ := x₀) (R := R)).symm
  rw [havg_eq] at hkey
  have hfderiv_v : ∀ z : E, fderiv ℝ v z = fderiv ℝ u (x₀ + z) := by
    intro z
    have hadd_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun w : E => x₀ + w) :=
      contDiff_const.add contDiff_id
    have hadd_diff : DifferentiableAt ℝ (fun w : E => x₀ + w) z :=
      (hadd_smooth.contDiffAt).differentiableAt (by simp)
    have hu_diff : DifferentiableAt ℝ u (x₀ + z) :=
      (hu.contDiffAt).differentiableAt (by simp)
    have hfd_add : fderiv ℝ (fun w : E => x₀ + w) z = ContinuousLinearMap.id ℝ E := by
      have h1 : fderiv ℝ (fun w : E => x₀ + w) z =
          fderiv ℝ (fun w : E => x₀) z + fderiv ℝ (fun w : E => w) z := by
        exact fderiv_add (differentiable_const _).differentiableAt
          differentiable_id.differentiableAt
      rw [h1]
      simp
    rw [hv_def]
    rw [show (fun z => u (x₀ + z)) = u ∘ (fun z => x₀ + z) from rfl]
    rw [fderiv_comp z hu_diff hadd_diff]
    rw [hfd_add]
    rfl
  have hgrad_eq :
      ∫ y in Metric.ball (0 : E) R,
        ‖fderiv ℝ v y‖ * ‖(x - x₀) - y‖ ^ (1 - (d : ℝ)) ∂volume =
      ∫ y' in Metric.ball x₀ R,
        ‖fderiv ℝ u y'‖ * ‖x - y'‖ ^ (1 - (d : ℝ)) ∂volume := by
    rw [setIntegral_ball_translate (f := fun y' => ‖fderiv ℝ u y'‖ * ‖x - y'‖ ^ (1 - (d : ℝ)))
      (x₀ := x₀) (R := R)]
    refine setIntegral_congr_fun (μ := (volume : Measure E)) measurableSet_ball ?_
    intro y _
    change ‖fderiv ℝ v y‖ * ‖x - x₀ - y‖ ^ (1 - (d : ℝ)) =
      ‖fderiv ℝ u (x₀ + y)‖ * ‖x - (x₀ + y)‖ ^ (1 - (d : ℝ))
    rw [hfderiv_v y]
    congr 2
    rw [show x - x₀ - y = x - (x₀ + y) from by abel]
  rw [hgrad_eq] at hkey
  exact hkey

theorem integral_norm_sub_rpow_ball_at_other_center
    {α : ℝ} (hα : -(d : ℝ) < α) {z x : E} {R : ℝ} (hR : 0 < R) :
    ∫ y in Metric.ball z R, ‖x - y‖ ^ α ∂volume ≤
      (d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal *
        (R + dist x z) ^ ((d : ℝ) + α) / ((d : ℝ) + α) := by
  set R' : ℝ := R + dist x z with hR'_def
  have hR'_pos : 0 < R' := by
    have := dist_nonneg (x := x) (y := z)
    linarith
  have hsub : Metric.ball z R ⊆ Metric.ball x R' := by
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    calc dist y x ≤ dist y z + dist z x := dist_triangle y z x
      _ < R + dist z x := by linarith
      _ = R + dist x z := by rw [dist_comm]
  have hd_α_pos : (0 : ℝ) < (d : ℝ) + α := by linarith
  have hint_origin :
      IntegrableOn (fun y : E => ‖x - y‖ ^ α) (Metric.ball x R') volume := by
    have hmp := measurePreserving_add_right (volume : Measure E) x
    have hemb := (MeasurableEquiv.addRight x : E ≃ᵐ E).measurableEmbedding
    have hpre : ((· + x) ⁻¹' Metric.ball x R') = Metric.ball (0 : E) R' := by
      ext z; simp [Metric.mem_ball]
    have h_eq : ∀ w : E, ‖x - (w + x)‖ ^ α = ‖w‖ ^ α := by
      intro w
      congr 1
      rw [show x - (w + x) = -w from by abel]
      rw [norm_neg]
    have hint_translated :
        IntegrableOn (fun w : E => ‖x - (w + x)‖ ^ α) (Metric.ball (0 : E) R') volume := by
      refine (riesz_kernel_integrable_of_gt_neg_dim (d := d) hα hR'_pos).congr (ae_of_all _ ?_)
      intro w
      exact (h_eq w).symm
    have hcomp_eq : (fun y => ‖x - y‖ ^ α) ∘ (· + x) =
        fun w : E => ‖x - (w + x)‖ ^ α := by funext; rfl
    have := (hmp.integrableOn_comp_preimage (β := E) (e := (· + x))
      (f := fun y : E => ‖x - y‖ ^ α) (s := Metric.ball x R') hemb).mp
    apply this
    rw [hcomp_eq, hpre]
    exact hint_translated
  have hnonneg : ∀ y : E, 0 ≤ ‖x - y‖ ^ α := fun y => Real.rpow_nonneg (norm_nonneg _) _
  calc ∫ y in Metric.ball z R, ‖x - y‖ ^ α ∂volume
      ≤ ∫ y in Metric.ball x R', ‖x - y‖ ^ α ∂volume := by
        apply setIntegral_mono_set hint_origin
        · exact ae_of_all _ hnonneg
        · exact hsub.eventuallySubset
    _ = (d : ℝ) * (volume (Metric.ball (0 : E) 1)).toReal *
          R' ^ ((d : ℝ) + α) / ((d : ℝ) + α) :=
        integral_norm_sub_rpow_ball_of_gt_neg_dim (d := d) hα hR'_pos x

lemma measurable_norm_sub_rpow (α : ℝ) (x : E) :
    AEStronglyMeasurable (fun y : E => ‖x - y‖ ^ α) (volume : Measure E) := by
  have hcont_complement : ContinuousOn (fun y : E => ‖x - y‖ ^ α) ({x} : Set E)ᶜ := by
    refine ContinuousOn.rpow_const ?_ ?_
    · exact (continuous_const.sub continuous_id').norm.continuousOn
    · intro y hy
      left
      apply norm_ne_zero_iff.mpr
      apply sub_ne_zero.mpr
      intro h
      exact hy (h ▸ rfl)
  have h_open : IsOpen (({x} : Set E)ᶜ) := isClosed_singleton.isOpen_compl
  have h_compl_meas : MeasurableSet (({x} : Set E)ᶜ) := (measurableSet_singleton x).compl
  have h_x_null : (volume : Measure E) {x} = 0 := measure_singleton _
  have h_aesm_compl : AEStronglyMeasurable (fun y : E => ‖x - y‖ ^ α)
      (volume.restrict (({x} : Set E)ᶜ)) :=
    hcont_complement.aestronglyMeasurable h_compl_meas
  rw [show (volume : Measure E) = volume.restrict (({x} : Set E)ᶜ) from by
    rw [Measure.restrict_eq_self_of_ae_mem]
    filter_upwards [(compl_mem_ae_iff.mpr h_x_null : ({x} : Set E)ᶜ ∈ ae (volume : Measure E))]
      with y hy
    exact hy]
  exact h_aesm_compl

private lemma measurable_norm_sub_rpow_restrict (α : ℝ) (x : E) (s : Set E) :
    AEStronglyMeasurable (fun y : E => ‖x - y‖ ^ α) (volume.restrict s) :=
  (measurable_norm_sub_rpow α x).restrict

theorem riesz_kernel_memLp
    {p : ℝ} (hp : (d : ℝ) < p) {z : E} {R : ℝ} (hR : 0 < R) (x : E) :
    MemLp (fun y : E => ‖x - y‖ ^ (1 - (d : ℝ)))
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict (Metric.ball z R)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hd : 0 < Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]
    exact NeZero.pos d
  have hp_pos : 0 < p := lt_trans hd_pos hp
  have hd_one : (1 : ℝ) ≤ d := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hp_one : 1 < p := lt_of_le_of_lt hd_one hp
  have hpm1_pos : 0 < p - 1 := by linarith
  set q : ℝ := p / (p - 1) with hq_def
  have hq_pos : 0 < q := div_pos hp_pos hpm1_pos
  have hα_gt : -(Module.finrank ℝ E : ℝ) < (1 - (d : ℝ)) * q := by
    have hdim : (Module.finrank ℝ E : ℝ) = d := by rw [finrank_euclideanSpace_fin]
    rw [hdim]
    have h_lhs : -(d : ℝ) * (p - 1) < (1 - (d : ℝ)) * p := by nlinarith [hp]
    have h_rhs_eq : -(d : ℝ) = -(d : ℝ) * (p - 1) / (p - 1) :=
      (mul_div_cancel_right₀ _ hpm1_pos.ne').symm
    rw [h_rhs_eq]
    rw [show (1 - (d : ℝ)) * q = (1 - (d : ℝ)) * p / (p - 1) from by
      simp [hq_def]
      ring]
    exact (div_lt_div_iff_of_pos_right hpm1_pos).mpr h_lhs
  have h : MemLp (fun y : E => ‖x - y‖ ^ (1 - (d : ℝ)))
      (ENNReal.ofReal q) (volume.restrict (Metric.ball z R)) :=
    DifferentialGeometry.Analysis.Sobolev.memLp_norm_sub_rpow_ball
      (μ := volume) (α := 1 - (d : ℝ)) (q := q) hd hq_pos hα_gt hR
  simpa [hq_def] using h

end Euclidean.Embedding.Morrey
end Sobolev
end Analysis
end DifferentialGeometry
