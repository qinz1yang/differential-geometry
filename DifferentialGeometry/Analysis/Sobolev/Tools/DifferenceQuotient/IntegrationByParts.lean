module

public import DifferentialGeometry.Analysis.Sobolev.Tools.DifferenceQuotient

public section

noncomputable section

open MeasureTheory Set

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem setIntegral_mul_diffQuot_eq_neg_setIntegral_diffQuot_mul
    {Ω : Set E} {f g : E → ℝ} (k : Fin d) (h : ℝ)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hsupport : Function.support g ⊆ Ω)
    (htranslate : Function.support (Sobolev.translate k (-h) g) ⊆ Ω) :
    ∫ x in Ω, f x * diffQuot k (-h) g x =
      -∫ x in Ω, diffQuot k h f x * g x := by
  by_cases hh : h = 0
  · subst h
    simp
  have hg_zero (x : E) (hx : x ∉ Ω) : g x = 0 := by
    by_contra hne
    exact hx (hsupport hne)
  have hg_shift_zero (x : E) (hx : x ∉ Ω) :
      g (x + (-h) • EuclideanSpace.single k 1) = 0 := by
    by_contra hne
    exact hx (htranslate hne)
  have hleft (x : E) (hx : x ∉ Ω) : f x * diffQuot k (-h) g x = 0 := by
    rw [diffQuot_apply_of_ne k (neg_ne_zero.mpr hh), hg_shift_zero x hx, hg_zero x hx]
    ring
  have hright (x : E) (hx : x ∉ Ω) : diffQuot k h f x * g x = 0 := by
    rw [hg_zero x hx, mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hleft,
    setIntegral_eq_integral_of_forall_compl_eq_zero hright]
  have hibp := integral_diffQuot_mul_eq_neg_integral_mul_diffQuot k hh hf hg
  linarith

theorem setIntegral_mul_diffQuot_eq_neg_setIntegral_diffQuot_mul_of_cthickening_subset
    {Ω : Set E} {f g : E → ℝ} (k : Fin d) (h : ℝ)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hroom : Metric.cthickening |h| (Function.support g) ⊆ Ω) :
    ∫ x in Ω, f x * diffQuot k (-h) g x =
      -∫ x in Ω, diffQuot k h f x * g x := by
  apply setIntegral_mul_diffQuot_eq_neg_setIntegral_diffQuot_mul k h hf hg
    ((Metric.self_subset_cthickening (Function.support g)).trans hroom)
  intro x hx
  apply hroom
  refine Metric.mem_cthickening_of_dist_le x
    (x + (-h) • EuclideanSpace.single k 1) |h| (Function.support g) hx ?_
  rw [dist_eq_norm, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg, norm_smul]
  simp

private theorem translate_mem_of_support
    {Ω : Set E} {η : E → ℝ} (k : Fin d) (h : ℝ)
    (hηs : Metric.cthickening |h| (tsupport η) ⊆ Ω) {x : E} (hx : x ∈ tsupport η) :
    x + h • EuclideanSpace.single k (1 : ℝ) ∈ Ω := by
  apply hηs
  apply Metric.closedBall_subset_cthickening hx |h|
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
  simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, le_refl]

theorem integral_mul_diffQuot_eq_neg_integral_diffQuot_mul_local
    {Ω : Set E} (hΩ : MeasurableSet Ω) {F G η : E → ℝ}
    (hF : MemLp F 2 (volume.restrict Ω)) (hG : MemLp G 2 volume)
    (hGs : Function.support G ⊆ tsupport η)
    (k : Fin d) (h : ℝ) (hηs : Metric.cthickening |h| (tsupport η) ⊆ Ω) :
    (∫ x in Ω, F x * diffQuot k (-h) G x) = -∫ x, diffQuot k h F x * G x := by
  by_cases hh : h = 0
  · simp [hh]
  have hF0 : MemLp (Ω.indicator F) 2 volume := (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr hF
  have hi := integral_diffQuot_mul_eq_neg_integral_mul_diffQuot k hh hF0 hG
  have hleft : (∫ x, Ω.indicator F x * diffQuot k (-h) G x) =
      ∫ x in Ω, F x * diffQuot k (-h) G x := by
    rw [← integral_indicator hΩ]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Ω <;> simp [hx]
  have hright : (∫ x, diffQuot k h (Ω.indicator F) x * G x) =
      ∫ x, diffQuot k h F x * G x := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : G x = 0
    · simp [hx]
    have hxs := hGs hx
    have hbase := hηs (Metric.self_subset_cthickening _ hxs)
    have hshift := translate_mem_of_support k h hηs hxs
    simp only [diffQuot_apply_of_ne k hh, indicator_of_mem hbase, indicator_of_mem hshift]
  rw [hleft, hright] at hi
  linarith

end DifferentialGeometry.Analysis.Sobolev
