module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Interval Topology

namespace HasDerivAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem integral_volterra_zero {t : ℝ} {b db : ℝ → ℝ} {k : ℝ → E}
    {Cdb Ck : ℝ} (hb : ∀ q, HasDerivAt b (db q) q)
    (hdb : ∀ q, ‖db q‖ ≤ Cdb) (hb0 : b 0 = 0)
    (hk : Continuous k) (hk_bound : ∀ r, ‖k r‖ ≤ Ck) :
    HasDerivAt (fun q : ℝ => ∫ r in (0 : ℝ)..q, b (q - r) • k r)
      (∫ r in (0 : ℝ)..t, db (t - r) • k r) t := by
  have hb_cont : Continuous b :=
    continuous_iff_continuousAt.mpr fun q => (hb q).continuousAt
  have hdb_eq : db = _root_.deriv b := funext fun q => (hb q).deriv.symm
  have hdb_meas : Measurable db := hdb_eq ▸ measurable_deriv b
  have hCdb : 0 ≤ Cdb := (norm_nonneg (db 0)).trans (hdb 0)
  let fixed : ℝ → E := fun q =>
    ∫ r in (0 : ℝ)..t, b (q - r) • k r
  let tail : ℝ → E := fun q =>
    ∫ r in t..q, b (q - r) • k r
  let F₀ : ℝ → ℝ → E := fun q r => b (q - r) • k r
  let F₁ : ℝ → ℝ → E := fun q r => db (q - r) • k r
  let bound : ℝ → ℝ := fun _ => Cdb * Ck
  have hfixed : HasDerivAt fixed
      (∫ r in (0 : ℝ)..t, db (t - r) • k r) t := by
    have hs : (Set.univ : Set ℝ) ∈ 𝓝 t := Filter.univ_mem
    have hmeas : ∀ᶠ q in 𝓝 t,
        AEStronglyMeasurable (F₀ q)
          (volume.restrict (Set.uIoc (0 : ℝ) t)) := by
      apply Filter.Eventually.of_forall
      intro q
      exact ((hb_cont.comp (continuous_const.sub continuous_id)).smul hk)
        |>.aestronglyMeasurable.restrict
    have hint : IntervalIntegrable (F₀ t) volume 0 t :=
      ((hb_cont.comp (continuous_const.sub continuous_id)).smul hk)
        |>.intervalIntegrable 0 t
    have hdbt : Measurable fun r : ℝ => db (t - r) :=
      hdb_meas.comp (measurable_const.sub measurable_id)
    have hder_meas : AEStronglyMeasurable (F₁ t)
        (volume.restrict (Set.uIoc (0 : ℝ) t)) :=
      (hdbt.aestronglyMeasurable.smul hk.aestronglyMeasurable).restrict
    have hbound : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Set.uIoc (0 : ℝ) t →
        ∀ q ∈ Set.univ, ‖F₁ q r‖ ≤ bound r := by
      apply Filter.Eventually.of_forall
      intro r hr q hq
      dsimp only [F₁, bound]
      rw [norm_smul]
      exact mul_le_mul (hdb (q - r)) (hk_bound r) (norm_nonneg _) hCdb
    have hbound_int : IntervalIntegrable bound volume 0 t := by
      apply Continuous.intervalIntegrable
      fun_prop
    have hdiff : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Set.uIoc (0 : ℝ) t →
        ∀ q ∈ Set.univ, HasDerivAt (F₀ · r) (F₁ q r) q := by
      apply Filter.Eventually.of_forall
      intro r hr q hq
      have harg : HasDerivAt (fun s : ℝ => s - r) 1 q := by
        simpa using (hasDerivAt_id q).sub_const r
      have hcomp := (hb (q - r)).comp q harg
      dsimp only [F₀, F₁]
      simpa only [Function.comp_apply, mul_one, one_mul] using
        hcomp.smul_const (k r)
    have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F₀) (F' := F₁) (bound := bound) hs hmeas hint hder_meas
        hbound hbound_int hdiff
    simpa only [fixed, F₀, F₁] using key.2
  have hb_lip : ∀ q r : ℝ, ‖b (q - r)‖ ≤ Cdb * |q - r| := by
    intro q r
    calc
      ‖b (q - r)‖ = ‖b (q - r) - b 0‖ := by rw [hb0, sub_zero]
      _ ≤ Cdb * ‖(q - r) - 0‖ := by
        exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := b) (f' := fun s => db s) (s := Set.univ)
          (fun s hs => (hb s).hasDerivWithinAt)
          (fun s hs => hdb s) convex_univ
          (Set.mem_univ 0) (Set.mem_univ (q - r))
      _ = Cdb * |q - r| := by simp [Real.norm_eq_abs]
  have htail_bound : ∀ q : ℝ,
      ‖tail q‖ ≤ (Cdb * Ck) * ‖q - t‖ ^ 2 := by
    have hCk : 0 ≤ Ck := (norm_nonneg (k 0)).trans (hk_bound 0)
    intro q
    have hraw := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := t) (b := q)
      (C := (Cdb * Ck) * |q - t|)
      (f := fun r : ℝ => b (q - r) • k r) (fun r hr => by
        have hr' : r ∈ Set.uIcc t q := Set.uIoc_subset_uIcc hr
        have hdist : |q - r| ≤ |q - t| :=
          abs_sub_right_of_mem_uIcc hr'
        rw [norm_smul]
        calc
          ‖b (q - r)‖ * ‖k r‖ ≤
              (Cdb * |q - r|) * Ck := by
            exact mul_le_mul (hb_lip q r) (hk_bound r)
              (norm_nonneg _) (mul_nonneg hCdb (abs_nonneg _))
          _ ≤ (Cdb * |q - t|) * Ck := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdist hCdb) hCk
          _ = (Cdb * Ck) * |q - t| := by ring)
    dsimp only [tail]
    calc
      ‖∫ r in t..q, b (q - r) • k r‖ ≤
          ((Cdb * Ck) * |q - t|) * |q - t| := hraw
      _ = (Cdb * Ck) * ‖q - t‖ ^ 2 := by
        rw [Real.norm_eq_abs]
        ring
  have htail_big : tail =O[𝓝 t] (fun q : ℝ => ‖q - t‖ ^ 2) := by
    apply isBigO_iff.2
    refine ⟨Cdb * Ck, ?_⟩
    filter_upwards with q
    simpa only [Real.norm_eq_abs, abs_pow, abs_abs,
      abs_of_nonneg (sq_nonneg |q - t|)] using htail_bound q
  have htail_der : HasDerivAt tail 0 t := by
    rw [hasDerivAt_iff_hasFDerivAt]
    simpa using htail_big.hasFDerivAt (by norm_num : 1 < (2 : ℕ))
  have hsplit :
      (fun q : ℝ => ∫ r in (0 : ℝ)..q, b (q - r) • k r) =
        fun q => fixed q + tail q := by
    funext q
    symm
    apply intervalIntegral.integral_add_adjacent_intervals
    · exact ((hb_cont.comp (continuous_const.sub continuous_id)).smul hk)
        |>.intervalIntegrable 0 t
    · exact ((hb_cont.comp (continuous_const.sub continuous_id)).smul hk)
        |>.intervalIntegrable t q
  rw [hsplit]
  exact ((hfixed.add htail_der).congr_deriv (by simp)).congr_of_eventuallyEq <|
    Filter.Eventually.of_forall fun q => by rfl

theorem integral_volterra {b db : ℝ → ℝ} {k : ℝ → E} {t Cdb Ck : ℝ}
    (hb : ∀ q, HasDerivAt b (db q) q) (hdb : ∀ q, ‖db q‖ ≤ Cdb)
    (hk : Continuous k) (hk_bound : ∀ r, ‖k r‖ ≤ Ck) :
    HasDerivAt (fun q : ℝ => ∫ r in (0 : ℝ)..q, b (q - r) • k r)
      (b 0 • k t + ∫ r in (0 : ℝ)..t, db (t - r) • k r) t := by
  have hb_cont : Continuous b :=
    continuous_iff_continuousAt.mpr fun q => (hb q).continuousAt
  let bz : ℝ → ℝ := fun q => b q - b 0
  have hbz_cont : Continuous bz := by
    exact hb_cont.sub continuous_const
  have hbz : ∀ q : ℝ, HasDerivAt bz (db q) q := by
    intro q
    exact ((hb q).sub_const (b 0)).congr_of_eventuallyEq <|
      Filter.Eventually.of_forall fun s => by rfl
  have hbz0 : bz 0 = 0 := by simp [bz]
  have hz := integral_volterra_zero (t := t) hbz hdb hbz0 hk hk_bound
  have hb0cont : Continuous fun _ : ℝ => b 0 := continuous_const
  have hc : HasDerivAt
      (fun q : ℝ => ∫ r in (0 : ℝ)..q, b 0 • k r) (b 0 • k t) t :=
    (hb0cont.smul hk).integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have hsplit :
      (fun q : ℝ => ∫ r in (0 : ℝ)..q, b (q - r) • k r) =
        fun q => (∫ r in (0 : ℝ)..q, b 0 • k r) +
          ∫ r in (0 : ℝ)..q, bz (q - r) • k r := by
    funext q
    have hconst :=
      (hb0cont.smul hk).intervalIntegrable (μ := volume) 0 q
    have hshift : Continuous (fun r : ℝ => q - r) :=
      continuous_const.sub continuous_id
    have hbzint :=
      ((hbz_cont.comp hshift).smul hk).intervalIntegrable
        (μ := volume) 0 q
    rw [← intervalIntegral.integral_add
      (f := fun r : ℝ => b 0 • k r)
      (g := fun r : ℝ => bz (q - r) • k r) hconst hbzint]
    apply intervalIntegral.integral_congr
    intro r hr
    dsimp only [bz]
    rw [← add_smul]
    congr 1
    ring
  rw [hsplit]
  exact (hc.add hz).congr_of_eventuallyEq <|
    Filter.Eventually.of_forall fun q => by rfl

end HasDerivAt

end
