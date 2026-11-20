module

public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2.Defs

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

theorem timeL2_norm_le_of_ae_three_bound
    {T : ℝ} {X Y Z W : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z] [NormedAddCommGroup W]
    (h : timeL2 X T) (p : timeL2 Y T) (q : timeL2 Z T) (r : timeL2 W T)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hbound : ∀ᵐ t ∂(timeMeasure T), ‖h t‖ ≤ A * ‖p t‖ + B * ‖q t‖ + C * ‖r t‖) :
    ‖h‖ ≤ A * ‖p‖ + B * ‖q‖ + C * ‖r‖ := by
  set Pf : ℝ → ℝ := fun t => ‖(p : ℝ → Y) t‖ with hPf
  set Qf : ℝ → ℝ := fun t => ‖(q : ℝ → Z) t‖ with hQf
  set Rf : ℝ → ℝ := fun t => ‖(r : ℝ → W) t‖ with hRf
  have hmono : eLpNorm (h : ℝ → X) 2 (timeMeasure T) ≤
      eLpNorm (A • Pf + B • Qf + C • Rf) 2 (timeMeasure T) := by
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable h) ?_
    filter_upwards [hbound] with t ht
    have happ : (A • Pf + B • Qf + C • Rf) t = A * ‖p t‖ + B * ‖q t‖ + C * ‖r t‖ := by
      simp only [hPf, hQf, hRf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hge : 0 ≤ (A • Pf + B • Qf + C • Rf) t := by
      rw [happ]
      exact add_nonneg
        (add_nonneg (mul_nonneg hA (norm_nonneg _)) (mul_nonneg hB (norm_nonneg _)))
        (mul_nonneg hC (norm_nonneg _))
    rw [Real.norm_eq_abs, abs_of_nonneg hge, happ]
    exact ht
  have htri : eLpNorm (A • Pf + B • Qf + C • Rf) 2 (timeMeasure T) ≤
      eLpNorm (A • Pf) 2 (timeMeasure T) + eLpNorm (B • Qf) 2 (timeMeasure T)
        + eLpNorm (C • Rf) 2 (timeMeasure T) := by
    have step1 : eLpNorm (A • Pf + B • Qf + C • Rf) 2 (timeMeasure T) ≤
        eLpNorm (A • Pf + B • Qf) 2 (timeMeasure T) + eLpNorm (C • Rf) 2 (timeMeasure T) :=
      eLpNorm_add_le (by norm_num)
    have step2 : eLpNorm (A • Pf + B • Qf) 2 (timeMeasure T) ≤
        eLpNorm (A • Pf) 2 (timeMeasure T) + eLpNorm (B • Qf) 2 (timeMeasure T) :=
      eLpNorm_add_le (by norm_num)
    exact le_trans step1 (add_le_add step2 le_rfl)
  have hscaleP : eLpNorm (A • Pf) 2 (timeMeasure T) =
      ENNReal.ofReal A * eLpNorm (p : ℝ → Y) 2 (timeMeasure T) := by
    rw [eLpNorm_const_smul, eLpNorm_norm _ (Lp.aestronglyMeasurable p),
      Real.enorm_eq_ofReal hA]
  have hscaleQ : eLpNorm (B • Qf) 2 (timeMeasure T) =
      ENNReal.ofReal B * eLpNorm (q : ℝ → Z) 2 (timeMeasure T) := by
    rw [eLpNorm_const_smul, eLpNorm_norm _ (Lp.aestronglyMeasurable q),
      Real.enorm_eq_ofReal hB]
  have hscaleR : eLpNorm (C • Rf) 2 (timeMeasure T) =
      ENNReal.ofReal C * eLpNorm (r : ℝ → W) 2 (timeMeasure T) := by
    rw [eLpNorm_const_smul, eLpNorm_norm _ (Lp.aestronglyMeasurable r),
      Real.enorm_eq_ofReal hC]
  have hp_top : eLpNorm (p : ℝ → Y) 2 (timeMeasure T) ≠ ⊤ := Lp.eLpNorm_ne_top p
  have hq_top : eLpNorm (q : ℝ → Z) 2 (timeMeasure T) ≠ ⊤ := Lp.eLpNorm_ne_top q
  have hr_top : eLpNorm (r : ℝ → W) 2 (timeMeasure T) ≠ ⊤ := Lp.eLpNorm_ne_top r
  have hAp_ne : ENNReal.ofReal A * eLpNorm (p : ℝ → Y) 2 (timeMeasure T) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp_top
  have hBq_ne : ENNReal.ofReal B * eLpNorm (q : ℝ → Z) 2 (timeMeasure T) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq_top
  have hCr_ne : ENNReal.ofReal C * eLpNorm (r : ℝ → W) 2 (timeMeasure T) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr_top
  have hfinal : eLpNorm (h : ℝ → X) 2 (timeMeasure T) ≤
      ENNReal.ofReal A * eLpNorm (p : ℝ → Y) 2 (timeMeasure T) +
        ENNReal.ofReal B * eLpNorm (q : ℝ → Z) 2 (timeMeasure T) +
        ENNReal.ofReal C * eLpNorm (r : ℝ → W) 2 (timeMeasure T) := by
    calc eLpNorm (h : ℝ → X) 2 (timeMeasure T)
        ≤ eLpNorm (A • Pf) 2 (timeMeasure T) + eLpNorm (B • Qf) 2 (timeMeasure T)
            + eLpNorm (C • Rf) 2 (timeMeasure T) := hmono.trans htri
      _ = _ := by rw [hscaleP, hscaleQ, hscaleR]
  have hrhs_ne : ENNReal.ofReal A * eLpNorm (p : ℝ → Y) 2 (timeMeasure T) +
      ENNReal.ofReal B * eLpNorm (q : ℝ → Z) 2 (timeMeasure T) +
      ENNReal.ofReal C * eLpNorm (r : ℝ → W) 2 (timeMeasure T) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hAp_ne, hBq_ne⟩, hCr_ne⟩
  have hnormh : ‖h‖ = (eLpNorm (h : ℝ → X) 2 (timeMeasure T)).toReal := rfl
  have hnormp : ‖p‖ = (eLpNorm (p : ℝ → Y) 2 (timeMeasure T)).toReal := rfl
  have hnormq : ‖q‖ = (eLpNorm (q : ℝ → Z) 2 (timeMeasure T)).toReal := rfl
  have hnormr : ‖r‖ = (eLpNorm (r : ℝ → W) 2 (timeMeasure T)).toReal := rfl
  rw [hnormh, hnormp, hnormq, hnormr]
  refine le_trans (ENNReal.toReal_mono hrhs_ne hfinal) ?_
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hAp_ne, hBq_ne⟩) hCr_ne,
    ENNReal.toReal_add hAp_ne hBq_ne,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hA, ENNReal.toReal_ofReal hB, ENNReal.toReal_ofReal hC]

theorem timeL2_norm_le_of_ae_four_bound
    {T : ℝ} {X Y Z W V : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    [NormedAddCommGroup W] [NormedAddCommGroup V]
    (h : timeL2 X T) (p : timeL2 Y T) (q : timeL2 Z T)
    (r : timeL2 W T) (s : timeL2 V T) {A B C D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hbound : ∀ᵐ t ∂(timeMeasure T),
      ‖h t‖ ≤ A * ‖p t‖ + B * ‖q t‖ + C * ‖r t‖ + D * ‖s t‖) :
    ‖h‖ ≤ A * ‖p‖ + B * ‖q‖ + C * ‖r‖ + D * ‖s‖ := by
  let Pf : ℝ → ℝ := fun t => ‖(p : ℝ → Y) t‖
  let Qf : ℝ → ℝ := fun t => ‖(q : ℝ → Z) t‖
  let Rf : ℝ → ℝ := fun t => ‖(r : ℝ → W) t‖
  let Sf : ℝ → ℝ := fun t => ‖(s : ℝ → V) t‖
  have hPm : AEStronglyMeasurable Pf (timeMeasure T) := (Lp.aestronglyMeasurable p).norm
  have hQm : AEStronglyMeasurable Qf (timeMeasure T) := (Lp.aestronglyMeasurable q).norm
  have hRm : AEStronglyMeasurable Rf (timeMeasure T) := (Lp.aestronglyMeasurable r).norm
  have hSm : AEStronglyMeasurable Sf (timeMeasure T) := (Lp.aestronglyMeasurable s).norm
  have hAPm : AEStronglyMeasurable (A • Pf) (timeMeasure T) := hPm.const_smul A
  have hBQm : AEStronglyMeasurable (B • Qf) (timeMeasure T) := hQm.const_smul B
  have hCRm : AEStronglyMeasurable (C • Rf) (timeMeasure T) := hRm.const_smul C
  have hDSm : AEStronglyMeasurable (D • Sf) (timeMeasure T) := hSm.const_smul D
  let major : ℝ → ℝ := A • Pf + B • Qf + C • Rf + D • Sf
  have hmono : eLpNorm (h : ℝ → X) 2 (timeMeasure T) ≤
      eLpNorm major 2 (timeMeasure T) := by
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable h) ?_
    filter_upwards [hbound] with t ht
    have happ : major t =
        A * ‖p t‖ + B * ‖q t‖ + C * ‖r t‖ + D * ‖s t‖ := by
      simp only [major, Pf, Qf, Rf, Sf, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hnonneg : 0 ≤ major t := by
      rw [happ]
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, happ]
    exact ht
  have htri₁ : eLpNorm major 2 (timeMeasure T) ≤
      eLpNorm (A • Pf + B • Qf + C • Rf) 2 (timeMeasure T) +
        eLpNorm (D • Sf) 2 (timeMeasure T) := by
    exact eLpNorm_add_le (by norm_num : (1 : ENNReal) ≤ 2)
  have htri₂ : eLpNorm (A • Pf + B • Qf + C • Rf) 2 (timeMeasure T) ≤
      eLpNorm (A • Pf + B • Qf) 2 (timeMeasure T) +
        eLpNorm (C • Rf) 2 (timeMeasure T) := by
    exact eLpNorm_add_le (by norm_num : (1 : ENNReal) ≤ 2)
  have htri₃ : eLpNorm (A • Pf + B • Qf) 2 (timeMeasure T) ≤
      eLpNorm (A • Pf) 2 (timeMeasure T) +
        eLpNorm (B • Qf) 2 (timeMeasure T) :=
    eLpNorm_add_le (by norm_num : (1 : ENNReal) ≤ 2)
  have hscaleP : eLpNorm (A • Pf) 2 (timeMeasure T) =
      ENNReal.ofReal A * eLpNorm (p : ℝ → Y) 2 (timeMeasure T) := by
    rw [eLpNorm_const_smul]
    change ‖A‖ₑ * eLpNorm (fun t => ‖(p : ℝ → Y) t‖) 2 (timeMeasure T) = _
    rw [eLpNorm_norm (p := (2 : ENNReal)) (μ := timeMeasure T)
      (p : ℝ → Y) (Lp.aestronglyMeasurable p), Real.enorm_eq_ofReal hA]
  have hscaleQ : eLpNorm (B • Qf) 2 (timeMeasure T) =
      ENNReal.ofReal B * eLpNorm (q : ℝ → Z) 2 (timeMeasure T) := by
    rw [eLpNorm_const_smul]
    change ‖B‖ₑ * eLpNorm (fun t => ‖(q : ℝ → Z) t‖) 2 (timeMeasure T) = _
    rw [eLpNorm_norm (p := (2 : ENNReal)) (μ := timeMeasure T)
      (q : ℝ → Z) (Lp.aestronglyMeasurable q), Real.enorm_eq_ofReal hB]
  have hscaleR : eLpNorm (C • Rf) 2 (timeMeasure T) =
      ENNReal.ofReal C * eLpNorm (r : ℝ → W) 2 (timeMeasure T) := by
    rw [eLpNorm_const_smul]
    change ‖C‖ₑ * eLpNorm (fun t => ‖(r : ℝ → W) t‖) 2 (timeMeasure T) = _
    rw [eLpNorm_norm (p := (2 : ENNReal)) (μ := timeMeasure T)
      (r : ℝ → W) (Lp.aestronglyMeasurable r), Real.enorm_eq_ofReal hC]
  have hscaleS : eLpNorm (D • Sf) 2 (timeMeasure T) =
      ENNReal.ofReal D * eLpNorm (s : ℝ → V) 2 (timeMeasure T) := by
    rw [eLpNorm_const_smul]
    change ‖D‖ₑ * eLpNorm (fun t => ‖(s : ℝ → V) t‖) 2 (timeMeasure T) = _
    rw [eLpNorm_norm (p := (2 : ENNReal)) (μ := timeMeasure T)
      (s : ℝ → V) (Lp.aestronglyMeasurable s), Real.enorm_eq_ofReal hD]
  have hfinal : eLpNorm (h : ℝ → X) 2 (timeMeasure T) ≤
      ENNReal.ofReal A * eLpNorm (p : ℝ → Y) 2 (timeMeasure T) +
        ENNReal.ofReal B * eLpNorm (q : ℝ → Z) 2 (timeMeasure T) +
        ENNReal.ofReal C * eLpNorm (r : ℝ → W) 2 (timeMeasure T) +
        ENNReal.ofReal D * eLpNorm (s : ℝ → V) 2 (timeMeasure T) := by
    calc
      eLpNorm (h : ℝ → X) 2 (timeMeasure T) ≤ eLpNorm major 2 (timeMeasure T) := hmono
      _ ≤ eLpNorm (A • Pf + B • Qf + C • Rf) 2 (timeMeasure T) +
          eLpNorm (D • Sf) 2 (timeMeasure T) := htri₁
      _ ≤ (eLpNorm (A • Pf + B • Qf) 2 (timeMeasure T) +
            eLpNorm (C • Rf) 2 (timeMeasure T)) +
          eLpNorm (D • Sf) 2 (timeMeasure T) :=
        add_le_add htri₂ le_rfl
      _ ≤ ((eLpNorm (A • Pf) 2 (timeMeasure T) +
              eLpNorm (B • Qf) 2 (timeMeasure T)) +
            eLpNorm (C • Rf) 2 (timeMeasure T)) +
          eLpNorm (D • Sf) 2 (timeMeasure T) :=
        add_le_add (add_le_add htri₃ le_rfl) le_rfl
      _ = _ := by rw [hscaleP, hscaleQ, hscaleR, hscaleS]
  have hp_top : eLpNorm (p : ℝ → Y) 2 (timeMeasure T) ≠ ⊤ :=
    ne_top_of_lt (Lp.memLp p)
  have hq_top : eLpNorm (q : ℝ → Z) 2 (timeMeasure T) ≠ ⊤ :=
    ne_top_of_lt (Lp.memLp q)
  have hr_top : eLpNorm (r : ℝ → W) 2 (timeMeasure T) ≠ ⊤ :=
    ne_top_of_lt (Lp.memLp r)
  have hs_top : eLpNorm (s : ℝ → V) 2 (timeMeasure T) ≠ ⊤ :=
    ne_top_of_lt (Lp.memLp s)
  have hp_mul : ENNReal.ofReal A * eLpNorm (p : ℝ → Y) 2 (timeMeasure T) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp_top
  have hq_mul : ENNReal.ofReal B * eLpNorm (q : ℝ → Z) 2 (timeMeasure T) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq_top
  have hr_mul : ENNReal.ofReal C * eLpNorm (r : ℝ → W) 2 (timeMeasure T) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr_top
  have hs_mul : ENNReal.ofReal D * eLpNorm (s : ℝ → V) 2 (timeMeasure T) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hs_top
  have hrhs_ne :
      ENNReal.ofReal A * eLpNorm (p : ℝ → Y) 2 (timeMeasure T) +
        ENNReal.ofReal B * eLpNorm (q : ℝ → Z) 2 (timeMeasure T) +
        ENNReal.ofReal C * eLpNorm (r : ℝ → W) 2 (timeMeasure T) +
        ENNReal.ofReal D * eLpNorm (s : ℝ → V) 2 (timeMeasure T) ≠ ⊤ := by
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hp_mul, hq_mul⟩, hr_mul⟩, hs_mul⟩
  change (eLpNorm (h : ℝ → X) 2 (timeMeasure T)).toReal ≤
    A * (eLpNorm (p : ℝ → Y) 2 (timeMeasure T)).toReal +
      B * (eLpNorm (q : ℝ → Z) 2 (timeMeasure T)).toReal +
      C * (eLpNorm (r : ℝ → W) 2 (timeMeasure T)).toReal +
      D * (eLpNorm (s : ℝ → V) 2 (timeMeasure T)).toReal
  refine le_trans (ENNReal.toReal_mono hrhs_ne hfinal) ?_
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr
        ⟨ENNReal.add_ne_top.mpr ⟨hp_mul, hq_mul⟩, hr_mul⟩) hs_mul,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hp_mul, hq_mul⟩) hr_mul,
    ENNReal.toReal_add hp_mul hq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hA, ENNReal.toReal_ofReal hB,
    ENNReal.toReal_ofReal hC, ENNReal.toReal_ofReal hD]

variable {T : ℝ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {Y : Type*} [NormedAddCommGroup Y]

theorem nemytskii_tame_time_bound
    (ι : X →L[ℝ] H) {N : X → Y} {K : ℝ≥0} {Minf Dinf : ℝ}
    (hMinf : 0 ≤ Minf) (hDinf : 0 ≤ Dinf)
    (htame : ∀ (x x' : X),
      ‖N x - N x'‖ ≤
        (K : ℝ) * ((1 + max ‖ι x‖ ‖ι x'‖) * ‖x - x'‖ + max ‖x‖ ‖x'‖ * ‖ι (x - x')‖))
    (u v : timeL2 X T) (w w' : timeL2 Y T)
    (hw : w =ᵐ[timeMeasure T] fun t => N (u t))
    (hw' : w' =ᵐ[timeMeasure T] fun t => N (v t))
    (huM : ∀ᵐ t ∂(timeMeasure T), ‖ι (u t)‖ ≤ Minf)
    (hvM : ∀ᵐ t ∂(timeMeasure T), ‖ι (v t)‖ ≤ Minf)
    (hdiff : ∀ᵐ t ∂(timeMeasure T), ‖ι (u t - v t)‖ ≤ Dinf) :
    ‖w - w'‖ ≤
      (K : ℝ) * (1 + Minf) * ‖u - v‖ + (K : ℝ) * Dinf * ‖u‖ + (K : ℝ) * Dinf * ‖v‖ := by
  have hbound : ∀ᵐ t ∂(timeMeasure T),
      ‖(w - w') t‖ ≤
        ((K : ℝ) * (1 + Minf)) * ‖(u - v) t‖
          + ((K : ℝ) * Dinf) * ‖u t‖ + ((K : ℝ) * Dinf) * ‖v t‖ := by
    filter_upwards [Lp.coeFn_sub w w', hw, hw', Lp.coeFn_sub u v, huM, hvM, hdiff]
      with t htw htwu htwv htuv htuM htvM htdiff
    have huvnorm : ‖(u - v) t‖ = ‖u t - v t‖ := by rw [htuv, Pi.sub_apply]
    rw [htw, Pi.sub_apply, htwu, htwv, huvnorm]
    have h1 : (1 + max ‖ι (u t)‖ ‖ι (v t)‖) * ‖u t - v t‖ ≤ (1 + Minf) * ‖u t - v t‖ :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl (max_le htuM htvM)) (norm_nonneg _)
    have hmaxsum : max ‖u t‖ ‖v t‖ ≤ ‖u t‖ + ‖v t‖ :=
      max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    have h2 : max ‖u t‖ ‖v t‖ * ‖ι (u t - v t)‖ ≤ (‖u t‖ + ‖v t‖) * Dinf :=
      mul_le_mul hmaxsum htdiff (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    calc ‖N (u t) - N (v t)‖
        ≤ (K : ℝ) * ((1 + max ‖ι (u t)‖ ‖ι (v t)‖) * ‖u t - v t‖
            + max ‖u t‖ ‖v t‖ * ‖ι (u t - v t)‖) := htame (u t) (v t)
      _ ≤ (K : ℝ) * ((1 + Minf) * ‖u t - v t‖ + (‖u t‖ + ‖v t‖) * Dinf) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) K.coe_nonneg
      _ = ((K : ℝ) * (1 + Minf)) * ‖u t - v t‖
            + ((K : ℝ) * Dinf) * ‖u t‖ + ((K : ℝ) * Dinf) * ‖v t‖ := by ring
  have hA : 0 ≤ (K : ℝ) * (1 + Minf) := mul_nonneg K.coe_nonneg (add_nonneg (by norm_num) hMinf)
  have hBC : 0 ≤ (K : ℝ) * Dinf := mul_nonneg K.coe_nonneg hDinf
  exact timeL2_norm_le_of_ae_three_bound (w - w') (u - v) u v hA hBC hBC hbound

theorem nemytskii_tame_time_bound_of_norm_le
    (ι : X →L[ℝ] H) {N : X → Y} {K : ℝ≥0} {Minf Dinf M₂ : ℝ}
    (hMinf : 0 ≤ Minf) (hDinf : 0 ≤ Dinf)
    (htame : ∀ (x x' : X),
      ‖N x - N x'‖ ≤
        (K : ℝ) * ((1 + max ‖ι x‖ ‖ι x'‖) * ‖x - x'‖ + max ‖x‖ ‖x'‖ * ‖ι (x - x')‖))
    (u v : timeL2 X T) (w w' : timeL2 Y T)
    (hw : w =ᵐ[timeMeasure T] fun t => N (u t))
    (hw' : w' =ᵐ[timeMeasure T] fun t => N (v t))
    (huM : ∀ᵐ t ∂(timeMeasure T), ‖ι (u t)‖ ≤ Minf)
    (hvM : ∀ᵐ t ∂(timeMeasure T), ‖ι (v t)‖ ≤ Minf)
    (hdiff : ∀ᵐ t ∂(timeMeasure T), ‖ι (u t - v t)‖ ≤ Dinf)
    (hu2 : ‖u‖ ≤ M₂) (hv2 : ‖v‖ ≤ M₂) :
    ‖w - w'‖ ≤ (K : ℝ) * (1 + Minf) * ‖u - v‖ + 2 * ((K : ℝ) * Dinf * M₂) := by
  refine le_trans
    (nemytskii_tame_time_bound ι hMinf hDinf htame u v w w' hw hw' huM hvM hdiff) ?_
  have hKD : 0 ≤ (K : ℝ) * Dinf := mul_nonneg K.coe_nonneg hDinf
  have hu : (K : ℝ) * Dinf * ‖u‖ ≤ (K : ℝ) * Dinf * M₂ := mul_le_mul_of_nonneg_left hu2 hKD
  have hv : (K : ℝ) * Dinf * ‖v‖ ≤ (K : ℝ) * Dinf * M₂ := mul_le_mul_of_nonneg_left hv2 hKD
  have hsum : (K : ℝ) * Dinf * ‖u‖ + (K : ℝ) * Dinf * ‖v‖ ≤ 2 * ((K : ℝ) * Dinf * M₂) := by
    rw [two_mul]
    exact add_le_add hu hv
  rw [add_assoc]
  exact add_le_add le_rfl hsum

end DifferentialGeometry.Analysis.Parabolic
