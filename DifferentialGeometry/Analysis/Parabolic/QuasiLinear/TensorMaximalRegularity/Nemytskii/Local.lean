module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nemytskii.Local.Defs
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.LocallyLipschitz

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable {T : ℝ}

omit [NormedSpace ℝ Y] [CompleteSpace Y] in
omit [NormedSpace ℝ X] [CompleteSpace X] in
theorem nemytskiiOn_coeFn {S : Set X} (hzero : (0 : X) ∈ S)
    {N : S → Y} {L : ℝ≥0} (hN : LipschitzWith L N)
    (f : timeL2 X T) (hf : ∀ᵐ t ∂(timeMeasure T), f t ∈ S) :
    nemytskiiOn hzero hN f hf =ᵐ[timeMeasure T]
      fun t => N (aeSetLift hzero f t) :=
  (memLp_on hzero hN f hf).coeFn_toLp

omit [NormedSpace ℝ X] [CompleteSpace X] in
omit [NormedSpace ℝ Y] [CompleteSpace Y] in
theorem nemytskiiOn_zero_le {S : Set X} (hzero : (0 : X) ∈ S)
    {N : S → Y} {L : ℝ≥0} (hN : LipschitzWith L N) {T : ℝ}
    (hf : ∀ᵐ t ∂(timeMeasure T), ((0 : timeL2 X T) t) ∈ S) :
    ‖nemytskiiOn hzero hN (0 : timeL2 X T) hf‖ ≤
      Real.sqrt T * ‖N ⟨0, hzero⟩‖ := by
  refine timeL2_norm_le_of_ae_bound _ (norm_nonneg _) ?_
  have hcoe := nemytskiiOn_coeFn hzero hN (0 : timeL2 X T) hf
  have hzeroFn := Lp.coeFn_zero (E := X) (p := 2) (μ := timeMeasure T)
  filter_upwards [hcoe, hzeroFn, hf] with t ht htz hmem
  rw [ht]
  simp only [aeSetLift, dite_eq_left hmem]
  have hval : ((0 : timeL2 X T) t) = (0 : X) := by
    simpa only [Pi.zero_apply] using htz
  have hsub : (⟨(0 : timeL2 X T) t, hmem⟩ : S) = ⟨0, hzero⟩ :=
    Subtype.ext hval
  rw [hsub]

omit [NormedSpace ℝ X] [CompleteSpace X] [NormedSpace ℝ Y] [CompleteSpace Y] in
theorem timeL2_norm_le_four
    {Z W V : Type*}
    [NormedAddCommGroup Z]
    [NormedAddCommGroup W]
    [NormedAddCommGroup V]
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

omit [NormedSpace ℝ Y] [CompleteSpace Y] in
omit [CompleteSpace X] in
theorem nemytskiiTameOn_coeFn {S : Set X} (hzero : (0 : X) ∈ S) {R : ℝ}
    (hR : 0 ≤ R) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (J : X →L[ℝ] Z) (hstate : ∀ u : S, ‖J (u : X)‖ ≤ R)
    {N : S → Y} (hN : Continuous N) {A B C : ℝ≥0}
    (htame : ∀ u v : S,
      ‖N u - N v‖ ≤
        (A : ℝ) * R * ‖(u : X) - (v : X)‖ +
          (B : ℝ) * ‖J ((u : X) - (v : X))‖ +
          (C : ℝ) * (‖(u : X)‖ + ‖(v : X)‖) *
            ‖J ((u : X) - (v : X))‖)
    (f : timeL2 X T) (hf : ∀ᵐ t ∂(timeMeasure T), f t ∈ S) :
    nemytskiiTameOn hzero hR J hstate hN htame f hf =ᵐ[timeMeasure T]
      fun t => N (aeSetLift hzero f t) :=
  (memLp_tame hzero hR J hstate N hN A B C htame f hf).coeFn_toLp

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

end

section
noncomputable section

open MeasureTheory Set Filter
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

theorem ae_residual_lift_of_ball_imp
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y]
    [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    {T r outer : ℝ} (K : X →L[ℝ] Z)
    (hzero : (0 : X) ∈ {v | ‖K v‖ ≤ r}) (N : ℝ → {v : X | ‖K v‖ ≤ r} → Y)
    (field : timeL2 X T) (force : timeL2 Y T) (W : ℝ → X) (f₀ : X)
    (F : ℝ → X → Y) (hrOuter : r ≤ outer)
    (hfield : field =ᵐ[timeMeasure T] (fun t => W t - f₀))
    (hstate : ∀ᵐ t ∂(timeMeasure T), field t ∈ {v | ‖K v‖ ≤ r})
    (hforce : ∀ᵐ t ∂(timeMeasure T), ‖K (W t - f₀)‖ ≤ outer → force t = F t (W t))
    (hN : ∀ t (hW : ‖K (W t - f₀)‖ ≤ r), F t (W t) = N t ⟨W t - f₀, hW⟩) :
    force =ᵐ[timeMeasure T] (fun t => N t (aeSetLift hzero field t)) := by
  filter_upwards [hforce, hfield, hstate, aeSetLift_coe_ae hzero field hstate] with
    t hf hfieldt hstatet hlift
  have hW : ‖K (W t - f₀)‖ ≤ r := by
    rw [← hfieldt]
    exact hstatet
  have houter : ‖K (W t - f₀)‖ ≤ outer := hW.trans hrOuter
  have hNval := hN t hW
  have heqLift : aeSetLift hzero field t = ⟨W t - f₀, hW⟩ := by
    apply Subtype.ext
    exact hlift.trans hfieldt
  rw [hf houter, hNval, heqLift]

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear
end
end
