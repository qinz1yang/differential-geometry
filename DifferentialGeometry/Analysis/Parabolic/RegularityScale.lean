module

public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Operator.Basic
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Operator.L2
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Parabolic

noncomputable section

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

structure ParabolicScale (T : ℝ) where
  X : ℝ → Type*
  [normed : ∀ a, NormedAddCommGroup (X a)]
  [space : ∀ a, NormedSpace ℝ (X a)]
  [complete : ∀ a, CompleteSpace (X a)]
  J : ∀ {a b : ℝ}, a ≤ b → X b →L[ℝ] X a
  J_injective : ∀ {a b : ℝ} (hab : a ≤ b), Function.Injective (J hab)
  J_comp : ∀ {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c),
    (J hab).comp (J hbc) = J (hab.trans hbc)
  D : ∀ a, timeL2 (X a) T →L[ℝ] timeL2 (X (a + 2)) T
  D_compat : ∀ {a b : ℝ} (hab : a ≤ b)
    (F : timeL2 (X b) T),
    (J (by linarith : a + 2 ≤ b + 2)).compLpL 2 (timeMeasure T) (D b F) =
      D a ((J hab).compLpL 2 (timeMeasure T) F)

attribute [instance] ParabolicScale.normed ParabolicScale.space ParabolicScale.complete


variable {X Y Z W : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {T : ℝ}

section FixedPoint

def timeResponse
    (L : X →L[ℝ] timeL2 Z T) (J : Z →L[ℝ] Y)
    (C : ℝ≥0) (hC : ∀ f, ∀ᵐ t ∂timeMeasure T, ‖J (L f t)‖ ≤ (C : ℝ) * ‖f‖)
    (A : ℝ → Y →L[ℝ] W) (hA : MemLp A 2 (timeMeasure T)) (f : X) : timeL2 W T :=
  timeOpL2 A hA (fun t => J (L f t))
    (J.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (L f)))
    (C * ‖f‖₊) (hC f)

omit [CompleteSpace W] in
private theorem timeResponse_ae
    (L : X →L[ℝ] timeL2 Z T) (J : Z →L[ℝ] Y)
    (C : ℝ≥0) (hC : ∀ f, ∀ᵐ t ∂timeMeasure T, ‖J (L f t)‖ ≤ (C : ℝ) * ‖f‖)
    (A : ℝ → Y →L[ℝ] W) (hA : MemLp A 2 (timeMeasure T)) (f : X) :
    timeResponse L J C hC A hA f =ᵐ[timeMeasure T] fun t => A t (J (L f t)) :=
  timeOpL2_apply_ae _ _ _ _ _ _

omit [CompleteSpace W] in
private theorem timeResponse_sub
    (L : X →L[ℝ] timeL2 Z T) (J : Z →L[ℝ] Y)
    (C : ℝ≥0) (hC : ∀ f, ∀ᵐ t ∂timeMeasure T, ‖J (L f t)‖ ≤ (C : ℝ) * ‖f‖)
    (A : ℝ → Y →L[ℝ] W) (hA : MemLp A 2 (timeMeasure T)) (f f' : X) :
    timeResponse L J C hC A hA f - timeResponse L J C hC A hA f' =
      timeResponse L J C hC A hA (f - f') := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (timeResponse L J C hC A hA f)
      (timeResponse L J C hC A hA f'),
    timeResponse_ae L J C hC A hA f,
    timeResponse_ae L J C hC A hA f',
    timeResponse_ae L J C hC A hA (f - f'),
    Lp.coeFn_sub (L f) (L f')] with t hout hf hf' hdiff hfield
  rw [hout, Pi.sub_apply, hf, hf', hdiff, map_sub L, hfield, Pi.sub_apply,
    map_sub J, map_sub]

omit [CompleteSpace W] in
private theorem timeResponse_norm_le
    (L : X →L[ℝ] timeL2 Z T) (J : Z →L[ℝ] Y)
    (C : ℝ≥0) (hC : ∀ f, ∀ᵐ t ∂timeMeasure T, ‖J (L f t)‖ ≤ (C : ℝ) * ‖f‖)
    (A : ℝ → Y →L[ℝ] W) (hA : MemLp A 2 (timeMeasure T)) (f : X) :
    ‖timeResponse L J C hC A hA f‖ ≤ (C : ℝ) * ‖hA.toLp A‖ * ‖f‖ := by
  apply (timeOpL2_norm_le A hA (fun t => J (L f t))
    (J.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (L f)))
    (C * ‖f‖₊) (hC f)).trans_eq
  simp only [NNReal.coe_mul, coe_nnnorm]
  ring

private theorem exists_fixed_timeResponse
    (L : timeL2 W T →L[ℝ] timeL2 Z T) (J : Z →L[ℝ] Y)
    (B C : ℝ≥0) (hL : ‖L‖ ≤ B)
    (hC : ∀ f, ∀ᵐ t ∂timeMeasure T, ‖J (L f t)‖ ≤ (C : ℝ) * ‖f‖)
    (A2 : ℝ → Z →L[ℝ] W) (hA2 : AEStronglyMeasurable A2 (timeMeasure T))
    (C2 : ℝ≥0) (hC2 : ∀ᵐ t ∂timeMeasure T, ‖A2 t‖ ≤ C2)
    (A1 : ℝ → Y →L[ℝ] W) (hA1 : MemLp A1 2 (timeMeasure T))
    (f0 : timeL2 W T)
    (hsmall : (C2 : ℝ) * B + C * ‖hA1.toLp A1‖ < 1) :
    ∃! f : timeL2 W T,
      f = timeOp A2 hA2 C2 hC2 (L f) + timeResponse L J C hC A1 hA1 f + f0 := by
  let P := (timeOp A2 hA2 C2 hC2).comp L
  let R := timeResponse L J C hC A1 hA1
  have hP : ‖P‖ ≤ (C2 : ℝ) * B :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (timeOp_norm_le A2 hA2 C2 hC2) hL (norm_nonneg _) C2.coe_nonneg)
  have hR (f f' : timeL2 W T) :
      dist (R f) (R f') ≤ ((C : ℝ) * ‖hA1.toLp A1‖) * dist f f' := by
    simp only [R, dist_eq_norm, timeResponse_sub]
    exact timeResponse_norm_le L J C hC A1 hA1 (f - f')
  let K : ℝ≥0 := ⟨(C2 : ℝ) * B + C * ‖hA1.toLp A1‖, by positivity⟩
  let G : timeL2 W T → timeL2 W T := fun f => P f + R f + f0
  have hcontr : ContractingWith K G := by
    refine ⟨hsmall, LipschitzWith.of_dist_le_mul (fun f f' => ?_)⟩
    change dist (P f + R f + f0) (P f' + R f' + f0) ≤
      ((C2 : ℝ) * B + C * ‖hA1.toLp A1‖) * dist f f'
    rw [dist_add_right, add_mul]
    apply (dist_add_add_le _ _ _ _).trans
    exact add_le_add ((P.dist_le_opNorm f f').trans
      (mul_le_mul_of_nonneg_right hP dist_nonneg)) (hR f f')
  refine ⟨ContractingWith.fixedPoint G hcontr,
    (ContractingWith.fixedPoint_isFixedPt hcontr).symm, ?_⟩
  intro f hf
  exact hcontr.fixedPoint_unique hf.symm


end FixedPoint


theorem exists_unique_lift_of_affine_equation
    {T a b : ℝ} (_hT : 0 < T) (hab : a ≤ b) (S : ParabolicScale T)
    (B Cresp : ℝ≥0)
    (hB : ∀ c, ‖S.D c‖ ≤ (B : ℝ))
    (hresp : ∀ (c : ℝ) (f : timeL2 (S.X c) T),
      ∀ᵐ t ∂(timeMeasure T),
        ‖S.J (by linarith : c + 1 ≤ c + 2) (S.D c f t)‖ ≤ (Cresp : ℝ) * ‖f‖)
    (A2 : ∀ c, ℝ → S.X (c + 2) →L[ℝ] S.X c)
    (hA2 : ∀ c, AEStronglyMeasurable (A2 c) (timeMeasure T))
    (C2 : ℝ≥0) (hC2 : ∀ c, ∀ᵐ t ∂(timeMeasure T), ‖A2 c t‖ ≤ (C2 : ℝ))
    (A1 : ∀ c, ℝ → S.X (c + 1) →L[ℝ] S.X c)
    (hA1 : ∀ c, MemLp (A1 c) 2 (timeMeasure T))
    (f0 : ∀ c, timeL2 (S.X c) T)
    (hA2compat : ∀ᵐ t ∂(timeMeasure T), ∀ x,
      S.J hab (A2 b t x) =
        A2 a t (S.J (by linarith : a + 2 ≤ b + 2) x))
    (hA1compat : ∀ᵐ t ∂(timeMeasure T), ∀ x,
      S.J hab (A1 b t x) =
        A1 a t (S.J (by linarith : a + 1 ≤ b + 1) x))
    (hf0 : f0 a = (S.J hab).compLpL 2 (timeMeasure T) (f0 b))
    (hsmall : ∀ c,
      (C2 : ℝ) * (B : ℝ) + (Cresp : ℝ) * ‖(hA1 c).toLp (A1 c)‖ < 1)
    (uL : timeL2 (S.X a) T)
    (huL : uL = timeOp (A2 a) (hA2 a) C2 (hC2 a) (S.D a uL) +
      timeResponse (S.D a) (S.J (by linarith : a + 1 ≤ a + 2)) Cresp (hresp a)
        (A1 a) (hA1 a) uL + f0 a) :
    ∃! uH : timeL2 (S.X b) T,
      (∀ᵐ t ∂(timeMeasure T),
        uH t = A2 b t (S.D b uH t) +
          A1 b t (S.J (by linarith : b + 1 ≤ b + 2) (S.D b uH t)) + f0 b t) ∧
      (S.J hab).compLpL 2 (timeMeasure T) uH = uL := by
  let Ja : S.X (a + 2) →L[ℝ] S.X (a + 1) := S.J (by linarith : a + 1 ≤ a + 2)
  let Jb : S.X (b + 2) →L[ℝ] S.X (b + 1) := S.J (by linarith : b + 1 ≤ b + 2)
  let Pa : timeL2 (S.X a) T → timeL2 (S.X a) T :=
    fun u => timeOp (A2 a) (hA2 a) C2 (hC2 a) (S.D a u)
  let Pb : timeL2 (S.X b) T → timeL2 (S.X b) T :=
    fun u => timeOp (A2 b) (hA2 b) C2 (hC2 b) (S.D b u)
  let Ra : timeL2 (S.X a) T → timeL2 (S.X a) T :=
    timeResponse (S.D a) Ja Cresp (hresp a) (A1 a) (hA1 a)
  let Rb : timeL2 (S.X b) T → timeL2 (S.X b) T :=
    timeResponse (S.D b) Jb Cresp (hresp b) (A1 b) (hA1 b)
  have hlowEq : uL = Pa uL + Ra uL + f0 a := huL
  obtain ⟨uL', huL', huniqL⟩ :=
    exists_fixed_timeResponse (S.D a) Ja B Cresp (hB a) (hresp a)
      (A2 a) (hA2 a) C2 (hC2 a) (A1 a) (hA1 a) (f0 a) (hsmall a)
  have huL'eq : uL' = uL := (huniqL uL hlowEq).symm
  obtain ⟨uH, huH, huniqH⟩ :=
    exists_fixed_timeResponse (S.D b) Jb B Cresp (hB b) (hresp b)
      (A2 b) (hA2 b) C2 (hC2 b) (A1 b) (hA1 b) (f0 b) (hsmall b)
  have hDae : ∀ᵐ t ∂(timeMeasure T),
      S.J (by linarith : a + 2 ≤ b + 2) ((S.D b uH) t) =
        (S.D a ((S.J hab).compLpL 2 (timeMeasure T) uH)) t := by
    have h := (S.J (by linarith : a + 2 ≤ b + 2)).coeFn_compLpL
      (p := 2) (μ := timeMeasure T) (S.D b uH)
    have hd := S.D_compat hab uH
    rw [hd] at h
    exact h.symm
  have hf0ae : ∀ᵐ t ∂(timeMeasure T),
      f0 a t = S.J hab (f0 b t) := by
    have h := (S.J hab).coeFn_compLpL (p := 2) (μ := timeMeasure T) (f0 b)
    rw [← hf0] at h
    exact h
  have hpoint_ae (c : ℝ) (u : timeL2 (S.X c) T) :
      timeOp (A2 c) (hA2 c) C2 (hC2 c) (S.D c u) +
        timeResponse (S.D c) (S.J (by linarith : c + 1 ≤ c + 2)) Cresp (hresp c)
          (A1 c) (hA1 c) u + f0 c =ᵐ[timeMeasure T]
        fun t => A2 c t (S.D c u t) +
          A1 c t (S.J (by linarith : c + 1 ≤ c + 2) (S.D c u t)) + f0 c t := by
    filter_upwards [timeOp_apply_ae (A2 c) (hA2 c) C2 (hC2 c) (S.D c u),
      timeResponse_ae (S.D c) (S.J (by linarith : c + 1 ≤ c + 2)) Cresp (hresp c)
        (A1 c) (hA1 c) u,
      Lp.coeFn_add (timeOp (A2 c) (hA2 c) C2 (hC2 c) (S.D c u))
        (timeResponse (S.D c) (S.J (by linarith : c + 1 ≤ c + 2)) Cresp (hresp c)
          (A1 c) (hA1 c) u),
      Lp.coeFn_add (timeOp (A2 c) (hA2 c) C2 (hC2 c) (S.D c u) +
        timeResponse (S.D c) (S.J (by linarith : c + 1 ≤ c + 2)) Cresp (hresp c)
          (A1 c) (hA1 c) u) (f0 c)] with t hP hR hadd1 hadd2
    rw [hadd2, Pi.add_apply, hadd1, Pi.add_apply, hP, hR]
  have huH_ae : uH =ᵐ[timeMeasure T]
      fun t => A2 b t (S.D b uH t) +
        A1 b t (S.J (by linarith : b + 1 ≤ b + 2) (S.D b uH t)) + f0 b t :=
    (Filter.EventuallyEq.of_eq
      (congrArg (fun x : timeL2 (S.X b) T => (x : ℝ → S.X b)) huH)).trans
      (hpoint_ae b uH)
  have huH_ae : uH =ᵐ[timeMeasure T]
      fun t => A2 b t (S.D b uH t) +
        A1 b t (S.J (by linarith : b + 1 ≤ b + 2) (S.D b uH t)) + f0 b t :=
    (Filter.EventuallyEq.of_eq
      (congrArg (fun x : timeL2 (S.X b) T => (x : ℝ → S.X b)) huH)).trans
      (hpoint_ae b uH)
  refine ⟨uH, ⟨huH_ae, ?_⟩, ?_⟩
  · have hproj : (S.J hab).compLpL 2 (timeMeasure T) uH =
        Pa ((S.J hab).compLpL 2 (timeMeasure T) uH) +
          Ra ((S.J hab).compLpL 2 (timeMeasure T) uH) + f0 a := by
      apply Lp.ext
      filter_upwards [huH_ae,
        (S.J hab).coeFn_compLpL (p := 2) (μ := timeMeasure T) uH,
        timeOp_apply_ae (A2 a) (hA2 a) C2 (hC2 a)
          (S.D a ((S.J hab).compLpL 2 (timeMeasure T) uH)),
        timeResponse_ae (S.D a) Ja Cresp (hresp a) (A1 a) (hA1 a)
          ((S.J hab).compLpL 2 (timeMeasure T) uH),
        Lp.coeFn_add (Pa ((S.J hab).compLpL 2 (timeMeasure T) uH))
          (Ra ((S.J hab).compLpL 2 (timeMeasure T) uH)),
        Lp.coeFn_add (Pa ((S.J hab).compLpL 2 (timeMeasure T) uH) +
          Ra ((S.J hab).compLpL 2 (timeMeasure T) uH)) (f0 a),
        hDae, hA2compat, hA1compat, hf0ae]
        with t hh hJ hP hR hadd1 hadd2 hD hA2c hA1c hf0t
      rw [hJ, hadd2, Pi.add_apply, hadd1, Pi.add_apply, hP, hR, hh]
      rw [map_add, map_add, hA2c ((S.D b uH) t), hf0t]
      have hcomp1 :
          S.J (by linarith : a + 1 ≤ b + 1)
              (S.J (by linarith : b + 1 ≤ b + 2) ((S.D b uH) t)) =
            S.J (by linarith : a + 1 ≤ b + 2) ((S.D b uH) t) := by
        rw [← ContinuousLinearMap.comp_apply,
          S.J_comp (by linarith : a + 1 ≤ b + 1) (by linarith : b + 1 ≤ b + 2)]
      have hcomp2 :
          S.J (by linarith : a + 1 ≤ a + 2)
              (S.J (by linarith : a + 2 ≤ b + 2) ((S.D b uH) t)) =
            S.J (by linarith : a + 1 ≤ b + 2) ((S.D b uH) t) := by
        rw [← ContinuousLinearMap.comp_apply,
          S.J_comp (by linarith : a + 1 ≤ a + 2) (by linarith : a + 2 ≤ b + 2)]
      have hJeq :
          S.J (by linarith : a + 1 ≤ b + 1)
              (S.J (by linarith : b + 1 ≤ b + 2) ((S.D b uH) t)) =
            S.J (by linarith : a + 1 ≤ a + 2)
              ((S.D a ((S.J hab).compLpL 2 (timeMeasure T) uH)) t) :=
        hcomp1.trans (hcomp2.symm.trans (by rw [hD]))
      rw [hD, hA1c (Jb ((S.D b uH) t)), hJeq]
    exact (huniqL _ hproj).trans huL'eq
  · intro uH' huH'
    apply huniqH uH'
    apply Lp.ext
    filter_upwards [huH'.1, hpoint_ae b uH'] with t h1 h2
    exact h1.trans h2.symm

end

end DifferentialGeometry.Analysis.Parabolic

namespace DifferentialGeometry.Analysis.Parabolic.ParabolicScale

export DifferentialGeometry.Analysis.Parabolic
  (timeResponse timeResponse_ae timeResponse_sub timeResponse_norm_le exists_fixed_timeResponse)

end DifferentialGeometry.Analysis.Parabolic.ParabolicScale
