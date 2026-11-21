module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

section

open MeasureTheory Set

namespace MeasureTheory

theorem integral_regionBetween_eq_integral_intervalIntegral
    {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure α} [SFinite μ]
    {a b : α → ℝ} {s : Set α} (ha : Measurable a) (hb : Measurable b)
    (hs : MeasurableSet s) (hab : ∀ x ∈ s, a x ≤ b x)
    {F : α × ℝ → V} (hF : IntegrableOn F (regionBetween a b s) (μ.prod volume)) :
    (∫ p in regionBetween a b s, F p ∂μ.prod volume) =
      ∫ x in s, (∫ y in a x..b x, F (x, y)) ∂μ := by
  have hset := measurableSet_regionBetween ha hb hs
  rw [← integral_indicator hset, integral_prod _ ((integrable_indicator_iff hset).mpr hF),
    ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]
    have heq : (fun y => (regionBetween a b s).indicator F (x, y)) =
        (Ioo (a x) (b x)).indicator (fun y => F (x, y)) := by
      funext y
      by_cases hy : y ∈ Ioo (a x) (b x)
      · rw [Set.indicator_of_mem (show (x, y) ∈ regionBetween a b s from ⟨hx, hy⟩),
          Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem (show (x, y) ∉ regionBetween a b s from fun h => hy h.2),
          Set.indicator_of_notMem hy]
    rw [heq, integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
      intervalIntegral.integral_of_le (hab x hx)]
  · rw [Set.indicator_of_notMem hx]
    have heq : (fun y => (regionBetween a b s).indicator F (x, y)) = fun _ => 0 := by
      funext y
      apply Set.indicator_of_notMem
      exact fun hy => hx hy.1
    rw [heq, integral_zero]

end MeasureTheory

end

noncomputable section

open MeasureTheory Set Filter
open scoped Topology NNReal

namespace LipschitzWith

private theorem lineDeriv_prod_smul_eq_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℝ × E → ℝ) (x : ℝ) (v : E) (t : ℝ) :
    lineDeriv ℝ h (x, t • v) (0, v) =
      deriv (fun s : ℝ => h (x, s • v)) t := by
  have hfun : (fun s : ℝ => h ((x, t • v) + s • (0, v))) =
      fun s : ℝ => h (x, (t + s) • v) := by
    funext s
    simp [add_smul]
  simp only [lineDeriv, hfun]
  simpa only [add_zero] using
    (deriv_comp_const_add (f := fun s : ℝ => h (x, s • v)) (a := t) (x := 0))

private theorem lipschitzWith_smul_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    LipschitzWith ‖v‖₊ (fun t : ℝ => t • v) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have h : dist (x • v) (y • v) = dist x y * ‖v‖ := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, dist_eq_norm,
      Real.norm_eq_abs]
  rw [h, coe_nnnorm, mul_comm]

theorem ae_integral_lineDeriv_snd_smul_eq_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ≥0} {f : ℝ × E → ℝ} (hf : LipschitzWith K f) (v : E) :
    ∀ᵐ x : ℝ, ∀ a b : ℝ,
      (∫ t in a..b, lineDeriv ℝ f (x, t • v) (0, v)) =
        f (x, b • v) - f (x, a • v) := by
  filter_upwards [] with x
  intro a b
  let g : ℝ → ℝ := fun t => f (x, t • v)
  have hg : LipschitzWith (K * max 0 ‖v‖₊) g :=
    hf.comp ((LipschitzWith.const x).prodMk (lipschitzWith_smul_const v))
  have hac : AbsolutelyContinuousOnInterval g a b :=
    hg.lipschitzOnWith.absolutelyContinuousOnInterval
  rw [← hac.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [] with t _
  exact lineDeriv_prod_smul_eq_deriv f x v t

theorem ae_integral_fderiv_snd_eq_sub
    {K : ℝ≥0} {f : ℝ × ℝ → ℝ} (hf : LipschitzWith K f) :
    ∀ᵐ x : ℝ, ∀ a b : ℝ,
      (∫ y in a..b, fderiv ℝ f (x, y) (0, 1)) = f (x, b) - f (x, a) := by
  have hd : ∀ᵐ x : ℝ, ∀ᵐ y : ℝ, DifferentiableAt ℝ f (x, y) :=
    Measure.ae_ae_of_ae_prod hf.ae_differentiableAt
  filter_upwards [ae_integral_lineDeriv_snd_smul_eq_sub (E := ℝ) hf (1 : ℝ), hd]
    with x hx hxd
  intro a b
  calc
    (∫ y in a..b, fderiv ℝ f (x, y) (0, 1)) =
        ∫ y in a..b, lineDeriv ℝ f (x, y) (0, 1) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hxd] with y hy _
      exact (hy.lineDeriv_eq_fderiv (v := (0, 1))).symm
    _ = f (x, b) - f (x, a) := by
      simpa using hx a b

private theorem ae_integral_lineDeriv_mul_add_smul_eq_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L : ℝ≥0} {f g : ℝ × E → ℝ}
    (hf : LipschitzWith K f) (hg : LipschitzWith L g) (v : E) :
    ∀ᵐ x : ℝ, ∀ a b : ℝ,
      (∫ t in a..b,
        lineDeriv ℝ f (x, t • v) (0, v) * g (x, t • v) +
          f (x, t • v) * lineDeriv ℝ g (x, t • v) (0, v)) =
        f (x, b • v) * g (x, b • v) -
          f (x, a • v) * g (x, a • v) := by
  filter_upwards [] with x
  intro a b
  let F : ℝ → ℝ := fun t => f (x, t • v)
  let G : ℝ → ℝ := fun t => g (x, t • v)
  have hF : LipschitzWith (K * max 0 ‖v‖₊) F :=
    hf.comp ((LipschitzWith.const x).prodMk (lipschitzWith_smul_const v))
  have hG : LipschitzWith (L * max 0 ‖v‖₊) G :=
    hg.comp ((LipschitzWith.const x).prodMk (lipschitzWith_smul_const v))
  have hacF : AbsolutelyContinuousOnInterval F a b :=
    hF.lipschitzOnWith.absolutelyContinuousOnInterval
  have hacG : AbsolutelyContinuousOnInterval G a b :=
    hG.lipschitzOnWith.absolutelyContinuousOnInterval
  rw [← hacF.integral_deriv_mul_eq_sub hacG]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [] with t _
  rw [lineDeriv_prod_smul_eq_deriv f x v t,
    lineDeriv_prod_smul_eq_deriv g x v t]

theorem ae_integral_mul_fderiv_snd_add_eq_boundary
    {K L : ℝ≥0} {f g : ℝ × ℝ → ℝ} (hf : LipschitzWith K f) (hg : LipschitzWith L g) :
    ∀ᵐ x : ℝ, ∀ a b : ℝ,
      (∫ y in a..b, fderiv ℝ f (x, y) (0, 1) * g (x, y) +
        f (x, y) * fderiv ℝ g (x, y) (0, 1)) =
          f (x, b) * g (x, b) - f (x, a) * g (x, a) := by
  have hdf : ∀ᵐ x : ℝ, ∀ᵐ y : ℝ, DifferentiableAt ℝ f (x, y) :=
    Measure.ae_ae_of_ae_prod hf.ae_differentiableAt
  have hdg : ∀ᵐ x : ℝ, ∀ᵐ y : ℝ, DifferentiableAt ℝ g (x, y) :=
    Measure.ae_ae_of_ae_prod hg.ae_differentiableAt
  filter_upwards [ae_integral_lineDeriv_mul_add_smul_eq_sub hf hg (1 : ℝ), hdf, hdg]
    with x hx hxf hxg
  intro a b
  calc
    (∫ y in a..b, fderiv ℝ f (x, y) (0, 1) * g (x, y) +
        f (x, y) * fderiv ℝ g (x, y) (0, 1)) =
        ∫ y in a..b, lineDeriv ℝ f (x, y) (0, 1) * g (x, y) +
          f (x, y) * lineDeriv ℝ g (x, y) (0, 1) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hxf, hxg] with y hyf hyg _
      rw [← hyf.lineDeriv_eq_fderiv (v := (0, 1)),
        ← hyg.lineDeriv_eq_fderiv (v := (0, 1))]
    _ = f (x, b) * g (x, b) - f (x, a) * g (x, a) := by
      simpa using hx a b

theorem integral_chord_fderiv_snd_eq_boundary
    {K : ℝ≥0} {f : ℝ × ℝ → ℝ} (hf : LipschitzWith K f)
    (a b : ℝ → ℝ) (s : Set ℝ) :
    (∫ x in s, ∫ y in a x..b x, fderiv ℝ f (x, y) (0, 1)) =
      ∫ x in s, f (x, b x) - f (x, a x) := by
  apply integral_congr_ae
  filter_upwards [ae_mono Measure.restrict_le_self (LipschitzWith.ae_integral_fderiv_snd_eq_sub hf)] with x hx
  exact hx (a x) (b x)

end LipschitzWith

end

noncomputable section

open MeasureTheory Set Filter
open scoped Topology NNReal

namespace LipschitzWith

theorem integral_mul_fderiv_snd_add_regionBetween
    {K L : ℝ≥0} {f g : ℝ × ℝ → ℝ} (hf : LipschitzWith K f) (hg : LipschitzWith L g)
    {a b : ℝ → ℝ} {s : Set ℝ} (ha : Measurable a) (hb : Measurable b)
    (hs : MeasurableSet s) (hab : ∀ x ∈ s, a x ≤ b x)
    (hi : IntegrableOn (fun p => fderiv ℝ f p (0, 1) * g p +
      f p * fderiv ℝ g p (0, 1)) (regionBetween a b s)) :
    (∫ p in regionBetween a b s, fderiv ℝ f p (0, 1) * g p +
      f p * fderiv ℝ g p (0, 1)) =
      ∫ x in s, f (x, b x) * g (x, b x) - f (x, a x) * g (x, a x) := by
  rw [Measure.volume_eq_prod,
    integral_regionBetween_eq_integral_intervalIntegral ha hb hs hab hi]
  apply integral_congr_ae
  filter_upwards [ae_mono Measure.restrict_le_self
    (LipschitzWith.ae_integral_mul_fderiv_snd_add_eq_boundary hf hg)] with x hx
  exact hx (a x) (b x)

private theorem integrableOn_fderiv_snd_square
    {K : ℝ≥0} {f : ℝ × ℝ → ℝ} (hf : LipschitzWith K f) :
    IntegrableOn (fun p => fderiv ℝ f p (0, 1))
      (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  apply (integrableOn_const (C := (K : ℝ))
    (isCompact_Icc.prod isCompact_Icc).measure_ne_top).mono'
      (measurable_fderiv_apply_const ℝ f (0, 1)).aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  have h := (fderiv ℝ f p).le_opNorm (0, 1)
  have hn : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp
  rw [hn, mul_one] at h
  exact h.trans (norm_fderiv_le_of_lipschitz ℝ hf)

private theorem regionBetween_sqrt_eq_unit_disk :
    regionBetween (fun x : ℝ => -Real.sqrt (1 - x ^ 2))
      (fun x : ℝ => Real.sqrt (1 - x ^ 2)) (Ioo (-1 : ℝ) 1) =
        {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} := by
  ext p
  change (-1 < p.1 ∧ p.1 < 1) ∧
    (-Real.sqrt (1 - p.1 ^ 2) < p.2 ∧ p.2 < Real.sqrt (1 - p.1 ^ 2)) ↔
      p.1 ^ 2 + p.2 ^ 2 < 1
  constructor
  · intro hp
    have hx : 0 ≤ 1 - p.1 ^ 2 := by nlinarith [hp.1.1, hp.1.2]
    have hsq := Real.sq_sqrt hx
    have hy : p.2 ^ 2 < (Real.sqrt (1 - p.1 ^ 2)) ^ 2 := by
      nlinarith [hp.2.1, hp.2.2]
    nlinarith
  · intro hp
    have hx : 0 < 1 - p.1 ^ 2 := by nlinarith [sq_nonneg p.2]
    have hsqrt := Real.sqrt_nonneg (1 - p.1 ^ 2)
    have hsq := Real.sq_sqrt hx.le
    exact ⟨⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩,
      ⟨by nlinarith, by nlinarith⟩⟩

theorem integral_mul_fderiv_snd_add_unit_disk
    {K L : ℝ≥0} {f g : ℝ × ℝ → ℝ} (hf : LipschitzWith K f) (hg : LipschitzWith L g) :
    (∫ p in {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1},
      fderiv ℝ f p (0, 1) * g p + f p * fderiv ℝ g p (0, 1)) =
      ∫ x in Ioo (-1 : ℝ) 1,
        f (x, Real.sqrt (1 - x ^ 2)) * g (x, Real.sqrt (1 - x ^ 2)) -
        f (x, -Real.sqrt (1 - x ^ 2)) * g (x, -Real.sqrt (1 - x ^ 2)) := by
  rw [← regionBetween_sqrt_eq_unit_disk]
  have hsub : regionBetween (fun x : ℝ => -Real.sqrt (1 - x ^ 2))
        (fun x : ℝ => Real.sqrt (1 - x ^ 2)) (Ioo (-1 : ℝ) 1) ⊆
      Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    intro p hp
    have hroot : Real.sqrt (1 - p.1 ^ 2) ≤ 1 := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by norm_num, by nlinarith [sq_nonneg p.1]⟩
    exact ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  apply LipschitzWith.integral_mul_fderiv_snd_add_regionBetween hf hg
    (by fun_prop) (by fun_prop) measurableSet_Ioo
    (fun x _ => by linarith [Real.sqrt_nonneg (1 - x ^ 2)])
  have hfi := (integrableOn_fderiv_snd_square hf).mul_continuousOn
    hg.continuous.continuousOn (isCompact_Icc.prod isCompact_Icc)
  have hgi := (integrableOn_fderiv_snd_square hg).mul_continuousOn
    hf.continuous.continuousOn (isCompact_Icc.prod isCompact_Icc)
  apply (hfi.add (hgi.congr_fun (fun p _ => mul_comm _ _)
    (measurableSet_Icc.prod measurableSet_Icc))).mono_set hsub

end LipschitzWith

end
