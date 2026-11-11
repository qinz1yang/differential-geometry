module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Geometry.Neck.PinchingDatum

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.RicciFlow

namespace Perelman

theorem tendsto_const_div_atTop (c : Real) :
    Tendsto (fun s : Real => c / s) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_id

private noncomputable def pinchingTailSlope (psi : Real → Real) (s : Real) : Real :=
  sSup ((fun v : Real => psi v / v) '' Set.Ici (max s 1))

private theorem exists_quotient_lt_one {psi : Real → Real}
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) :
    ∃ N : Real, 1 ≤ N ∧ ∀ v : Real, N ≤ v → psi v / v < 1 := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 one_pos
  refine ⟨max N 1, le_max_right _ _, ?_⟩
  intro v hv
  have h := hN v (le_trans (le_max_left N 1) hv)
  rw [Real.dist_eq, sub_zero] at h
  exact lt_of_abs_lt h

private theorem bddAbove_pinchingQuotient {psi : Real → Real} (hmono : Monotone psi)
    (hnonneg : ∀ s : Real, 0 ≤ psi s)
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) (s : Real) :
    BddAbove ((fun v : Real => psi v / v) '' Set.Ici (max s 1)) := by
  obtain ⟨N, hN1, hN⟩ := exists_quotient_lt_one hlim
  refine ⟨max 1 (psi N), ?_⟩
  rintro y ⟨v, hv, rfl⟩
  have hv1 : (1 : Real) ≤ v := le_trans (le_max_right s 1) hv
  rcases le_total N v with h | h
  · exact le_trans (le_of_lt (hN v h)) (le_max_left _ _)
  · have h1 : psi v / v ≤ psi v := div_le_self (hnonneg v) hv1
    exact le_trans (le_trans h1 (hmono h)) (le_max_right _ _)

private theorem nonempty_pinchingQuotient (psi : Real → Real) (s : Real) :
    ((fun v : Real => psi v / v) '' Set.Ici (max s 1)).Nonempty :=
  ⟨psi (max s 1) / max s 1, Set.mem_image_of_mem _ (le_refl (max s 1))⟩

private theorem quotient_le_pinchingTailSlope {psi : Real → Real} (hmono : Monotone psi)
    (hnonneg : ∀ s : Real, 0 ≤ psi s)
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) {s v : Real}
    (hv : max s 1 ≤ v) :
    psi v / v ≤ pinchingTailSlope psi s :=
  le_csSup (bddAbove_pinchingQuotient hmono hnonneg hlim s) ⟨v, hv, rfl⟩

private theorem pinchingTailSlope_nonneg {psi : Real → Real} (hmono : Monotone psi)
    (hnonneg : ∀ s : Real, 0 ≤ psi s)
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) (s : Real) :
    0 ≤ pinchingTailSlope psi s := by
  have h := quotient_le_pinchingTailSlope hmono hnonneg hlim (s := s) (le_refl (max s 1))
  have h0 : 0 ≤ psi (max s 1) / max s 1 :=
    div_nonneg (hnonneg _) (le_trans zero_le_one (le_max_right s 1))
  linarith

private theorem pinchingTailSlope_antitone {psi : Real → Real} (hmono : Monotone psi)
    (hnonneg : ∀ s : Real, 0 ≤ psi s)
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) :
    Antitone (pinchingTailSlope psi) := by
  intro a b hab
  refine csSup_le_csSup (bddAbove_pinchingQuotient hmono hnonneg hlim a)
    (nonempty_pinchingQuotient psi b) ?_
  exact Set.image_mono (Set.Ici_subset_Ici.mpr (max_le_max hab (le_refl 1)))

private theorem pinchingTailSlope_tendsto {psi : Real → Real} (hmono : Monotone psi)
    (hnonneg : ∀ s : Real, 0 ≤ psi s)
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) :
    Tendsto (pinchingTailSlope psi) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro eps heps
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (eps / 2) (by positivity)
  refine ⟨max N 1, ?_⟩
  intro s hs
  have hub : pinchingTailSlope psi s ≤ eps / 2 := by
    refine csSup_le (nonempty_pinchingQuotient psi s) ?_
    rintro y ⟨v, hv, rfl⟩
    have hNs : N ≤ s := le_trans (le_max_left N 1) hs
    have hsv : s ≤ v := le_trans (le_max_left s 1) hv
    have h := hN v (le_trans hNs hsv)
    rw [Real.dist_eq, sub_zero] at h
    exact le_of_lt (lt_of_abs_lt h)
  have hlb := pinchingTailSlope_nonneg hmono hnonneg hlim s
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hlb]
  linarith

private noncomputable def pinchingEnvelope (psi : Real → Real) (s : Real) : Real :=
  max s 1 * pinchingTailSlope psi s + 1

private theorem one_le_pinchingEnvelope {psi : Real → Real} (hmono : Monotone psi)
    (hnonneg : ∀ s : Real, 0 ≤ psi s)
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) (s : Real) :
    1 ≤ pinchingEnvelope psi s := by
  have h1 : (0 : Real) ≤ max s 1 := le_trans zero_le_one (le_max_right s 1)
  have h2 := pinchingTailSlope_nonneg hmono hnonneg hlim s
  unfold pinchingEnvelope
  nlinarith

private theorem pinchingEnvelope_monotone {psi : Real → Real} (hmono : Monotone psi)
    (hnonneg : ∀ s : Real, 0 ≤ psi s)
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) :
    Monotone (pinchingEnvelope psi) := by
  intro s1 s2 h12
  have ha1 : (1 : Real) ≤ max s1 1 := le_max_right _ _
  have hapos : (0 : Real) < max s1 1 := lt_of_lt_of_le zero_lt_one ha1
  have hb1 : (1 : Real) ≤ max s2 1 := le_max_right _ _
  have hbpos : (0 : Real) < max s2 1 := lt_of_lt_of_le zero_lt_one hb1
  have hab : max s1 1 ≤ max s2 1 := max_le_max h12 (le_refl 1)
  have hT2 := pinchingTailSlope_nonneg hmono hnonneg hlim s2
  have hqb : psi (max s2 1) / max s2 1 ≤ pinchingTailSlope psi s2 :=
    quotient_le_pinchingTailSlope hmono hnonneg hlim (le_refl (max s2 1))
  have hkey : pinchingTailSlope psi s1 ≤
      max s2 1 * pinchingTailSlope psi s2 / max s1 1 := by
    refine csSup_le (nonempty_pinchingQuotient psi s1) ?_
    rintro y ⟨v, hv, rfl⟩
    rw [le_div_iff₀ hapos]
    have hv1 : (1 : Real) ≤ v := le_trans (le_max_right s1 1) hv
    have hvpos : (0 : Real) < v := lt_of_lt_of_le zero_lt_one hv1
    have hq0 : 0 ≤ psi v / v := div_nonneg (hnonneg v) (le_of_lt hvpos)
    have hav : max s1 1 ≤ v := hv
    rcases le_total (max s2 1) v with h | h
    · have hqv : psi v / v ≤ pinchingTailSlope psi s2 :=
        quotient_le_pinchingTailSlope hmono hnonneg hlim h
      nlinarith
    · have hcancel : psi v / v * v = psi v := div_mul_cancel₀ _ (ne_of_gt hvpos)
      have hmono' : psi v ≤ psi (max s2 1) := hmono h
      have hcancel2 : psi (max s2 1) / max s2 1 * max s2 1 = psi (max s2 1) :=
        div_mul_cancel₀ _ (ne_of_gt hbpos)
      nlinarith
  rw [le_div_iff₀ hapos] at hkey
  unfold pinchingEnvelope
  nlinarith

private theorem le_pinchingEnvelope {psi : Real → Real} (hmono : Monotone psi)
    (hnonneg : ∀ s : Real, 0 ≤ psi s)
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) {s : Real} (hs : 0 ≤ s) :
    psi s ≤ pinchingEnvelope psi s := by
  rcases le_total s 1 with h | h
  · have hmax : max s 1 = 1 := max_eq_right h
    have hq : psi 1 / 1 ≤ pinchingTailSlope psi s :=
      quotient_le_pinchingTailSlope hmono hnonneg hlim (by rw [hmax])
    rw [div_one] at hq
    have hps : psi s ≤ psi 1 := hmono h
    unfold pinchingEnvelope
    rw [hmax]
    linarith
  · have hmax : max s 1 = s := max_eq_left h
    have hspos : (0 : Real) < s := lt_of_lt_of_le zero_lt_one h
    have hq : psi s / s ≤ pinchingTailSlope psi s :=
      quotient_le_pinchingTailSlope hmono hnonneg hlim (by rw [hmax])
    have hcancel : psi s / s * s = psi s := div_mul_cancel₀ _ (ne_of_gt hspos)
    unfold pinchingEnvelope
    rw [hmax]
    nlinarith

private theorem pinchingEnvelope_quotient {psi : Real → Real} (hmono : Monotone psi)
    (hnonneg : ∀ s : Real, 0 ≤ psi s)
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) {s1 s2 : Real}
    (hs1 : 0 < s1) (h12 : s1 ≤ s2) :
    pinchingEnvelope psi s2 * s1 ≤ pinchingEnvelope psi s1 * s2 := by
  have hT2 := pinchingTailSlope_nonneg hmono hnonneg hlim s2
  have hTanti := pinchingTailSlope_antitone hmono hnonneg hlim h12
  have hmaxkey : max s2 1 * s1 ≤ max s1 1 * s2 := by
    rcases le_total 1 s1 with h | h
    · rw [max_eq_left h, max_eq_left (le_trans h h12)]
      exact le_of_eq (mul_comm s2 s1)
    · rcases le_total 1 s2 with h2 | h2
      · rw [max_eq_right h, max_eq_left h2]
        nlinarith
      · rw [max_eq_right h, max_eq_right h2]
        nlinarith
  have hs2 : (0 : Real) < s2 := lt_of_lt_of_le hs1 h12
  have ha1 : (1 : Real) ≤ max s1 1 := le_max_right _ _
  have hprod1 : pinchingTailSlope psi s2 * (max s2 1 * s1) ≤
      pinchingTailSlope psi s2 * (max s1 1 * s2) :=
    mul_le_mul_of_nonneg_left hmaxkey hT2
  have hprod2 : pinchingTailSlope psi s2 * (max s1 1 * s2) ≤
      pinchingTailSlope psi s1 * (max s1 1 * s2) := by
    refine mul_le_mul_of_nonneg_right hTanti ?_
    nlinarith
  unfold pinchingEnvelope
  nlinarith

private theorem pinchingEnvelope_quotient_tendsto {psi : Real → Real} (hmono : Monotone psi)
    (hnonneg : ∀ s : Real, 0 ≤ psi s)
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) :
    Tendsto (fun s : Real => pinchingEnvelope psi s / s) atTop (nhds 0) := by
  have h1 : Tendsto (fun s : Real => pinchingTailSlope psi s + 1 / s) atTop (nhds 0) := by
    simpa using (pinchingTailSlope_tendsto hmono hnonneg hlim).add (tendsto_const_div_atTop 1)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : Real)] with s hs
  have hspos : (0 : Real) < s := lt_of_lt_of_le zero_lt_one hs
  unfold pinchingEnvelope
  rw [max_eq_left hs]
  field_simp

private noncomputable def unitAverage (f : Real → Real) (s : Real) : Real :=
  ∫ w in s..(s + 1), f w

private theorem unitAverage_eq_shift (f : Real → Real) (s : Real) :
    unitAverage f s = ∫ w in (0 : Real)..1, f (s + w) := by
  unfold unitAverage
  rw [intervalIntegral.integral_comp_add_left (f := f) s]
  norm_num

private theorem monotone_shift {f : Real → Real} (hf : Monotone f) (s : Real) :
    Monotone (fun w : Real => f (s + w)) := fun a b hab => hf (by linarith)

private theorem intervalIntegrable_shift {f : Real → Real} (hf : Monotone f) (s : Real) :
    IntervalIntegrable (fun w : Real => f (s + w)) MeasureTheory.volume 0 1 :=
  (monotone_shift hf s).intervalIntegrable

private theorem unitAverage_monotone {f : Real → Real} (hf : Monotone f) :
    Monotone (unitAverage f) := by
  intro s1 s2 h12
  rw [unitAverage_eq_shift, unitAverage_eq_shift]
  refine intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_shift hf s1)
    (intervalIntegrable_shift hf s2) ?_
  intro w _
  exact hf (by linarith)

private theorem le_unitAverage {f : Real → Real} (hf : Monotone f) (s : Real) :
    f s ≤ unitAverage f s := by
  rw [unitAverage_eq_shift]
  have h : (∫ _w in (0 : Real)..1, f s) ≤ ∫ w in (0 : Real)..1, f (s + w) := by
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (intervalIntegrable_shift hf s) ?_
    intro w hw
    exact hf (by linarith [hw.1])
  simpa using h

private theorem unitAverage_le {f : Real → Real} (hf : Monotone f) (s : Real) :
    unitAverage f s ≤ f (s + 1) := by
  rw [unitAverage_eq_shift]
  have h : (∫ w in (0 : Real)..1, f (s + w)) ≤ ∫ _w in (0 : Real)..1, f (s + 1) := by
    refine intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_shift hf s)
      intervalIntegrable_const ?_
    intro w hw
    exact hf (by linarith [hw.2])
  simpa using h

private theorem unitAverage_nonneg {f : Real → Real} (hf : ∀ s : Real, 0 ≤ f s) (s : Real) :
    0 ≤ unitAverage f s := by
  unfold unitAverage
  exact intervalIntegral.integral_nonneg (by linarith) (fun u _ => hf u)

private theorem unitAverage_quotient {f : Real → Real} (hf : Monotone f)
    (hf0 : ∀ s : Real, 0 ≤ f s)
    (hq : ∀ s1 s2 : Real, 0 < s1 → s1 ≤ s2 → f s2 * s1 ≤ f s1 * s2)
    {s1 s2 : Real} (hs1 : 0 < s1) (h12 : s1 ≤ s2) :
    unitAverage f s2 * s1 ≤ unitAverage f s1 * s2 := by
  rw [unitAverage_eq_shift, unitAverage_eq_shift, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((intervalIntegrable_shift hf s2).mul_const _)
    ((intervalIntegrable_shift hf s1).mul_const _) ?_
  intro w hw
  have hw0 : (0 : Real) ≤ w := hw.1
  have hbase := hq (s1 + w) (s2 + w) (by linarith) (by linarith)
  have hfnn1 : 0 ≤ f (s1 + w) := hf0 _
  have h1 : f (s2 + w) * (s1 + w) * s1 ≤ f (s1 + w) * (s2 + w) * s1 :=
    mul_le_mul_of_nonneg_right hbase (le_of_lt hs1)
  have h2 : f (s1 + w) * (s1 * w) ≤ f (s1 + w) * (s2 * w) := by
    refine mul_le_mul_of_nonneg_left ?_ hfnn1
    nlinarith
  have hpos : (0 : Real) < s1 + w := by linarith
  nlinarith [h1, h2, hpos]

private theorem unitAverage_quotient_tendsto {f : Real → Real} (hf : Monotone f)
    (hf0 : ∀ s : Real, 0 ≤ f s)
    (hlim : Tendsto (fun s : Real => f s / s) atTop (nhds 0)) :
    Tendsto (fun s : Real => unitAverage f s / s) atTop (nhds 0) := by
  have hshift : Tendsto (fun s : Real => f (s + 1) / (s + 1)) atTop (nhds 0) := by
    have hmap : Tendsto (fun s : Real => s + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_id
    simpa [Function.comp_def] using hlim.comp hmap
  have hratio : Tendsto (fun s : Real => 1 + 1 / s) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop 1)
  have hprod : Tendsto (fun s : Real => f (s + 1) / (s + 1) * (1 + 1 / s)) atTop (nhds 0) := by
    simpa using hshift.mul hratio
  refine squeeze_zero' ?_ ?_ hprod
  · filter_upwards [eventually_gt_atTop (0 : Real)] with s hs
    exact div_nonneg (unitAverage_nonneg hf0 s) (le_of_lt hs)
  · filter_upwards [eventually_gt_atTop (0 : Real)] with s hs
    have hs1 : s + 1 ≠ 0 := by
      have hpos : (0 : Real) < s + 1 := by linarith
      exact ne_of_gt hpos
    have heq : f (s + 1) / (s + 1) * (1 + 1 / s) = f (s + 1) / s := by
      field_simp
    rw [heq, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (unitAverage_le hf s) (le_of_lt (inv_pos.mpr hs))

private theorem unitAverage_eq_sub {f : Real → Real}
    (hf : ∀ a b : Real, IntervalIntegrable f MeasureTheory.volume a b) (s : Real) :
    unitAverage f s = (∫ w in (0 : Real)..(s + 1), f w) - ∫ w in (0 : Real)..s, f w := by
  unfold unitAverage
  rw [eq_sub_iff_add_eq, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (hf 0 s) (hf s (s + 1))

private theorem unitAverage_continuous {f : Real → Real} (hf : Monotone f) :
    Continuous (unitAverage f) := by
  have hprim : Continuous (fun x : Real => ∫ w in (0 : Real)..x, f w) :=
    intervalIntegral.continuous_primitive (fun _ _ => hf.intervalIntegrable) 0
  have heq : unitAverage f =
      fun s : Real => (∫ w in (0 : Real)..(s + 1), f w) - ∫ w in (0 : Real)..s, f w :=
    funext (unitAverage_eq_sub (fun _ _ => hf.intervalIntegrable))
  rw [heq]
  exact (hprim.comp (continuous_id.add continuous_const)).sub hprim

private theorem unitAverage_hasDerivAt {f : Real → Real} (hf : Continuous f) (s : Real) :
    HasDerivAt (unitAverage f) (f (s + 1) - f s) s := by
  have h1 : HasDerivAt (fun x : Real => ∫ w in (0 : Real)..x, f w) (f (s + 1)) (s + 1) :=
    (hf.integral_hasStrictDerivAt 0 (s + 1)).hasDerivAt
  have h3 : HasDerivAt (fun x : Real => ∫ w in (0 : Real)..(x + 1), f w) (f (s + 1)) s :=
    HasDerivAt.comp_add_const s 1 h1
  have h4 : HasDerivAt (fun x : Real => ∫ w in (0 : Real)..x, f w) (f s) s :=
    (hf.integral_hasStrictDerivAt 0 s).hasDerivAt
  have heq : unitAverage f =
      fun x : Real => (∫ w in (0 : Real)..(x + 1), f w) - ∫ w in (0 : Real)..x, f w :=
    funext (unitAverage_eq_sub (fun a b => hf.intervalIntegrable a b))
  rw [heq]
  exact h3.sub h4

private theorem unitAverage_contDiff {f : Real → Real} (hf : Continuous f) :
    ContDiff Real 1 (unitAverage f) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (unitAverage_hasDerivAt hf s).differentiableAt, ?_⟩
  have hderiv : deriv (unitAverage f) = fun s : Real => f (s + 1) - f s :=
    funext fun s => (unitAverage_hasDerivAt hf s).deriv
  rw [hderiv]
  exact (hf.comp (continuous_id.add continuous_const)).sub hf

private theorem exists_admissiblePinchingFunction_ge_of_monotone {psi : Real → Real}
    (hmono : Monotone psi) (hnonneg : ∀ s : Real, 0 ≤ psi s)
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) :
    ∃ Phi : Real → Real, AdmissiblePinchingFunction Phi ∧ ∀ s : Real, 0 ≤ s → psi s ≤ Phi s := by
  have henvMono := pinchingEnvelope_monotone hmono hnonneg hlim
  have henvOne := one_le_pinchingEnvelope hmono hnonneg hlim
  have henvNonneg : ∀ s : Real, 0 ≤ pinchingEnvelope psi s := fun s => by linarith [henvOne s]
  have haMono := unitAverage_monotone henvMono
  have haNonneg : ∀ s : Real, 0 ≤ unitAverage (pinchingEnvelope psi) s :=
    fun s => unitAverage_nonneg henvNonneg s
  have haCont := unitAverage_continuous henvMono
  have haQuot : ∀ s1 s2 : Real, 0 < s1 → s1 ≤ s2 →
      unitAverage (pinchingEnvelope psi) s2 * s1 ≤
        unitAverage (pinchingEnvelope psi) s1 * s2 := by
    intro s1 s2 hs1 h12
    exact unitAverage_quotient henvMono henvNonneg
      (fun a b ha hab => pinchingEnvelope_quotient hmono hnonneg hlim ha hab) hs1 h12
  refine ⟨unitAverage (unitAverage (pinchingEnvelope psi)), ⟨unitAverage_contDiff haCont, ?_, ?_,
    ?_, ?_⟩, ?_⟩
  · intro s
    have h1 : pinchingEnvelope psi s ≤ unitAverage (pinchingEnvelope psi) s :=
      le_unitAverage henvMono s
    have h2 : unitAverage (pinchingEnvelope psi) s ≤
        unitAverage (unitAverage (pinchingEnvelope psi)) s := le_unitAverage haMono s
    have h3 := henvOne s
    linarith
  · exact unitAverage_monotone haMono
  · intro a ha b hb hab
    have ha' : (0 : Real) < a := ha
    have hb' : (0 : Real) < b := hb
    dsimp only
    rw [div_le_div_iff₀ hb' ha']
    exact unitAverage_quotient haMono haNonneg haQuot ha' hab
  · exact unitAverage_quotient_tendsto haMono haNonneg
      (unitAverage_quotient_tendsto henvMono henvNonneg
        (pinchingEnvelope_quotient_tendsto hmono hnonneg hlim))
  · intro s hs
    have h0 := le_pinchingEnvelope hmono hnonneg hlim hs
    have h1 : pinchingEnvelope psi s ≤ unitAverage (pinchingEnvelope psi) s :=
      le_unitAverage henvMono s
    have h2 : unitAverage (pinchingEnvelope psi) s ≤
        unitAverage (unitAverage (pinchingEnvelope psi)) s := le_unitAverage haMono s
    linarith

end Perelman

end DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.Analysis

open Filter Set
open DifferentialGeometry.RicciFlow.Perelman

theorem exists_admissiblePinchingFunction_ge {psi : Real → Real}
    (hmono : MonotoneOn psi (Set.Ici 0)) (hnonneg : ∀ s : Real, 0 ≤ s → 0 ≤ psi s)
    (hlim : Tendsto (fun s : Real => psi s / s) atTop (nhds 0)) :
    ∃ Phi : Real → Real, AdmissiblePinchingFunction Phi ∧ ∀ s : Real, 0 ≤ s → psi s ≤ Phi s := by
  have hchiMono : Monotone (fun s : Real => psi (max s 0)) := by
    intro a b hab
    exact hmono (le_max_right a 0) (le_max_right b 0) (max_le_max hab (le_refl 0))
  have hchiNonneg : ∀ s : Real, 0 ≤ psi (max s 0) := fun s => hnonneg _ (le_max_right s 0)
  have hchiLim : Tendsto (fun s : Real => psi (max s 0) / s) atTop (nhds 0) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : Real)] with s hs
    rw [max_eq_left hs]
  obtain ⟨Phi, hPhi, hge⟩ :=
    exists_admissiblePinchingFunction_ge_of_monotone hchiMono hchiNonneg hchiLim
  refine ⟨Phi, hPhi, ?_⟩
  intro s hs
  have h := hge s hs
  rwa [max_eq_left hs] at h

end DifferentialGeometry.Analysis
