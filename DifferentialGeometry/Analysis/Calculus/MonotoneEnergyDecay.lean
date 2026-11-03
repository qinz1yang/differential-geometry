module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem nonpos_of_monotone_of_energy_decay
    (B N : ℝ → ℝ → ℝ) (G : ℝ → ℝ) (s R : ℝ) (hsR : s < R)
    (hB : ContinuousAt (B R) s) (hG : ContinuousAt G s)
    (hmono : ∀ t S, t < R → R ≤ S → B R t ≤ B S t)
    (hbound : ∀ t S, t < S → 0 ≤ N S t ∧ |B S t| ≤ Real.sqrt (N S t) * G t)
    (hN : ∀ S, ContinuousOn (N S) (Iio S))
    (henergy : ∀ a b, a ≤ b → Tendsto (fun S => ∫ t in a..b, N S t) atTop (𝓝 0)) :
    B R s ≤ 0 := by
  by_contra! hpos
  let c := B R s / 2
  let C := |G s| + 1
  have hc : 0 < c := half_pos hpos
  have hC : 0 < C := by dsimp only [C]; positivity
  have hnear : ∀ᶠ t in 𝓝 s, c < B R t ∧ G t < C ∧ t < R := by
    have hp := hB.eventually (eventually_gt_nhds (half_lt_self hpos))
    have hg := hG.eventually (eventually_lt_nhds
      ((le_abs_self (G s)).trans_lt (lt_add_one _)))
    filter_upwards [hp, hg, eventually_lt_nhds hsR] with t ht htG htR
    exact ⟨ht, htG, htR⟩
  obtain ⟨l, r, hs, hsub⟩ := hnear.exists_Ioo_subset
  let a := (l + s) / 2
  let b := (s + r) / 2
  have hab : a < b := by dsimp only [a, b]; linarith [hs.1, hs.2]
  have hsmall (t : ℝ) (ht : t ∈ Icc a b) : c < B R t ∧ G t < C ∧ t < R := by
    apply hsub
    dsimp only [a, b] at ht
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hbR : b < R := (hsmall b (right_mem_Icc.mpr hab.le)).2.2
  have hlower : ∀ᶠ S in atTop, (b - a) * c ^ 2 ≤ C ^ 2 * ∫ t in a..b, N S t := by
    filter_upwards [eventually_ge_atTop R] with S hS
    have hNS : ContinuousOn (N S) (Icc a b) :=
      (hN S).mono (fun _ ht => ht.2.trans_lt (hbR.trans_le hS))
    have hpoint (t : ℝ) (ht : t ∈ Icc a b) : c ^ 2 ≤ C ^ 2 * N S t := by
      obtain ⟨htc, htG, htR⟩ := hsmall t ht
      obtain ⟨hn, hnB⟩ := hbound t S (htR.trans_le hS)
      have hle : c ≤ Real.sqrt (N S t) * C :=
        (((htc.le.trans (hmono t S htR hS)).trans (le_abs_self _)).trans hnB).trans
          (mul_le_mul_of_nonneg_left htG.le (Real.sqrt_nonneg _))
      calc c ^ 2 ≤ (Real.sqrt (N S t) * C) ^ 2 :=
            (sq_le_sq₀ hc.le (mul_nonneg (Real.sqrt_nonneg _) hC.le)).2 hle
        _ = C ^ 2 * N S t := by rw [mul_pow, Real.sq_sqrt hn]; ring
    have hi := intervalIntegral.integral_mono_on (μ := volume) hab.le intervalIntegrable_const
      ((hNS.intervalIntegrable_of_Icc hab.le).const_mul (C ^ 2)) hpoint
    simpa only [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul] using hi
  have hlim : Tendsto (fun S => C ^ 2 * ∫ t in a..b, N S t) atTop (𝓝 0) := by
    simpa only [mul_zero] using (henergy a b hab.le).const_mul (C ^ 2)
  have hle : (b - a) * c ^ 2 ≤ 0 := ge_of_tendsto hlim hlower
  exact not_le_of_gt (mul_pos (sub_pos.mpr hab) (sq_pos_of_pos hc)) hle

end DifferentialGeometry.Analysis

end
