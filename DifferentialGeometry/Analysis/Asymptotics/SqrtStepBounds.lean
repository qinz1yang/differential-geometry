module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Set

open scoped ENNReal

namespace DifferentialGeometry.Analysis

theorem le_add_of_local_sqrt_step_bound
    {d : ℝ → ℝ≥0∞} {T K : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    (hstep : ∀ a b : ℝ, -T < a → a ≤ b → b ≤ 0 →
      b + T ≤ 4 * (a + T) →
      d a ≤ d b + ENNReal.ofReal
        (24 * Real.sqrt K * (Real.sqrt (b + T) - Real.sqrt (a + T))))
    {t : ℝ} (ht : t ∈ Ioc (-T) 0) (hfin : d 0 ≠ ⊤) :
    d t ≤ d 0 + ENNReal.ofReal (24 * Real.sqrt K * Real.sqrt T) := by
  have key : ∀ N : ℕ, ∀ s : ℝ, T / 4 ^ N ≤ s + T → s ≤ 0 →
      d s ≠ ⊤ ∧
        d s ≤ d 0 + ENNReal.ofReal
          (24 * Real.sqrt K * (Real.sqrt T - Real.sqrt (s + T))) := by
    intro N
    induction N with
    | zero =>
      intro s hs hs0
      have hs' : s = 0 := by
        have : T ≤ s + T := by simpa using hs
        linarith
      subst hs'
      refine ⟨hfin, ?_⟩
      simp
    | succ N ih =>
      intro s hs hs0
      have h4N : (0 : ℝ) < 4 ^ N := by positivity
      by_cases hcase : T / 4 ^ N ≤ s + T
      · exact ih s hcase hs0
      · replace hcase := not_le.mp hcase
        set b : ℝ := -T + T / 4 ^ N with hbdef
        have hbT : b + T = T / 4 ^ N := by rw [hbdef]; ring
        have hb0 : b ≤ 0 := by
          have : T / 4 ^ N ≤ T := div_le_self hT.le (one_le_pow₀ (by norm_num))
          linarith
        have hsb : s ≤ b := by linarith
        have hpos : 0 < T / 4 ^ (N + 1) := by positivity
        have hsT : -T < s := by linarith
        have h4 : b + T ≤ 4 * (s + T) := by
          have : T / 4 ^ N = 4 * (T / 4 ^ (N + 1)) := by
            rw [pow_succ]; field_simp
          linarith
        obtain ⟨hfb, hdb⟩ := ih b (by rw [hbT]) hb0
        have hds := hstep s b hsT hsb hb0 h4
        have hfsum : d b + ENNReal.ofReal
            (24 * Real.sqrt K * (Real.sqrt (b + T) - Real.sqrt (s + T))) ≠ ⊤ := by
          exact ENNReal.add_ne_top.mpr ⟨hfb, ENNReal.ofReal_ne_top⟩
        refine ⟨ne_top_of_le_ne_top hfsum hds, ?_⟩
        have hm1 : 0 ≤ 24 * Real.sqrt K * (Real.sqrt T - Real.sqrt (b + T)) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith)))
        have hm2 : 0 ≤ 24 * Real.sqrt K * (Real.sqrt (b + T) - Real.sqrt (s + T)) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith)))
        calc d s
            ≤ d b + ENNReal.ofReal
                (24 * Real.sqrt K * (Real.sqrt (b + T) - Real.sqrt (s + T))) := hds
          _ ≤ d 0 + ENNReal.ofReal
                (24 * Real.sqrt K * (Real.sqrt T - Real.sqrt (b + T))) +
                ENNReal.ofReal
                  (24 * Real.sqrt K * (Real.sqrt (b + T) - Real.sqrt (s + T))) :=
              add_le_add hdb le_rfl
          _ = d 0 + ENNReal.ofReal
                (24 * Real.sqrt K * (Real.sqrt T - Real.sqrt (s + T))) := by
              rw [add_assoc, ← ENNReal.ofReal_add hm1 hm2]
              congr 2
              ring
  have htT : 0 < t + T := by linarith [ht.1]
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (T / (t + T)) (by norm_num : (1 : ℝ) < 4)
  have hN' : T / 4 ^ N ≤ t + T := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ htT] at hN
    linarith
  obtain ⟨_, hd⟩ := key N t hN' ht.2
  refine hd.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  have hfac : 0 ≤ 24 * Real.sqrt K := by
    rcases le_iff_eq_or_lt.mp hK with hzero | hpos
    · rw [← hzero]
      exact mul_nonneg (by norm_num) (Real.sqrt_nonneg 0)
    · exact le_of_lt (mul_pos (by norm_num) (Real.sqrt_pos.mpr hpos))
  have hnon : 0 ≤ 24 * Real.sqrt K * Real.sqrt (t + T) :=
    mul_nonneg hfac (Real.sqrt_nonneg _)
  nlinarith

end DifferentialGeometry.Analysis
