module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.ENNReal.Basic

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace DifferentialGeometry.Analysis

private theorem floor_div_lt_floor_div_of_two_mul_le {K R R' : ℝ}
    (hR : 0 < R) (hRR : 2 * R ≤ R') (hRK : R' ≤ K) :
    ⌊K / R'⌋₊ < ⌊K / R⌋₊ := by
  have hR2 : (0 : ℝ) < 2 * R := by linarith
  have hR' : (0 : ℝ) < R' := lt_of_lt_of_le hR2 hRR
  have hK : (0 : ℝ) ≤ K := le_trans hR'.le hRK
  have hKR : (2 : ℝ) ≤ K / R := by
    rw [le_div_iff₀ hR]
    linarith
  have hstep : K / R' ≤ K / R / 2 := by
    have h1 : K / R' ≤ K / (2 * R) := div_le_div_of_nonneg_left hK hR2 hRR
    have h2 : K / R / 2 = K / (2 * R) := by
      rw [div_div, mul_comm]
    rw [h2]
    exact h1
  have hhalf : (0 : ℝ) ≤ K / R / 2 := by linarith
  have hfloor1 : ⌊K / R'⌋₊ ≤ ⌊K / R / 2⌋₊ := Nat.floor_le_floor hstep
  have hfloor2 : ⌊K / R / 2⌋₊ + 1 ≤ ⌊K / R⌋₊ := by
    refine Nat.le_floor ?_
    have hle : ((⌊K / R / 2⌋₊ : ℕ) : ℝ) ≤ K / R / 2 := Nat.floor_le hhalf
    push_cast
    linarith
  omega


theorem exists_bad_point_with_good_backward_cylinder
    {S : Type*} [Preorder S] (time : S → ℝ) (P : S → Type*)
    (aSeed T : S) (R : (s : S) → P s → ℝ)
    (Good : (s : S) → P s → Prop)
    (d : (s : S) → aSeed ≤ s → s ≤ T → P s → ℝ≥0∞)
    (L K : ℝ) (hL : 0 < L)
    (hceiling : ∀ s, s ≤ T → ∀ y, ¬ Good s y → R s y ≤ K) :
    ∀ n, ∀ (s : S) (has : aSeed ≤ s) (hsT : s ≤ T) (y : P s),
      ⌊K / R s y⌋₊ = n → ¬ Good s y → 0 < R s y →
      ∃ (s' : S) (has' : aSeed ≤ s') (hs'T : s' ≤ T) (y' : P s'),
        ¬ Good s' y' ∧ 0 < R s' y' ∧ R s y ≤ R s' y' ∧ s' ≤ s ∧
        time s - 2 * L ^ 2 / R s y ≤ time s' - 2 * L ^ 2 / R s' y' ∧
        d s' has' hs'T y' + ENNReal.ofReal (2 * L / Real.sqrt (R s' y')) ≤
          d s has hsT y + ENNReal.ofReal (2 * L / Real.sqrt (R s y)) ∧
        ∀ (v : S) (hav : aSeed ≤ v) (hvs' : v ≤ s'),
          time s' - L ^ 2 / R s' y' ≤ time v →
          ∀ z : P v,
            d v hav (hvs'.trans hs'T) z ≤
              d s' has' hs'T y' + ENNReal.ofReal (L / Real.sqrt (R s' y')) →
            4 * R s' y' ≤ R v z → Good v z := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s has hsT y hn hb hQ
    by_cases hex : ∃ (v : S) (hav : aSeed ≤ v)
        (hvs : v ≤ s) (z : P v),
        time s - L ^ 2 / R s y ≤ time v ∧
        d v hav (hvs.trans hsT) z ≤
          d s has hsT y + ENNReal.ofReal (L / Real.sqrt (R s y)) ∧
        4 * R s y ≤ R v z ∧ ¬ Good v z
    · obtain ⟨v, hav, hvs, z, htimeStep, hdistStep, hfour, hbadStep⟩ := hex
      have hQ' : 0 < R v z := by linarith only [hQ, hfour]
      have htwo : 2 * R s y ≤ R v z := by linarith only [hQ, hfour]
      have htimeHalf : 2 * L ^ 2 / R v z ≤ L ^ 2 / R s y := by
        calc
          2 * L ^ 2 / R v z ≤ 2 * L ^ 2 / (2 * R s y) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) htwo
          _ = L ^ 2 / R s y :=
            mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)
      have htimeDebt : time s - 2 * L ^ 2 / R s y ≤
          time v - 2 * L ^ 2 / R v z := by
        have hdouble : 2 * L ^ 2 / R s y = 2 * (L ^ 2 / R s y) := by ring
        linarith only [htimeStep, htimeHalf, hdouble]
      have hroot : 2 * Real.sqrt (R s y) ≤ Real.sqrt (R v z) := by
        apply Real.le_sqrt_of_sq_le
        nlinarith only [hfour, Real.sq_sqrt hQ.le]
      have hspaceHalf : 2 * L / Real.sqrt (R v z) ≤ L / Real.sqrt (R s y) := by
        calc
          2 * L / Real.sqrt (R v z) ≤ 2 * L / (2 * Real.sqrt (R s y)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hroot
          _ = L / Real.sqrt (R s y) :=
            mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)
      have hdistDebt : d v hav (hvs.trans hsT) z +
          ENNReal.ofReal (2 * L / Real.sqrt (R v z)) ≤
          d s has hsT y + ENNReal.ofReal (2 * L / Real.sqrt (R s y)) := by
        calc
          _ ≤ (d s has hsT y + ENNReal.ofReal (L / Real.sqrt (R s y))) +
              ENNReal.ofReal (L / Real.sqrt (R s y)) :=
            add_le_add hdistStep (ENNReal.ofReal_le_ofReal hspaceHalf)
          _ = _ := by
            rw [add_assoc, ← ENNReal.ofReal_add (by positivity : 0 ≤ L / Real.sqrt (R s y))
              (by positivity : 0 ≤ L / Real.sqrt (R s y)),
              show L / Real.sqrt (R s y) + L / Real.sqrt (R s y) =
                2 * L / Real.sqrt (R s y) by ring]
      have hlt : ⌊K / R v z⌋₊ < ⌊K / R s y⌋₊ :=
        floor_div_lt_floor_div_of_two_mul_le hQ htwo
          (hceiling v (hvs.trans hsT) z hbadStep)
      rw [hn] at hlt
      obtain ⟨s', has', hs'T, y', hb', hQ'', hRle, hs'v, htime', hdist', hgood⟩ :=
        ih _ hlt v hav (hvs.trans hsT) z rfl hbadStep hQ'
      exact ⟨s', has', hs'T, y', hb', hQ'', by linarith only [hQ, hfour, hRle],
        hs'v.trans hvs, htimeDebt.trans htime', hdist'.trans hdistDebt, hgood⟩
    · refine ⟨s, has, hsT, y, hb, hQ, le_rfl, le_rfl, le_rfl, le_rfl, ?_⟩
      intro v hav hvs htime' z hdist' hfour
      by_contra hnot
      exact hex ⟨v, hav, hvs, z, htime', hdist', hfour, hnot⟩


end DifferentialGeometry.Analysis
