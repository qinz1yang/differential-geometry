module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open Filter Topology

namespace DifferentialGeometry.Analysis

theorem tendsto_div_atTop_of_le_mul_log_sub
    {α : Type*} {l : Filter α} {q R : α → ℝ}
    (hq : Tendsto q l atTop)
    (hqpos : ∀ᶠ i in l, 0 < q i)
    (hR : ∀ᶠ i in l, q i * (Real.log (q i) - 3) ≤ R i) :
    Tendsto (fun i => q i / R i) l (𝓝 0) := by
  have hlog : Tendsto (fun i => Real.log (q i) - 3) l atTop := by
    have h1 : Tendsto (fun i => Real.log (q i) + (-3)) l atTop :=
      Filter.tendsto_atTop_add_const_right l (-3) (Real.tendsto_log_atTop.comp hq)
    simpa only [sub_eq_add_neg] using h1
  have hRQ : Tendsto (fun i => R i / q i) l atTop := by
    apply tendsto_atTop_mono' l _ hlog
    filter_upwards [hqpos, hR] with i hqi hRi
    rw [le_div_iff₀ hqi]
    exact (mul_comm _ _).trans_le hRi
  have hinv := hRQ.inv_tendsto_atTop
  change Tendsto (fun i => (R i / q i)⁻¹) l (𝓝 0) at hinv
  simpa only [inv_div] using hinv

theorem not_bddAbove_image_Ioi_mul_log_sub (q : ℝ) (hq : 0 < q) :
    ¬ BddAbove ((fun age : ℝ => q * (Real.log (age * q) - 3)) '' Set.Ioi 0) := by
  rintro ⟨M, hM⟩
  let age : ℝ := Real.exp (M / q + 4) / q
  have hage : 0 < age := by
    dsimp only [age]
    positivity
  have harg : age * q = Real.exp (M / q + 4) := by
    dsimp only [age]
    field_simp
  have hlog : Real.log (age * q) = M / q + 4 := by
    rw [harg, Real.log_exp]
  have hmem := hM (Set.mem_image_of_mem _ hage)
  rw [hlog] at hmem
  have hquot : q * (M / q) = M := by
    field_simp
  have hval : q * (M / q + 4 - 3) = M + q := by
    rw [show M / q + 4 - 3 = M / q + 1 by ring]
    rw [mul_add, hquot]
    ring
  rw [hval] at hmem
  linarith

theorem not_bddAbove_range_mul_log_sub (q : ℝ) (hq : 0 < q) :
    ¬ BddAbove (Set.range fun age : ℝ => q * (Real.log (age * q) - 3)) := by
  intro h
  exact not_bddAbove_image_Ioi_mul_log_sub q hq
    (h.mono (Set.image_subset_range _ _))

theorem nonnegative_of_eventually_log_lower_bound
    {S E T : ℝ} {Sseq Eseq ascale tseq : ℕ → ℝ}
    (hS : Tendsto Sseq atTop (𝓝 S))
    (hE : ∀ epsilon > 0, ∀ᶠ i in atTop, Eseq i < E + epsilon)
    (ha : Tendsto ascale atTop atTop)
    (ht : Tendsto tseq atTop (𝓝 T)) (hT : 0 < T)
    (hb : ∀ᶠ i in atTop, Eseq i < 0 →
      Sseq i ≥ (-Eseq i) *
        (Real.log (tseq i * ascale i * (-Eseq i)) - 3)) :
    0 ≤ E := by
  by_contra hnonneg
  have hnegative : E < 0 := lt_of_not_ge hnonneg
  let q : ℝ := -E
  have hq : 0 < q := by
    dsimp only [q]
    linarith
  have htimeHalf : ∀ᶠ i in atTop, T / 2 < tseq i := by
    have hnhds : Set.Ioi (T / 2) ∈ 𝓝 T := Ioi_mem_nhds (by linarith)
    exact ht hnhds
  have hleastHalf : ∀ᶠ i in atTop, q / 2 < -Eseq i := by
    have h' := hE (q / 2) (by positivity)
    filter_upwards [h'] with i hi
    dsimp only [q] at hi ⊢
    linarith
  have hscalarUpper : ∀ᶠ i in atTop, Sseq i < S + 1 := by
    have hnhds : Set.Iio (S + 1) ∈ 𝓝 S := Iio_mem_nhds (by linarith)
    exact hS hnhds
  have hnegEventually : ∀ᶠ i in atTop, Eseq i < 0 := by
    filter_upwards [hleastHalf] with i hi
    linarith
  have hevent : ∀ᶠ i in atTop, Sseq i < S + 1 ∧
      Eseq i < 0 ∧ T / 2 < tseq i ∧ q / 2 < -Eseq i := by
    filter_upwards [hscalarUpper, hnegEventually, htimeHalf, hleastHalf] with i hi hs ht hq'
    exact ⟨hi, hs, ht, hq'⟩
  have hscaleLarge : ∀ C : ℝ, 0 < C → ∀ᶠ i in atTop, C < ascale i := by
    intro C hC
    exact ha (eventually_gt_atTop C)
  let A : ℝ := max ((S + 1) / (q / 2) + 4) 4
  have hAleft : (S + 1) / (q / 2) + 4 ≤ A := by
    exact le_max_left _ _
  have hAright : 4 ≤ A := by
    exact le_max_right _ _
  let B : ℝ := Real.exp A / ((T / 2) * (q / 2))
  have hBpos : 0 < B := by
    dsimp only [B]
    positivity
  have hlarge := hscaleLarge B hBpos
  have hi : ∃ i, Sseq i < S + 1 ∧ Eseq i < 0 ∧
      T / 2 < tseq i ∧ q / 2 < -Eseq i ∧ B < ascale i ∧
      (Eseq i < 0 → Sseq i ≥ (-Eseq i) *
        (Real.log (tseq i * ascale i * (-Eseq i)) - 3)) := by
    rcases (hb.and (hevent.and hlarge)).exists with ⟨i, hboundi, hi, hBi⟩
    exact ⟨i, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, hBi, hboundi⟩
  obtain ⟨i, hsi, hli, hti, hqi, hscalei, hboundi⟩ := hi
  have hprod : Real.exp A < tseq i * ascale i * (-Eseq i) := by
    have hconst : 0 < (T / 2) * (q / 2) := by positivity
    have hprod0 : Real.exp A < (T / 2) * (q / 2) * ascale i := by
      calc
        Real.exp A = ((T / 2) * (q / 2)) * B := by
          dsimp only [B]
          field_simp
        _ < ((T / 2) * (q / 2)) * ascale i :=
          mul_lt_mul_of_pos_left hscalei hconst
    have hscalePos : 0 < ascale i := lt_trans hBpos hscalei
    have hleastPos : 0 < -Eseq i := lt_trans (by positivity) hqi
    have hprod1 : (T / 2) * ascale i < tseq i * ascale i :=
      mul_lt_mul_of_pos_right hti hscalePos
    have hprod2 : (T / 2) * ascale i * (q / 2) <
        (tseq i * ascale i) * (-Eseq i) := by
      calc
        (T / 2) * ascale i * (q / 2) <
            (T / 2) * ascale i * (-Eseq i) :=
          mul_lt_mul_of_pos_left hqi (by positivity)
        _ < (tseq i * ascale i) * (-Eseq i) :=
          mul_lt_mul_of_pos_right hprod1 hleastPos
    have hprod0' : Real.exp A < (T / 2) * ascale i * (q / 2) := by
      nlinarith [hprod0]
    exact hprod0'.trans hprod2
  have htimePos : 0 < tseq i := lt_trans (by positivity) hti
  have hscalePos : 0 < ascale i := lt_trans hBpos hscalei
  have hleastPos : 0 < -Eseq i := lt_trans (by positivity) hqi
  have hlog : A < Real.log (tseq i * ascale i * (-Eseq i)) := by
    have hprodPos : 0 < tseq i * ascale i * (-Eseq i) := by positivity
    exact Real.lt_log_iff_exp_lt hprodPos |>.2 hprod
  have hineq : Sseq i ≥ (-Eseq i) *
      (Real.log (tseq i * ascale i * (-Eseq i)) - 3) :=
    hboundi hli
  have hlogPos : 0 < Real.log (tseq i * ascale i * (-Eseq i)) - 3 := by
    nlinarith [hlog, hAright]
  have hmulLog : S + 1 + 4 * (q / 2) <
      (q / 2) * Real.log (tseq i * ascale i * (-Eseq i)) := by
    have hm := mul_lt_mul_of_pos_left hlog (by positivity : 0 < q / 2)
    have hAm := mul_le_mul_of_nonneg_left hAleft (by positivity : 0 ≤ q / 2)
    have hqa : (q / 2) * ((S + 1) / (q / 2)) = S + 1 := by
      field_simp
    have hAm' : S + 1 + (q / 2) * 4 ≤ q / 2 * A := by
      calc
        S + 1 + (q / 2) * 4 =
            (q / 2) * ((S + 1) / (q / 2) + 4) := by
          rw [mul_add, hqa]
        _ ≤ q / 2 * A := hAm
    simpa [mul_comm] using hAm'.trans_lt hm
  have hmulTarget : S + 1 < (q / 2) *
      (Real.log (tseq i * ascale i * (-Eseq i)) - 3) := by
    nlinarith [hmulLog, hq]
  have hmulLeast : (q / 2) *
      (Real.log (tseq i * ascale i * (-Eseq i)) - 3) <
      (-Eseq i) * (Real.log (tseq i * ascale i * (-Eseq i)) - 3) :=
    mul_lt_mul_of_pos_right hqi hlogPos
  nlinarith

end DifferentialGeometry.Analysis
