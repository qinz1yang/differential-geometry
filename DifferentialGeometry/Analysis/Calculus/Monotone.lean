module

public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.Order.Monotone

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem tendsto_atTop_zero_of_antitoneOn_of_exists_lt
    {f : ℝ → ℝ} (hanti : AntitoneOn f (Ici (0 : ℝ)))
    (hnonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f t)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ T ∈ Ici (0 : ℝ), f T < ε) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hb.trans_le (hnonneg t ht)
  · intro a ha
    obtain ⟨T, hT, hfT⟩ := hsmall a ha
    filter_upwards [eventually_ge_atTop T] with t ht
    exact (hanti hT (mem_Ici.mpr (hT.trans ht)) ht).trans_lt hfT

theorem div_sqrt_le_one_of_antitone
    {f : ℝ → ℝ} (hanti : AntitoneOn f (Ici (0 : ℝ))) {c T w R : ℝ}
    (hc : 0 < c) (hT : 2 < T) (hw : T - (1 : ℝ) ^ 2 / 2 ≤ w)
    (hR1 : 1 ≤ R) (hceil : R ≤ ((f (c * T) / Real.sqrt c) ^ 2)⁻¹) :
    f (4 * (c * w) / 3) / Real.sqrt c ≤ 1 := by
  have hTw : T ≤ 4 * w / 3 := by linarith
  have h43 : c * T ≤ 4 * (c * w) / 3 :=
    calc c * T ≤ c * (4 * w / 3) := mul_le_mul_of_nonneg_left hTw hc.le
      _ = 4 * (c * w) / 3 := by ring
  have hc0 : 0 ≤ c * T := mul_nonneg hc.le (by linarith)
  have hanti' : f (4 * (c * w) / 3) ≤ f (c * T) :=
    hanti (mem_Ici.mpr hc0) (mem_Ici.mpr (hc0.trans h43)) h43
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  set ρh : ℝ := f (c * T) / Real.sqrt c with hρh
  have hρ2 : ρh ^ 2 ≤ 1 := by
    rcases (sq_nonneg ρh).eq_or_lt with h0 | hpos
    · rw [← h0]
      exact zero_le_one
    · have h1 : 1 ≤ (ρh ^ 2)⁻¹ := hR1.trans hceil
      exact (one_le_inv₀ hpos).mp h1
  have hρ1 : ρh ≤ 1 := by nlinarith [sq_nonneg (ρh - 1)]
  exact (div_le_div_of_nonneg_right hanti' hs.le).trans hρ1

theorem antitoneOn_Icc_of_right_upperSemicontinuousWithinAt {f : ℝ → ℝ} {k b d guard : ℝ}
    (hkb : k < b) (hkd : k < d) (hdb : d ≤ b)
    (husc : UpperSemicontinuousWithinAt f (Ici k) k)
    (hgap : f k < guard)
    (hstrips : ∀ a ∈ Ioo k d, f a < guard → AntitoneOn f (Icc a b)) :
    AntitoneOn f (Icc k b) := by
  have : NeBot (𝓝[>] k) := nhdsGT_neBot_of_exists_gt ⟨b, hkb⟩
  have huscRight : UpperSemicontinuousWithinAt f (Ioi k) k :=
    husc.mono Ioi_subset_Ici_self
  have hsmall : ∀ᶠ a in 𝓝[>] k, f a < guard := huscRight guard hgap
  have hbound (w : ℝ) (hw : w ∈ Ioc k b) : f w ≤ f k := by
    have hcomp : ∀ᶠ a in 𝓝[>] k, f w ≤ f a := by
      filter_upwards [hsmall, Ioo_mem_nhdsGT hkd, Ioo_mem_nhdsGT hw.1]
        with a haSmall had haw
      exact hstrips a had haSmall
        ⟨le_rfl, had.2.le.trans hdb⟩ ⟨haw.2.le, hw.2⟩ haw.2.le
    exact huscRight.frequently (f w) hcomp.frequently
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx.1 with hxk | hkx
  · subst x
    rcases eq_or_lt_of_le hy.1 with hyk | hky
    · subst y
      exact le_rfl
    · exact hbound y ⟨hky, hy.2⟩
  · have hd1 : ∀ᶠ a in 𝓝[>] k, a ∈ Ioo k d := Ioo_mem_nhdsGT hkd
    have hd2 : ∀ᶠ a in 𝓝[>] k, a ∈ Ioo k x := Ioo_mem_nhdsGT hkx
    obtain ⟨a, haSmall, had, hax⟩ := (hsmall.and (hd1.and hd2)).exists
    exact hstrips a had haSmall
      ⟨hax.2.le, hx.2⟩ ⟨hax.2.le.trans hxy, hy.2⟩ hxy


theorem threshold_of_antitone {ρ : ℝ → ℝ} {Q r E : ℝ} (hE : 0 ≤ E)
    (hanti : AntitoneOn ρ (Ici 0)) (hρpos : ∀ t : ℝ, 0 ≤ t → 0 < ρ t) (hρE : ρ E = r)
    (hQ : Q ≤ (r ^ 2)⁻¹) : ∀ t : ℝ, E ≤ t → Q ≤ (ρ t ^ 2)⁻¹ := by
  intro t ht
  have hQ' : Q ≤ (ρ E ^ 2)⁻¹ := by simpa [hρE] using hQ
  exact hQ'.trans (DifferentialGeometry.Analysis.Order.monotoneOn_inv_sq_of_antitoneOn
    hanti hρpos (mem_Ici.mpr hE) (mem_Ici.mpr (hE.trans ht)) ht)

end DifferentialGeometry.Analysis
