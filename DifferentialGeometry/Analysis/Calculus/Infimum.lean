module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.WithTop

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem tendsto_sInf_range_of_tendsto_lower {α : Type*} {C : ℝ → α → WithTop ℝ}
    {lower : ℝ → WithTop ℝ} {A w : ℝ}
    (hlower : Tendsto lower (𝓝[>] w) (𝓝 (A : WithTop ℝ)))
    (hbound : ∀ᶠ v in 𝓝[>] w, ∀ x, lower v ≤ C v x)
    (hupper : ∀ ε > 0, ∀ᶠ v in 𝓝[>] w, ∃ x, C v x < ((A + ε : ℝ) : WithTop ℝ)) :
    Tendsto (fun v => sInf (Set.range (C v))) (𝓝[>] w) (𝓝 (A : WithTop ℝ)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    have hlt : ∀ᶠ v in 𝓝[>] w, b < lower v :=
      (tendsto_order.1 hlower).1 b hb
    filter_upwards [hlt, hbound] with v hv hbv
    by_cases hne : (Set.range (C v)).Nonempty
    · exact hv.trans_le (le_csInf hne (by rintro _ ⟨x, rfl⟩; exact hbv x))
    · have hempty : Set.range (C v) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      rw [hempty]
      simpa only [WithTop.sInf_empty] using lt_top_iff_ne_top.mpr (ne_top_of_lt hb)
  · intro c hc
    cases c using WithTop.recTopCoe with
    | top =>
      filter_upwards [hupper 1 zero_lt_one, hbound] with v hv hbv
      obtain ⟨x, hx⟩ := hv
      exact lt_of_le_of_lt
        (csInf_le ⟨lower v, by rintro _ ⟨y, rfl⟩; exact hbv y⟩ ⟨x, rfl⟩)
        (hx.trans (WithTop.coe_lt_top (A + 1)))
    | coe c =>
      have hAc : A < c := WithTop.coe_lt_coe.mp hc
      let ε : ℝ := (c - A) / 2
      have hε : 0 < ε := half_pos (sub_pos.mpr hAc)
      have hAε : A + ε < c := by dsimp only [ε]; linarith
      filter_upwards [hupper ε hε, hbound] with v hv hbv
      obtain ⟨x, hx⟩ := hv
      exact lt_of_le_of_lt
        (csInf_le ⟨lower v, by rintro _ ⟨y, rfl⟩; exact hbv y⟩ ⟨x, rfl⟩)
        (hx.trans (WithTop.coe_lt_coe.mpr hAε))

end DifferentialGeometry.Analysis
