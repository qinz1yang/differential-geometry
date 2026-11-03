module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry

private theorem le_of_forall_upper_support_deriv_neg {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ c)
    (hsupport : ∀ t ∈ Ico a b, c < f t →
      ∃ φ : ℝ → ℝ, ∃ d : ℝ, φ t = f t ∧ f ≤ᶠ[𝓝[>] t] φ ∧
        HasDerivWithinAt φ d (Ioi t) t ∧ d < 0) :
    f b ≤ c := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set δ' := min δ (1 / 2) with hδ'
  have hδ'pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' < 1 := (min_le_right δ (1 / 2)).trans_lt (by norm_num)
  suffices h : f b ≤ c + δ' from h.trans (by linarith [min_le_left δ (1 / 2)])
  let S : Set ℝ := {r | f r ≤ c + δ'}
  have hs_closed : IsClosed (S ∩ Icc a b) := by
    have hconst : ContinuousOn (fun _ : ℝ => c + δ') (Icc a b) := continuousOn_const
    change IsClosed {x | f x ≤ c + δ' ∧ x ∈ Icc a b}
    simpa only [and_comm] using isClosed_Icc.isClosed_le hf hconst
  have ha_s : a ∈ S := by
    change f a ≤ c + δ'
    linarith only [ha, hδ'pos]
  have hs_all : Icc a b ⊆ S := by
    apply hs_closed.Icc_subset_of_forall_exists_gt ha_s
    rintro x ⟨hx_s, hx⟩ y hxy
    change f x ≤ c + δ' at hx_s
    rcases hx_s.lt_or_eq with hx_lt | hx_eq
    · have hnear : ∀ᶠ z in 𝓝[Icc a b] x, f z < c + δ' :=
        hf x (Ico_subset_Icc_self hx) (Iio_mem_nhds hx_lt)
      have hright : ∀ᶠ z in 𝓝[>] x, f z < c + δ' :=
        nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem hx) hnear
      obtain ⟨z, hz_lt, hz_mem⟩ := (hright.and (Ioc_mem_nhdsGT (show x < y from hxy))).exists
      exact ⟨z, ⟨show z ∈ S from hz_lt.le, hz_mem⟩⟩
    · obtain ⟨φ, d, hφ_eq, hupper, hφ_deriv, hd_neg⟩ :=
        hsupport x hx (by rw [hx_eq]; linarith only [hδ'pos])
      have hslope : ∀ᶠ z in 𝓝[>] x, slope φ x z < 0 :=
        ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).mp hφ_deriv).eventually_lt_const
          hd_neg
      have hφ_lt : ∀ᶠ z in 𝓝[>] x, φ z < φ x := by
        filter_upwards [hslope, self_mem_nhdsWithin] with z hz_slope hxz
        rw [slope_def_field] at hz_slope
        have hdiff : φ z - φ x < 0 := by
          simpa only [zero_mul] using (div_lt_iff₀ (sub_pos.mpr hxz)).mp hz_slope
        exact sub_lt_zero.mp hdiff
      have hright : ∀ᶠ z in 𝓝[>] x, f z < c + δ' := by
        filter_upwards [hupper, hφ_lt] with z hle hlt
        calc
          f z ≤ φ z := hle
          _ < φ x := hlt
          _ = c + δ' := hφ_eq.trans hx_eq
      obtain ⟨z, hz_lt, hz_mem⟩ := (hright.and (Ioc_mem_nhdsGT (show x < y from hxy))).exists
      exact ⟨z, ⟨show z ∈ S from hz_lt.le, hz_mem⟩⟩
  exact hs_all ⟨hab, le_rfl⟩

theorem le_of_forall_upper_support_deriv_le {f : ℝ → ℝ} {a b K η : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ K)
    (hsupport : ∀ t ∈ Ico a b, K + η * (t - a) < f t →
      ∃ φ d, φ t = f t ∧ f ≤ᶠ[𝓝[>] t] φ ∧
        HasDerivWithinAt φ d (Ioi t) t ∧ d ≤ η) :
    f b ≤ K + η * (b - a) := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let L : ℝ := b - a
  have hL0 : 0 ≤ L := sub_nonneg.mpr hab
  let ε : ℝ := δ / (L + 1)
  have hε : 0 < ε := div_pos hδ (by linarith only [hL0])
  let h : ℝ → ℝ := fun t => f t - (K + η * (t - a))
  let g : ℝ → ℝ := fun t => h t - ε * (t - a)
  have hg : ContinuousOn g (Icc a b) := by
    dsimp [g, h]
    exact (hf.sub (continuousOn_const.add (continuousOn_const.mul
      (continuousOn_id.sub continuousOn_const)))).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hga : g a ≤ 0 := by
    dsimp [g, h]
    linarith only [ha]
  have hgs : ∀ t ∈ Ico a b, (0 : ℝ) < g t →
      ∃ ψ : ℝ → ℝ, ∃ d : ℝ, ψ t = g t ∧ g ≤ᶠ[𝓝[>] t] ψ ∧
        HasDerivWithinAt ψ d (Ioi t) t ∧ d < 0 := by
    intro t ht hgt
    have htbar : K + η * (t - a) < f t := by
      dsimp [g, h] at hgt
      have hεta : 0 ≤ ε * (t - a) := mul_nonneg hε.le (sub_nonneg.mpr ht.1)
      nlinarith only [hgt, hεta]
    obtain ⟨φ, d, hφ, hupper, hφd, hd⟩ := hsupport t ht htbar
    refine ⟨fun z => φ z - K - (η + ε) * (z - a), d - (η + ε), ?_, ?_, ?_, by
      linarith only [hd, hε]⟩
    · dsimp [g, h]
      rw [hφ]
      ring
    · filter_upwards [hupper] with z hz
      dsimp [g, h]
      linarith only [hz]
    · have hbase : HasDerivWithinAt (fun z : ℝ => φ z - K - (η + ε) * (z - a))
          (d - (η + ε) * 1) (Ioi t) t :=
        (hφd.sub_const K).sub (((hasDerivWithinAt_id t (Ioi t)).sub_const a).const_mul (η + ε))
      simpa only [mul_one] using hbase
  have hgb : g b ≤ 0 := le_of_forall_upper_support_deriv_neg hab hg hga hgs
  dsimp [g, h] at hgb
  have hεL : ε * L ≤ δ := by
    rw [show ε = δ / (L + 1) from rfl, div_mul_eq_mul_div]
    apply (div_le_iff₀ (by linarith only [hL0])).mpr
    nlinarith only [hL0, hδ.le]
  linarith only [hgb, hεL]

end DifferentialGeometry
