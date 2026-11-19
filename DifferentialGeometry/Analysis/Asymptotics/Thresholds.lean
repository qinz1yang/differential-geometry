module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecificLimits.Basic
import all Mathlib.Data.Nat.Find
public import DifferentialGeometry.Analysis.Asymptotics.EventuallyBounds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem eventually_one_le_of_tendsto {R S : ℕ → ℝ} (hRlim : Tendsto R atTop atTop)
    (hRn : ∀ n, R n = S n) : ∀ᶠ n in atTop, 1 ≤ S n := by
  filter_upwards [hRlim.eventually_ge_atTop 1] with n hn
  rw [← hRn n]
  exact hn

theorem eventually_one_le_mul_succ_sq {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ a₀ * (((n : ℝ) + 1) * ((n : ℝ) + 1)) := by
  apply Filter.Tendsto.eventually_one_le_const_mul ha₀
  exact tendsto_atTop_mono (fun n => by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith) (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

theorem eventually_max_le_sub_div_of_tendsto_atTop
    {σ R T₀ : ℕ → ℝ} {T₁ B a : ℝ} (hT₁ : T₁ < a)
    (hσ : ∀ᶠ k in atTop, a ≤ σ k)
    (hR : Tendsto R atTop atTop)
    (hT₀ : ∀ᶠ k in atTop, T₀ k ≤ σ k - B / R k) :
    ∀ᶠ k in atTop, max (T₀ k) T₁ ≤ σ k - B / R k := by
  have ha : 0 < a - T₁ := sub_pos.mpr hT₁
  have hRpos : ∀ᶠ k in atTop, 0 < R k :=
    hR.eventually (eventually_gt_atTop 0)
  have hbound : ∀ᶠ k in atTop, B / R k ≤ a - T₁ := by
    filter_upwards [hR.eventually (eventually_gt_atTop (B / (a - T₁))), hRpos] with k hk hkpos
    rw [div_lt_iff₀ ha] at hk
    rw [div_le_iff₀ hkpos]
    linarith
  filter_upwards [hσ, hT₀, hbound] with k hσk hT₀k hbk
  exact max_le hT₀k (by linarith)

theorem eventually_threshold_le {T₁ B : ℝ} (hT₁ : T₁ < 1)
    {σ R T₀ : ℕ → ℝ} (hσ : ∀ k, 1 ≤ σ k) (hR : ∀ k : ℕ, (k : ℝ) + 1 ≤ R k)
    (hT₀ : ∀ k, T₀ k ≤ σ k - B / R k) :
    ∀ᶠ k in atTop, max (T₀ k) T₁ ≤ σ k - B / R k := by
  have hRtop : Tendsto R atTop atTop :=
    tendsto_atTop_mono hR (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  exact eventually_max_le_sub_div_of_tendsto_atTop
    (a := 1) hT₁ (Filter.Eventually.of_forall hσ) hRtop (Filter.Eventually.of_forall hT₀)

theorem exists_stable_level_of_anti_mono (Q : ℝ → ℕ → Prop)
    (hmono : ∀ a b n, b ≤ a → Q a n → Q b n)
    (Kth w : ℝ) (hKth : 1 ≤ Kth) (hw : 0 < w) (hne : ∃ n, Q w n) :
    ∃ wstar : ℝ, 0 < wstar ∧ Kth * wstar ≤ w ∧ ∀ n, Q wstar n → ∃ m ≤ n, Q (Kth * wstar) m := by
  classical
  have hK0 : 0 < Kth := lt_of_lt_of_le one_pos hKth
  have hlev : ∀ j : ℕ, w / Kth ^ j ≤ w := fun j => div_le_self hw.le (one_le_pow₀ hKth)
  have hex : ∀ j : ℕ, ∃ n, Q (w / Kth ^ j) n := fun j => by
    obtain ⟨n, hn⟩ := hne
    exact ⟨n, hmono _ _ _ (hlev j) hn⟩
  have hKK : ∀ j : ℕ, Kth * (w / Kth ^ (j + 1)) = w / Kth ^ j := by
    intro j
    rw [pow_succ]
    field_simp
  obtain ⟨j, hj⟩ : ∃ j, Nat.find (hex j) ≤ Nat.find (hex (j + 1)) := by
    by_contra h
    simp only [not_exists, not_le] at h
    have hd : ∀ j, Nat.find (hex j) + j ≤ Nat.find (hex 0) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => have := h j; omega
    have := hd (Nat.find (hex 0) + 1)
    omega
  refine ⟨w / Kth ^ (j + 1), div_pos hw (pow_pos hK0 _), (hKK j).le.trans (hlev j), fun n hn => ?_⟩
  refine ⟨Nat.find (hex j), hj.trans (Nat.find_min' (hex (j + 1)) hn), ?_⟩
  rw [hKK j]
  exact Nat.find_spec (hex j)

theorem eventually_le_sq_and_le_of_tendsto_atTop {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (θ Rad : ℝ) :
    ∀ᶠ n in atTop, θ ≤ L n ^ 2 ∧ Rad ≤ L n := by
  filter_upwards [hL.eventually_ge_atTop (max (max θ Rad) 1)] with n hn
  have h1 : (1 : ℝ) ≤ L n := (le_max_right _ _).trans hn
  have hθ : θ ≤ L n := ((le_max_left θ Rad).trans (le_max_left _ _)).trans hn
  refine ⟨hθ.trans ?_, ((le_max_right θ Rad).trans (le_max_left _ _)).trans hn⟩
  nlinarith

theorem exists_pos_eventually_le_of_tendsto_atTop {g : ℕ → ℝ} (h : Tendsto g atTop atTop) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ i in atTop, β ≤ g i :=
  ⟨1, one_pos, h.eventually_ge_atTop 1⟩

theorem exists_pos_eventually_le_comp_of_tendsto_atTop {g : ℕ → ℝ} {φ : ℕ → ℕ}
    (h : ∃ β : ℝ, 0 < β ∧ ∀ᶠ i in atTop, β ≤ g i) (hφ : Tendsto φ atTop atTop) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ i in atTop, β ≤ g (φ i) :=
  h.imp fun _ hβ => ⟨hβ.1, hφ.eventually hβ.2⟩

theorem exists_forall_ge_mul_le_half_of_tendsto_zero {δ : ℝ → ℝ} {rc : ℝ}
    (hrc : 0 < rc) (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ Tδ : ℝ, ∀ τ : ℝ, Tδ ≤ τ → rc * δ τ ≤ 1 / 2 := by
  obtain ⟨Tδ, hTδ⟩ := Filter.eventually_atTop.mp
    (hδ.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / (2 * rc) by positivity)))
  refine ⟨Tδ, fun τ hτ => ?_⟩
  have h := hTδ τ hτ
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith only [h]

end DifferentialGeometry.Analysis
