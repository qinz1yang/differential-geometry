import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialChain

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem seedWin_of_sameBlock_C11SW {nr : ℝ → ℝ} {b c : ℕ → ℝ}
    (hconst : ∀ k w, b k < w → w ≤ b (k + 1) → nr w = c k) {t r : ℝ} {k : ℕ}
    (hleft : b k < t - r ^ 2 / 2) (hright : t ≤ b (k + 1)) (hle : nr t ≤ r) :
    nr (t - r ^ 2 / 2) ≤ r := by
  have hsub : t - r ^ 2 / 2 ≤ t := by nlinarith [sq_nonneg r]
  rw [hconst k _ hleft (hsub.trans hright), ← hconst k t (hleft.trans_le hsub) hright]
  exact hle

theorem eventually_seedWin_of_eventually_sameBlock_C11SW {nr : ℝ → ℝ} {b c : ℕ → ℝ}
    (hconst : ∀ k w, b k < w → w ≤ b (k + 1) → nr w = c k) {t r : ℕ → ℝ}
    (hsame : ∀ᶠ n in atTop, ∃ k, b k < t n - r n ^ 2 / 2 ∧ t n ≤ b (k + 1))
    (hle : ∀ᶠ n in atTop, nr (t n) ≤ r n) :
    ∀ᶠ n in atTop, nr (t n - r n ^ 2 / 2) ≤ r n := by
  filter_upwards [hsame, hle] with n hn hl
  obtain ⟨k, h1, h2⟩ := hn
  exact seedWin_of_sameBlock_C11SW hconst h1 h2 hl

theorem exists_band_C11SW {t : ℝ} (ht : (5 / 6 : ℝ) < t) :
    ∃ k : ℕ, (5 / 6 : ℝ) * 3 ^ k < t ∧ t ≤ (5 / 6 : ℝ) * 3 ^ (k + 1) := by
  classical
  have hex : ∃ j : ℕ, t ≤ (5 / 6 : ℝ) * 3 ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (6 / 5 * t) (by norm_num : (1 : ℝ) < 3)
    exact ⟨j, by linarith⟩
  have hfind := Nat.find_spec hex
  cases hj : Nat.find hex with
  | zero =>
    rw [hj, pow_zero, mul_one] at hfind
    linarith
  | succ k =>
    refine ⟨k, ?_, ?_⟩
    · exact lt_of_not_ge (Nat.find_min hex (show k < Nat.find hex by omega))
    · rw [hj] at hfind
      exact hfind

theorem window_band_C11SW {t r : ℝ} {k : ℕ} (htime : 2 * r ^ 2 < t)
    (ht : (5 / 6 : ℝ) * 3 ^ (k + 1) < t) :
    (5 / 6 : ℝ) * 3 ^ (k + 1) < t - r ^ 2 / 2 ∨
      ((5 / 6 : ℝ) * 3 ^ k < t - r ^ 2 / 2 ∧ t - r ^ 2 / 2 ≤ (5 / 6 : ℝ) * 3 ^ (k + 1)) := by
  by_cases h : (5 / 6 : ℝ) * 3 ^ (k + 1) < t - r ^ 2 / 2
  · exact Or.inl h
  · refine Or.inr ⟨?_, le_of_not_gt h⟩
    have hp : (0 : ℝ) < 3 ^ k := pow_pos (by norm_num) k
    rw [pow_succ] at ht
    nlinarith

theorem window_value_C11SW {nr : ℝ → ℝ} {c : ℕ → ℝ}
    (hconst : ∀ k w, (5 / 6 : ℝ) * 3 ^ k < w → w ≤ (5 / 6 : ℝ) * 3 ^ (k + 1) → nr w = c k)
    {t r : ℝ} (htime : 2 * r ^ 2 < t) (hlate : (5 / 2 : ℝ) < t) :
    nr (t - r ^ 2 / 2) = nr t ∨
      ∃ k : ℕ, t - r ^ 2 / 2 ≤ (5 / 6 : ℝ) * 3 ^ k ∧ (5 / 6 : ℝ) * 3 ^ k < t ∧
        nr (t - r ^ 2 / 2) = nr ((5 / 6 : ℝ) * 3 ^ k) := by
  obtain ⟨j, hj1, hj2⟩ := exists_band_C11SW (by linarith : (5 / 6 : ℝ) < t)
  cases j with
  | zero => norm_num at hj2; linarith
  | succ k =>
    have hsub : t - r ^ 2 / 2 ≤ t := by nlinarith [sq_nonneg r]
    rcases window_band_C11SW htime hj1 with hsame | ⟨hc1, hc2⟩
    · left
      rw [hconst (k + 1) _ hsame (hsub.trans hj2), hconst (k + 1) t hj1 hj2]
    · right
      have hp : (0 : ℝ) < 3 ^ k := pow_pos (by norm_num) k
      have hak : (5 / 6 : ℝ) * 3 ^ k < (5 / 6 : ℝ) * 3 ^ (k + 1) := by
        rw [pow_succ]
        nlinarith
      refine ⟨k + 1, hc2, hj1, ?_⟩
      rw [hconst k _ hc1 hc2, hconst k _ hak le_rfl]

theorem seedWin_or_fresh_C11SW {nr : ℝ → ℝ} {c : ℕ → ℝ}
    (hconst : ∀ k w, (5 / 6 : ℝ) * 3 ^ k < w → w ≤ (5 / 6 : ℝ) * 3 ^ (k + 1) → nr w = c k)
    {t r : ℝ} (htime : 2 * r ^ 2 < t) (hlate : (5 / 2 : ℝ) < t) (hle : nr t ≤ r) :
    nr (t - r ^ 2 / 2) ≤ r ∨
      ∃ k : ℕ, t - r ^ 2 / 2 ≤ (5 / 6 : ℝ) * 3 ^ k ∧ (5 / 6 : ℝ) * 3 ^ k < t ∧
        r < nr ((5 / 6 : ℝ) * 3 ^ k) := by
  rcases window_value_C11SW hconst htime hlate with heq | ⟨k, hk1, hk2, hk3⟩
  · exact Or.inl (heq ▸ hle)
  · by_cases hr : nr ((5 / 6 : ℝ) * 3 ^ k) ≤ r
    · exact Or.inl (hk3 ▸ hr)
    · exact Or.inr ⟨k, hk1, hk2, lt_of_not_ge hr⟩

theorem neckRadius_eq_on_band_C11SW {pBase : CutoffParameters}
    {C : ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric}
    (S : PreparedSpatialChain pBase C P g) (q : CutoffParameters)
    (hobs : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n : ℝ),
      q.neckRadius t = (S.observation n).parameters.neckRadius t) (k : ℕ) (w : ℝ)
    (hleft : (5 / 6 : ℝ) * 3 ^ k < w) (hright : w ≤ (5 / 6 : ℝ) * 3 ^ (k + 1)) :
    q.neckRadius w = (S.state (k + 1)).radius := by
  have hstate : ∀ j : ℕ, k + 1 ≤ j →
      (S.state j).parameters.neckRadius w = (S.state (k + 1)).radius := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact (S.successor k).radius_after_activation w hleft
    | succ j hj ih =>
      have h3 : (3 : ℝ) ^ (k + 1) ≤ 3 ^ j := pow_le_pow_right₀ (by norm_num) hj
      rw [(S.successor j).radius_before_activation w (hright.trans (by linarith))]
      exact ih
  have hw0 : 0 ≤ w := le_trans (by positivity) hleft.le
  have hwn : w ≤ ((max k (Nat.ceil w) : ℕ) : ℝ) :=
    (Nat.le_ceil w).trans (by exact_mod_cast le_max_right _ _)
  rw [hobs (max k (Nat.ceil w)) w ⟨hw0, hwn⟩]
  exact hstate (max k (Nat.ceil w) + 1) (Nat.succ_le_succ (le_max_left _ _))

theorem seedWin_or_fresh_chain_C11SW {pBase : CutoffParameters}
    {C : ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric}
    (S : PreparedSpatialChain pBase C P g) (q : CutoffParameters)
    (hobs : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n : ℝ),
      q.neckRadius t = (S.observation n).parameters.neckRadius t)
    {t r : ℝ} (htime : 2 * r ^ 2 < t) (hlate : (5 / 2 : ℝ) < t) (hle : q.neckRadius t ≤ r) :
    q.neckRadius (t - r ^ 2 / 2) ≤ r ∨
      ∃ k : ℕ, t - r ^ 2 / 2 ≤ (5 / 6 : ℝ) * 3 ^ k ∧ (5 / 6 : ℝ) * 3 ^ k < t ∧
        r < q.neckRadius ((5 / 6 : ℝ) * 3 ^ k) :=
  seedWin_or_fresh_C11SW (c := fun k => (S.state (k + 1)).radius)
    (neckRadius_eq_on_band_C11SW S q hobs) htime hlate hle

end DifferentialGeometry.RicciFlow.LongTime
