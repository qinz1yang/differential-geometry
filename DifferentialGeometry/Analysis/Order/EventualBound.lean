module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic
public import DifferentialGeometry.Analysis.Estimates.WindowBounds

@[expose] public section

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Filter

universe u v

theorem eventually_map_of_strictMono {P : ℕ → Prop} {φ : ℕ → ℕ}
    (h : ∀ᶠ n in atTop, P n) (hφ : StrictMono φ) :
    ∀ᶠ n in map φ atTop, P n :=
  h.filter_mono hφ.tendsto_atTop

theorem exists_positive_test_bound_of_pointwise_eventual_bounds
    {W : Type u} {I : ℕ → Type v} (S : Set W)
    (f : ∀ n, I n → ℝ) (test : W → ∀ n, I n → Prop)
    (hfinite : ∀ n, ∃ D : ℝ, ∀ i, f n i ≤ D)
    (htail : ∀ w ∈ S, ∃ B : ℝ, ∀ᶠ n in atTop, ∀ i, test w n i → f n i ≤ B) :
    ∃ A : W → ℝ, (∀ w, 0 < A w) ∧ (∀ w ∉ S, A w = 1) ∧
      ∀ w ∈ S, ∀ n i, test w n i → f n i ≤ A w := by
  classical
  choose D hD using hfinite
  have hex (w : W) : ∃ A : ℝ, 0 < A ∧ (w ∉ S → A = 1) ∧
      (w ∈ S → ∀ n i, test w n i → f n i ≤ A) := by
    by_cases hw : w ∈ S
    · obtain ⟨B, hB⟩ := htail w hw
      obtain ⟨N, hN⟩ := eventually_atTop.mp hB
      obtain ⟨C, hC⟩ := (finite_range (fun j : Fin N => D j)).bddAbove
      let A := 1 + max 0 (max B C)
      have hA : 0 < A := by dsimp [A]; linarith [le_max_left (0 : ℝ) (max B C)]
      refine ⟨A, hA, fun h => (h hw).elim, ?_⟩
      intro _ n i hi
      by_cases hn : N ≤ n
      · exact (hN n hn i hi).trans (by
          have hh := (le_max_left B C).trans (le_max_right 0 (max B C))
          dsimp [A]
          linarith)
      · have hDn : D n ≤ C := hC ⟨⟨n, Nat.lt_of_not_ge hn⟩, rfl⟩
        exact (hD n i).trans (hDn.trans (by
          have := (le_max_right B C).trans (le_max_right 0 (max B C))
          dsimp [A]
          linarith))
    · exact ⟨1, zero_lt_one, fun _ => rfl, fun h => (hw h).elim⟩
  choose A hA using hex
  exact ⟨A, fun w => (hA w).1, fun w => (hA w).2.1, fun w => (hA w).2.2⟩

end Filter

namespace DifferentialGeometry.Analysis.Order

theorem eventually_mul_lt_of_tendsto_atTop_of_bounded {c Θ R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {B : ℝ}
    (hB : ∀ᶠ n in atTop, c n * Θ n ≤ B) : ∀ᶠ n in atTop, c n * Θ n < R n :=
  (hB.and (hR.eventually_gt_atTop B)).mono fun _ h => h.1.trans_lt h.2

theorem eventually_half_le {R R' : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    (h : Tendsto (fun n => R' n / R n) atTop (𝓝 1)) : ∀ᶠ n in atTop, R n / 2 ≤ R' n := by
  filter_upwards [h.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn
  have := (lt_div_iff₀ (hR n)).1 hn
  linarith

theorem hhalf_of_room {Tn σ R r L : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    (hroom : ∀ n, Tn n - r n ^ 2 / 2 ≤ σ n - L n ^ 2 / R n) :
    ∀ n, Tn n - r n ^ 2 / 2 ≤ σ n := fun n => by
  have : 0 ≤ L n ^ 2 / R n := div_nonneg (sq_nonneg _) (hR n).le
  linarith [hroom n]

theorem hlate_of_hwin_hRa (R a s : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, a n ≤ s n - T / R n)
    (hRa : ∀ n, 1 ≤ R n * a n) :
    ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, 1 ≤ R n * (s n - T / R n) := by
  intro T hT
  filter_upwards [hwin T hT] with n hn
  exact (hRa n).trans (mul_le_mul_of_nonneg_left hn (hR n).le)

theorem exists_const_eventually_of_subseq_mono {P : ℕ → ℝ → Prop} {G : ℕ → Prop}
    (hvac : ∀ n, ¬ G n → ∀ C : ℝ, P n C)
    (hmono : ∀ n (C C' : ℝ), 1 ≤ C → C ≤ C' → P n C → P n C')
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → (∀ k, G (φ k)) → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ᶠ i in atTop, P (φ (ψ i)) C₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, P n C := by
  by_contra hcon
  have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop, ¬ P n ((k : ℝ) + 1) := by
    intro k
    refine Filter.not_eventually.mp fun hev => hcon ⟨(k : ℝ) + 1, ?_, hev⟩
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  obtain ⟨φ, hφ, hbad⟩ := Filter.extraction_forall_of_frequently hfreq
  have hG : ∀ k, G (φ k) := fun k => by
    by_contra hk
    exact hbad k (hvac _ hk _)
  obtain ⟨ψ, hψ, C₀, hC₀, hev⟩ := h φ hφ hG
  obtain ⟨N, hN⟩ := exists_nat_ge C₀
  obtain ⟨i, hi, hiN⟩ := (hev.and (eventually_ge_atTop N)).exists
  have : (N : ℝ) ≤ (ψ i : ℝ) := by exact_mod_cast hiN.trans (hψ.id_le i)
  exact hbad (ψ i) (hmono _ _ _ hC₀ (by linarith) hi)

theorem late_of_window_seq {c Tno Tn σ R : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hTn : ∀ k, Tn k = Tno k / c k) (h2 : ∀ k, 2 * c k < Tno k)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, Tn k - 1 ^ 2 / 2 ≤ σ k - T / R k) :
    ∀ B : ℝ, 0 < B → ∀ᶠ k in atTop, ∀ v : ℝ, σ k - B / R k ≤ v → 3 * Tno k / 4 < c k * v :=
  fun B hB => (hwin B hB).mono fun k hk _ hv =>
    DifferentialGeometry.Analysis.three_quarters_mul_lt_mul_of_window (hc k) (hTn k) (h2 k) hk hv

end DifferentialGeometry.Analysis.Order
