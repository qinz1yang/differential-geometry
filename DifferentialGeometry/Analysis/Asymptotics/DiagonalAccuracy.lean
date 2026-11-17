module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Find
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Analysis

theorem exists_diagonal_accuracy {w0 : ℝ} (hw0 : 0 < w0) (C : ℝ → ℝ → Prop)
    (hC : ∀ w : ℝ, 0 < w → ∃ T : ℝ, ∀ t, T ≤ t → C w t) :
    ∃ (β : ℝ → ℝ) (Tc : ℝ), (∀ t, Tc ≤ t → 0 < β t) ∧ AntitoneOn β (Ici Tc) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → β t < ε) ∧ (∀ t, β t ≤ w0) ∧
      ∀ t, Tc ≤ t → C (β t) t := by
  classical
  choose T hT using fun n : ℕ => hC (w0 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨N, hN⟩ : ∃ N : ℝ → ℕ, ∀ t, N t = Nat.findGreatest (fun n => ∀ m ≤ n, T m ≤ t) ⌈t⌉₊ :=
    ⟨_, fun _ => rfl⟩
  have hNmono : Monotone N := fun a b hab => by
    rw [hN, hN]
    exact Nat.findGreatest_mono (fun n hn m hm => (hn m hm).trans hab) (Nat.ceil_mono hab)
  refine ⟨fun t => w0 / ((N t : ℝ) + 1), T 0, fun t _ => by positivity, ?_, ?_, ?_, ?_⟩
  · intro a _ b _ hab
    have h1 : ((N a : ℝ) + 1) ≤ (N b : ℝ) + 1 := by
      have := hNmono hab
      exact_mod_cast Nat.add_le_add_right this 1
    exact div_le_div_of_nonneg_left hw0.le (by positivity) h1
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (w0 / ε)
    refine ⟨max (n : ℝ) (∑ m ∈ Finset.range (n + 1), |T m|), fun t ht => ?_⟩
    have hP : ∀ m ≤ n, T m ≤ t := fun m hm =>
      (le_abs_self _).trans ((Finset.single_le_sum (fun k _ => abs_nonneg (T k))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans ((le_max_right _ _).trans ht))
    have hnb : n ≤ ⌈t⌉₊ := Nat.cast_le.mp (((le_max_left _ _).trans ht).trans (Nat.le_ceil t))
    have hnN : n ≤ N t := by rw [hN]; exact Nat.le_findGreatest hnb hP
    have hnN' : (n : ℝ) ≤ N t := by exact_mod_cast hnN
    have hn' : w0 < n * ε := by rwa [div_lt_iff₀ hε] at hn
    change w0 / ((N t : ℝ) + 1) < ε
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  · intro t
    exact div_le_self hw0.le (by linarith [(Nat.cast_nonneg (N t) : (0 : ℝ) ≤ N t)])
  · intro t ht
    have hP0 : ∀ m ≤ 0, T m ≤ t := fun m hm => by rw [Nat.le_zero.mp hm]; exact ht
    have hspec : ∀ m ≤ N t, T m ≤ t := by rw [hN]; exact Nat.findGreatest_spec (P := fun n => ∀ m ≤ n, T m ≤ t) (Nat.zero_le _) hP0
    exact hT (N t) t (hspec _ le_rfl)

end DifferentialGeometry.Analysis
