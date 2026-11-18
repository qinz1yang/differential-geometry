module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Order.Interval.Set.Defs

@[expose] public section

set_option autoImplicit false

open Set
open scoped Topology

namespace Filter

theorem eventually_atTop_add_nat_iff {P : ℕ → Prop} (N : ℕ) :
    (∀ᶠ n in atTop, P (n + N)) ↔ ∀ᶠ n in atTop, P n := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := eventually_atTop.1 h
    refine eventually_atTop.2 ⟨M + N, fun n hn => ?_⟩
    have hle : N ≤ n := (Nat.le_add_left N M).trans hn
    have h' := hM (n - N) (Nat.le_sub_of_add_le hn)
    rwa [Nat.sub_add_cancel hle] at h'
  · intro h
    exact (tendsto_add_atTop_nat N).eventually h

theorem eventually_nat_add_one_ge (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) + 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge c
  filter_upwards [eventually_ge_atTop N] with n hn
  have : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith

theorem tendsto_sqrt_div_atTop {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => Real.sqrt (f n) / c) atTop atTop :=
  (Real.tendsto_sqrt_atTop.comp hf).atTop_div_const hc

theorem tendsto_nhdsLT_of_mem_Ioo {a s : ℝ} {v : ℕ → ℝ} (hv : ∀ n, v n ∈ Ioo a s)
    (hvt : Tendsto v atTop (𝓝 s)) : Tendsto v atTop (𝓝[<] s) :=
  tendsto_nhdsWithin_iff.mpr ⟨hvt, Eventually.of_forall fun n => (hv n).2⟩

theorem exists_shift_forall_of_eventually {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) :
    ∃ N : ℕ, ∀ m : ℕ, P (m + N) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  exact ⟨N, fun m => hN (m + N) (Nat.le_add_left N m)⟩

theorem strictMono_shiftSub {φ : ℕ → ℕ} (hφ : StrictMono φ) (N : ℕ) :
    StrictMono (fun m => φ (m + N) - N) := by
  intro a b hab
  have h1 : a + N ≤ φ (a + N) := hφ.id_le (a + N)
  have h2 : φ (a + N) < φ (b + N) := hφ (by omega)
  change φ (a + N) - N < φ (b + N) - N
  omega

theorem eventually_map_shiftSub {φ : ℕ → ℕ} (hφ : StrictMono φ) (N : ℕ) {P Q : ℕ → Prop}
    (h : (∀ᶠ m in map (fun m => φ (m + N) - N) atTop, P (m + N)) →
      ∀ᶠ m in map (fun m => φ (m + N) - N) atTop, Q (m + N))
    (hP : ∀ᶠ n in map φ atTop, P n) : ∀ᶠ n in map φ atTop, Q n := by
  have hmap : map φ atTop = map (fun m => m + N) (map (fun m => φ (m + N) - N) atTop) := by
    rw [Filter.map_map]
    have hfun : ((fun m => m + N) ∘ fun m => φ (m + N) - N) = φ ∘ fun m => m + N := by
      funext m
      have h1 : m + N ≤ φ (m + N) := hφ.id_le (m + N)
      change φ (m + N) - N + N = φ (m + N)
      exact Nat.sub_add_cancel (le_trans (Nat.le_add_left N m) h1)
    rw [hfun, ← Filter.map_map, Filter.map_add_atTop_eq_nat]
  rw [hmap] at hP ⊢
  exact Filter.eventually_map.2 (h (Filter.eventually_map.1 hP))

end Filter
