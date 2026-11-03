module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Basic

@[expose] public section

set_option autoImplicit false

universe u

namespace DifferentialGeometry.Analysis.ParameterSelection

open Set

theorem exists_slow_radius {X : Type u} [TopologicalSpace X] (B : ℝ → Set X)
    (hBopen : ∀ R, IsOpen (B R)) (hBmono : Monotone B) {s : ℝ} (hs : 0 < s)
    (a : ℝ → ℝ) (hpos : ∀ t, s ≤ t → 0 < a t) (hanti : AntitoneOn a (Ici s))
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → a t < ε)
    (D : ℝ → ℝ → Prop) (hD : ∀ R : ℝ, ∃ T : ℝ, ∀ t, T ≤ t → D R t) :
    ∃ (L : ℝ → ℝ) (U : Set (ℝ × X)), IsOpen U ∧
      (∀ t, s ≤ t → ∀ x, (t, x) ∈ U ↔ x ∈ B (L t)) ∧
      (∀ t, 0 < L t) ∧ MonotoneOn L (Ici s) ∧
      (∀ M : ℝ, ∃ T : ℝ, ∀ t, T ≤ t → s ≤ t → M < L t) ∧
      (∀ t, s ≤ t → L t ≤ (2 * a t)⁻¹) ∧
      ∃ T : ℝ, ∀ t, T ≤ t → s ≤ t → D (L t) t := by
  classical
  have ha0 := hpos s le_rfl
  have hℓ0 : 0 < (2 * a s)⁻¹ := inv_pos.mpr (by positivity)
  let Lk : ℕ → ℝ := fun k => (2 * a s)⁻¹ + k
  have hLk : ∀ k, 0 < Lk k := fun k => by positivity
  have hLkm : Monotone Lk := fun j k hjk => by
    have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    simp only [Lk]; linarith
  choose T1 hT1 using fun k : ℕ => hD (Lk k)
  choose T2 hT2 using fun k : ℕ => hdec (2 * Lk k)⁻¹ (inv_pos.mpr (by positivity))
  let S : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, (|T1 (j + 1)| + |T2 (j + 1)|)
  have hSm : Monotone S := fun j k hjk => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hjk) (fun _ _ _ => by positivity)
  have hS0 : ∀ k, 0 ≤ S k := fun k => Finset.sum_nonneg fun _ _ => by positivity
  have hST : ∀ j, |T1 (j + 1)| + |T2 (j + 1)| ≤ S (j + 1) := fun j =>
    Finset.single_le_sum (f := fun j => |T1 (j + 1)| + |T2 (j + 1)|) (fun _ _ => by positivity)
      (Finset.self_mem_range_succ j)
  let τ : ℕ → ℝ := fun k => s - 1 + k + S k
  have hτge : ∀ k, s - 1 + k ≤ τ k := fun k => by simp only [τ]; linarith [hS0 k]
  have hT1τ : ∀ j, T1 (j + 1) ≤ τ (j + 1) := fun j => by
    simp only [τ]; push_cast
    linarith [le_abs_self (T1 (j + 1)), abs_nonneg (T2 (j + 1)), hST j]
  have hT2τ : ∀ j, T2 (j + 1) ≤ τ (j + 1) := fun j => by
    simp only [τ]; push_cast
    linarith [le_abs_self (T2 (j + 1)), abs_nonneg (T1 (j + 1)), hST j]
  let N : ℝ → ℕ := fun t => ⌈t - s + 1⌉₊
  have hN : ∀ k t, τ k < t → k ≤ N t := fun k t h => by
    have h1 : (k : ℝ) ≤ ⌈t - s + 1⌉₊ := by linarith [hτge k, Nat.le_ceil (t - s + 1)]
    exact_mod_cast h1
  let κ : ℝ → ℕ := fun t => Nat.findGreatest (fun k => τ k < t) (N t)
  have hτ0 : ∀ t, s ≤ t → τ 0 < t := fun t ht => by simp [τ, S]; linarith
  have hspec : ∀ t, s ≤ t → τ (κ t) < t := fun t ht =>
    Nat.findGreatest_spec (P := fun k => τ k < t) (Nat.zero_le _) (hτ0 t ht)
  have hle : ∀ k t, τ k < t → k ≤ κ t := fun k t h => Nat.le_findGreatest (hN k t h) h
  refine ⟨fun t => Lk (κ t), ⋃ k, Ioi (τ k) ×ˢ B (Lk k),
    isOpen_iUnion fun k => isOpen_Ioi.prod (hBopen (Lk k)), ?_,
    fun t => hLk _, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    simp only [mem_iUnion, mem_prod, mem_Ioi]
    constructor
    · rintro ⟨k, hk, hx⟩
      exact hBmono (hLkm (hle k t hk)) hx
    · intro hx; exact ⟨κ t, hspec t ht, hx⟩
  · intro s' hs' t ht hst
    exact hLkm (hle _ t ((hspec s' hs').trans_le hst))
  · intro M
    refine ⟨τ ⌈M⌉₊ + 1, fun t hT _ => ?_⟩
    have hk := hle ⌈M⌉₊ t (by linarith)
    have h1 : (⌈M⌉₊ : ℝ) ≤ κ t := by exact_mod_cast hk
    simp only [Lk]; linarith [Nat.le_ceil M]
  · intro t ht
    have hat := hpos t ht
    change Lk (κ t) ≤ (2 * a t)⁻¹
    rcases Nat.eq_zero_or_pos (κ t) with h0 | hpos'
    · rw [h0]; simp only [Lk, Nat.cast_zero, add_zero]
      exact inv_anti₀ (by positivity) (by linarith [hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht])
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos')
      have hj' : κ t = j + 1 := by simpa [Nat.succ_eq_add_one] using hj
      have hτj : τ (j + 1) < t := by simpa [hj'] using hspec t ht
      have h2 := hT2 (j + 1) t (by linarith [hT2τ j])
      rw [hj', le_inv_comm₀ (hLk _) (by positivity)]
      rw [mul_inv] at h2
      linarith
  · refine ⟨τ 1 + 1, fun t hT ht => ?_⟩
    have h1 : 1 ≤ κ t := hle 1 t (by linarith)
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one h1))
    have hj' : κ t = j + 1 := by simpa [Nat.succ_eq_add_one] using hj
    have hτj : τ (j + 1) < t := by simpa [hj'] using hspec t ht
    simp only
    rw [hj']
    exact hT1 (j + 1) t (by linarith [hT1τ j])

end DifferentialGeometry.Analysis.ParameterSelection
