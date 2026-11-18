module

public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem eventually_forall_le_of_tendsto_zero_of_le
    {f : ℝ → ℝ} {a : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (ha : Tendsto a atTop atTop) :
    ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ k in atTop, ∀ x : ℝ, a k ≤ x → f x ≤ epsilon := by
  intro epsilon hepsilon
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hf.eventually (eventually_le_nhds hepsilon))
  filter_upwards [ha.eventually_ge_atTop T] with k hk x hx
  exact hT x (hk.trans hx)

theorem eventually_le_of_tendsto_zero_of_le
    {f : ℝ → ℝ} {a x : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (ha : Tendsto a atTop atTop)
    (hx : ∀ k, a k ≤ x k) :
    ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ k in atTop, f (x k) ≤ epsilon := by
  intro epsilon hepsilon
  filter_upwards [eventually_forall_le_of_tendsto_zero_of_le hf ha epsilon hepsilon] with k hk
  exact hk (x k) (hx k)

theorem condForm_comp {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {A B : ℕ → Prop}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → (∀ᶠ n in map φ atTop, A n) → ∀ᶠ n in map φ atTop, B n) :
    ∀ φ : ℕ → ℕ, StrictMono φ → (∀ᶠ m in map φ atTop, A (ψ m)) →
      ∀ᶠ m in map φ atTop, B (ψ m) := by
  intro φ hφ hA
  have h1 : ∀ᶠ n in map (ψ ∘ φ) atTop, A n := by
    rw [← Filter.map_map]
    exact Filter.eventually_map.2 hA
  have h2 := h (ψ ∘ φ) (hψ.comp hφ) h1
  rw [← Filter.map_map] at h2
  exact Filter.eventually_map.1 h2

theorem add_two_le_comp {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {m : ℕ → ℕ}
    (h : ∀ n : ℕ, n + 2 ≤ m n) : ∀ i : ℕ, i + 2 ≤ m (ψ i) := fun i =>
  (Nat.add_le_add_right (hψ.id_le i) 2).trans (h (ψ i))

theorem le_one_div_succ_comp {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {a : ℕ → ℝ}
    (h : ∀ n : ℕ, a n ≤ 1 / ((n : ℝ) + 1)) : ∀ i : ℕ, a (ψ i) ≤ 1 / ((i : ℝ) + 1) := fun i =>
  (h (ψ i)).trans (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr (hψ.id_le i)) 1))

theorem succ_le_comp {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {a : ℕ → ℝ}
    (h : ∀ n : ℕ, (n : ℝ) + 1 ≤ a n) : ∀ i : ℕ, (i : ℝ) + 1 ≤ a (ψ i) := fun i =>
  (add_le_add_left (Nat.cast_le.mpr (hψ.id_le i)) 1).trans (h (ψ i))

theorem succ_lt_comp {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {R : ℕ → ℝ}
    (h : ∀ n : ℕ, (n : ℝ) + 1 < R n) : ∀ i : ℕ, (i : ℝ) + 1 < R (ψ i) := fun i =>
  (add_le_add_left (Nat.cast_le.mpr (hψ.id_le i)) 1).trans_lt (h (ψ i))

theorem succ_mul_max_le_comp {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (i : ℕ) (q : ℝ) :
    ((i : ℝ) + 1) * max ((i : ℝ) + 1) q ≤ ((ψ i : ℝ) + 1) * max ((ψ i : ℝ) + 1) q := by
  have h1 : (i : ℝ) + 1 ≤ (ψ i : ℝ) + 1 := add_le_add_left (Nat.cast_le.mpr (hψ.id_le i)) 1
  have h0 : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
  exact mul_le_mul h1 (max_le_max h1 le_rfl) (h0.trans (le_max_left _ _)) (h0.trans h1)

theorem scaleK_comp {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {Q s : ℕ → ℝ}
    (h : ∀ n : ℕ, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) ≤ s n) :
    ∀ i : ℕ, ((i : ℝ) + 1) * max ((i : ℝ) + 1) (Q (ψ i)) ≤ s (ψ i) := fun i =>
  (succ_mul_max_le_comp hψ i (Q (ψ i))).trans (h (ψ i))

theorem tendsto_comp {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {f : ℕ → ℝ}
    (h : Tendsto f atTop atTop) : Tendsto (fun i => f (ψ i)) atTop atTop :=
  h.comp hψ.tendsto_atTop

end DifferentialGeometry.Analysis
