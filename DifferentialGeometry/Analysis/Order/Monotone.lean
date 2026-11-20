module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Notation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic

@[expose] public section

open Set

namespace DifferentialGeometry.Analysis.Order

theorem monotoneOn_inv_sq_of_antitoneOn {k : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
    {ρ : k → k} (hρ : AntitoneOn ρ (Set.Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < ρ t) :
    MonotoneOn (fun t => (ρ t ^ 2)⁻¹) (Set.Ici 0) := by
  intro a ha b hb hab
  have hle : ρ b ≤ ρ a := hρ ha hb hab
  have hsq : ρ b ^ 2 ≤ ρ a ^ 2 :=
    pow_le_pow_left₀ (hpos b hb).le hle 2
  exact inv_anti₀ (pow_pos (hpos b hb) 2) hsq

theorem inv_sq_le_of_antitoneOn {ρ : ℝ → ℝ} (hρ : AntitoneOn ρ (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < ρ t) {H Q : ℝ} (hQ : (ρ H ^ 2)⁻¹ ≤ Q) {t : ℝ} (ht0 : 0 ≤ t)
    (htH : t ≤ H) : (ρ t ^ 2)⁻¹ ≤ Q := by
  exact (monotoneOn_inv_sq_of_antitoneOn hρ hpos (mem_Ici.mpr ht0)
    (mem_Ici.mpr (ht0.trans htH)) htH).trans hQ

theorem succ_mul_max_mono {n m : ℕ} (h : n ≤ m) (Q : ℝ) :
    ((n : ℝ) + 1) * max ((n : ℝ) + 1) Q ≤ ((m : ℝ) + 1) * max ((m : ℝ) + 1) Q := by
  have h1 : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h 1
  have h0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  exact mul_le_mul h1 (max_le_max h1 le_rfl) (h0.trans (le_max_left _ _)) (h0.trans h1)

theorem gate_mono {ι : Type*} (τ : ι → ℝ) (P : ι → Prop) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ i, a ≤ τ i → P i) : ∀ i, b ≤ τ i → P i :=
  fun i hi => h i (hab.trans hi)

theorem antitoneOn_dilate {nr : ℝ → ℝ} (hanti : AntitoneOn nr (Ici 0)) :
    AntitoneOn (fun w => nr (4 * w / 3)) (Ici 0) := by
  intro a ha b hb hab
  have ha0 : (0 : ℝ) ≤ a := ha
  have hb0 : (0 : ℝ) ≤ b := hb
  exact hanti (show 4 * a / 3 ∈ Ici (0 : ℝ) from by change (0 : ℝ) ≤ 4 * a / 3; linarith)
    (show 4 * b / 3 ∈ Ici (0 : ℝ) from by change (0 : ℝ) ≤ 4 * b / 3; linarith) (by linarith)

theorem antitoneOn_max_zero_le {nr : ℝ → ℝ} (hanti : AntitoneOn nr (Ici 0)) (s : ℝ) :
    nr (max s 0) ≤ nr 0 :=
  hanti (le_refl (0 : ℝ)) (le_max_right s 0) (le_max_right s 0)

end DifferentialGeometry.Analysis.Order
