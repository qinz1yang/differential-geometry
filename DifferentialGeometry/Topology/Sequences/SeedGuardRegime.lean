module

public import Mathlib.Tactic
public import DifferentialGeometry.Topology.Sequences.GuardRegime

@[expose] public section

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace DifferentialGeometry.RicciFlow.LongTime

theorem tendsto_mul_sq_div_const_atTop {H : ℝ} (hH : 0 < H) {R r : ℕ → ℝ}
    (hr : ∀ n, 0 < r n)
    (hhigh : Tendsto (fun n => R n * r n ^ 2) atTop atTop) :
    Tendsto (fun n => R n / (H * (r n ^ 2)⁻¹)) atTop atTop := by
  have heq : (fun n => R n / (H * (r n ^ 2)⁻¹)) =
      (fun n => (R n * r n ^ 2) / H) := by
    funext n
    field_simp [hH.ne', (hr n).ne']
  rw [heq]
  exact hhigh.atTop_div_const hH

theorem seed_guard_eventually_late {nr : ℝ → ℝ}
    (hpos : ∀ s, 0 ≤ s → 0 < nr s) (hanti : AntitoneOn nr (Ici 0))
    {t r : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n)
    (hsmall : ∀ n, r n ≤ Real.sqrt (t n) / ((n : ℝ) + 1)) (B : ℝ) :
    ∀ᶠ n in atTop, nr (t n) ≤ r n → B ≤ t n :=
  DifferentialGeometry.Topology.Sequences.eventually_late_of_guard
    hpos hanti (b := fun n => (n : ℝ) + 1)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    (fun n => by positivity) ht hsmall B

theorem seed_guard_late_subsequence_or_native {nr : ℝ → ℝ}
    (hpos : ∀ s, 0 ≤ s → 0 < nr s) (hanti : AntitoneOn nr (Ici 0))
    {t r : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n)
    (hsmall : ∀ n, r n ≤ Real.sqrt (t n) / ((n : ℝ) + 1)) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, nr (t (φ n)) ≤ r (φ n)) ∧
      Tendsto (fun n => t (φ n)) atTop atTop) ∨
      ∀ᶠ n in atTop, r n < nr (t n) :=
  DifferentialGeometry.Topology.Sequences.guard_late_subsequence_or_eventually_not_guard
    hpos hanti (b := fun n => (n : ℝ) + 1)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    (fun n => by positivity) ht hsmall

end DifferentialGeometry.RicciFlow.LongTime
