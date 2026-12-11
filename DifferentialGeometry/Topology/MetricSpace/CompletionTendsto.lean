module

public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.MetricSpace.Completion

public section

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem tendsto_completion_of_floor_layered_map
    {A M : Type*} [MetricSpace M] (e : UniformSpace.Completion M)
    (P : ℕ → A × ℝ → M) (Q : A × ℝ → M) (D : ℕ → Set M)
    (t : ℕ → ℝ) (B : ℝ) (ht : Tendsto t atTop (𝓝 0))
    (hD : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) = D n)
    (hbound : ∀ n x, x ∈ D n →
      dist (x : UniformSpace.Completion M) e < B * t (n + 1))
    (hformula : ∀ a s, 0 < s →
      Q (a, s) = P ⌊s⌋₊ (a, s - (⌊s⌋₊ : ℝ))) :
    ∀ delta, 0 < delta → ∀ᶠ s in atTop,
      ∀ a, dist (Q (a, s) : UniformSpace.Completion M) e < delta := by
  intro delta hdelta
  have hbt : Tendsto (fun n : ℕ => B * t (n + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (ht.comp (tendsto_add_atTop_nat 1)).const_mul B
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hbt.eventually_lt_const hdelta)
  refine eventually_atTop.mpr ⟨max (N : ℝ) 1, ?_⟩
  intro s hs
  have hspos : 0 < s := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hs)
  have hNs : (N : ℝ) ≤ s := le_trans (le_max_left _ _) hs
  let n := ⌊s⌋₊
  have hNn : N ≤ n := Nat.le_floor hNs
  have hsrc : s - (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le hspos.le),
      by linarith [Nat.lt_floor_add_one s]⟩
  intro a
  rw [hformula a s hspos]
  have hmem : P n (a, s - (n : ℝ)) ∈ D n := by
    rw [← hD n]
    exact mem_image_of_mem _ ⟨mem_univ _, hsrc⟩
  exact (hbound n _ hmem).trans
    (hN n hNn)

end DifferentialGeometry.Topology

end
