module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

theorem window_cover {Φ : ℝ → Prop} {t D β : ℝ} (hβ : 0 < β) {N : ℕ} (hN0 : 0 < N)
    (hN : D ≤ N * β)
    (hseg : ∀ j : ℕ, j < N → ∀ v : ℝ, t - (j + 1) * β ≤ v → v ≤ t - j * β → Φ v) :
    ∀ v : ℝ, t - D ≤ v → v ≤ t → Φ v := by
  intro v hv1 hv2
  have hx0 : 0 ≤ (t - v) / β := div_nonneg (by linarith) hβ.le
  have hxN : (t - v) / β ≤ N := by
    rw [div_le_iff₀ hβ]
    linarith
  by_cases hfl : ⌊(t - v) / β⌋₊ < N
  · refine hseg _ hfl v ?_ ?_
    · have h := Nat.lt_floor_add_one ((t - v) / β)
      have h' : t - v < (⌊(t - v) / β⌋₊ + 1) * β := by
        rwa [div_lt_iff₀ hβ] at h
      linarith
    · have h := Nat.floor_le hx0
      have h' : ⌊(t - v) / β⌋₊ * β ≤ t - v := by
        rwa [le_div_iff₀ hβ] at h
      linarith
  · have hge : (N : ℝ) ≤ (t - v) / β := by
      have h := Nat.floor_le hx0
      have h2 : (N : ℝ) ≤ ⌊(t - v) / β⌋₊ := by exact_mod_cast not_lt.mp hfl
      linarith
    have heq : t - v = N * β := by
      have h1 : N * β ≤ t - v := by rwa [le_div_iff₀ hβ] at hge
      have h2 : t - v ≤ N * β := by rwa [div_le_iff₀ hβ] at hxN
      linarith
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    refine hseg M (Nat.lt_succ_self M) v ?_ ?_
    · push_cast at heq ⊢
      linarith
    · push_cast at heq
      have : 0 ≤ β := hβ.le
      nlinarith

theorem window_cover_one {Φ : ℝ → Prop} {t D β : ℝ} (hβ : 0 < β) (hD : D ≤ β)
    (hshort : ∀ v : ℝ, t - β ≤ v → v ≤ t → Φ v) :
    ∀ v : ℝ, t - D ≤ v → v ≤ t → Φ v :=
  window_cover hβ Nat.one_pos (by simpa using hD) fun j hj v h1 h2 => by
    obtain rfl : j = 0 := by omega
    exact hshort v (by simpa using h1) (by simpa using h2)

theorem ode_budget_geometric {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    ∑ j ∈ Finset.range N, β / 2 ^ j < 2 * β := by
  have h : ∑ j ∈ Finset.range N, β / 2 ^ j = β * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
  rw [h]
  have hs : ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j = 2 * (1 - (1 / 2) ^ N) := by
    rw [geom_sum_eq (by norm_num)]
    field_simp
    ring
  have hp : 0 < ((1 : ℝ) / 2) ^ N := pow_pos (by norm_num) N
  rw [hs]
  nlinarith

end DifferentialGeometry.RicciFlow.Surgery.Topology
