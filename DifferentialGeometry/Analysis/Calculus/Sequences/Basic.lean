module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Calculus.Sequences

open Filter

open scoped Topology

theorem eventually_of_eventually_add (P : ℕ → Prop) {N : ℕ}
    (h : ∀ᶠ k : ℕ in atTop, P (N + k)) :
    ∀ᶠ k : ℕ in atTop, P k := by
  obtain ⟨k0, hk0⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨N + k0, fun k hk => ?_⟩
  have hNk : N ≤ k := by omega
  have : P (N + (k - N)) := hk0 (k - N) (by omega)
  rwa [Nat.add_sub_cancel' hNk] at this

theorem sum_range_one_div_sqrt_mul_lt {D Q : Real} (hD : 1 < D) (hQ : 0 < Q) (n : ℕ) :
    ∑ k ∈ Finset.range n, 1 / Real.sqrt (D ^ k * Q) <
      1 / Real.sqrt Q * (1 - 1 / Real.sqrt D)⁻¹ := by
  have hDpos : 0 < D := lt_trans zero_lt_one hD
  have hupos : 0 < (Real.sqrt D)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hDpos)
  have hult : (Real.sqrt D)⁻¹ < 1 := by
    rw [inv_lt_one₀ (Real.sqrt_pos.2 hDpos)]
    simpa using Real.sqrt_lt_sqrt (by norm_num) hD
  have hterm : ∀ k : ℕ, (Real.sqrt (D ^ k * Q))⁻¹ =
      (Real.sqrt Q)⁻¹ * (Real.sqrt D)⁻¹ ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hpow : D ^ (k + 1) * Q = D * (D ^ k * Q) := by ring
      rw [hpow, Real.sqrt_mul hDpos.le, mul_inv, ih, pow_succ]
      ring
  have hgeom : (∑ k ∈ Finset.range n, (Real.sqrt D)⁻¹ ^ k) <
      (1 - (Real.sqrt D)⁻¹)⁻¹ := by
    have hne : (1 : Real) - (Real.sqrt D)⁻¹ ≠ 0 := by linarith
    have hmul := geom_sum_mul_neg (Real.sqrt D)⁻¹ n
    have hsum_eq : (∑ k ∈ Finset.range n, (Real.sqrt D)⁻¹ ^ k) =
        (1 - (Real.sqrt D)⁻¹ ^ n) / (1 - (Real.sqrt D)⁻¹) := by
      rw [eq_div_iff hne]
      exact hmul
    have hlt : 1 - (Real.sqrt D)⁻¹ ^ n < 1 := by
      have hp := pow_pos hupos n
      linarith
    have hpos : 0 < 1 - (Real.sqrt D)⁻¹ := by linarith
    have hconv : (1 - (Real.sqrt D)⁻¹)⁻¹ = 1 / (1 - (Real.sqrt D)⁻¹) :=
      (one_div (1 - (Real.sqrt D)⁻¹)).symm
    rw [hsum_eq, hconv]
    exact div_lt_div_of_pos_right hlt hpos
  have hmain : ∑ k ∈ Finset.range n, (Real.sqrt (D ^ k * Q))⁻¹ <
      (Real.sqrt Q)⁻¹ * (1 - (Real.sqrt D)⁻¹)⁻¹ :=
    calc ∑ k ∈ Finset.range n, (Real.sqrt (D ^ k * Q))⁻¹
        = ∑ k ∈ Finset.range n, (Real.sqrt Q)⁻¹ * (Real.sqrt D)⁻¹ ^ k :=
          Finset.sum_congr rfl fun k _ => hterm k
      _ = (Real.sqrt Q)⁻¹ * ∑ k ∈ Finset.range n, (Real.sqrt D)⁻¹ ^ k :=
          (Finset.mul_sum _ _ _).symm
      _ < (Real.sqrt Q)⁻¹ * (1 - (Real.sqrt D)⁻¹)⁻¹ :=
          mul_lt_mul_of_pos_left hgeom (inv_pos.2 (Real.sqrt_pos.2 hQ))
  simpa only [one_div] using hmain

end DifferentialGeometry.Analysis.Calculus.Sequences
