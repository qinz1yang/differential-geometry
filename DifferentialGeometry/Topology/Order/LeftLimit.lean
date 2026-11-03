module

public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

open Set Filter
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Topology

theorem le_mul_add_of_tendsto_left
    {d : ℝ → ℝ≥0∞} {v τ : ℝ} (hvτ : v < τ)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) {c : ℝ≥0∞}
    (hslab : ∀ s, v < s → s < τ →
      d v ≤ d s + ENNReal.ofReal (Λ * (s - v)))
    (hlim : ∀ ε > 0, ∀ᶠ s in 𝓝[<] τ,
      d s ≤ c * d τ + ENNReal.ofReal ε) :
    d v ≤ c * d τ + ENNReal.ofReal (Λ * (τ - v)) := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hfin
  have hε' : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  obtain ⟨s, hs1, hs2⟩ :=
    ((hlim (ε : ℝ) hε').and (Ioo_mem_nhdsLT hvτ)).exists
  have hvs : v < s := hs2.1
  have hst : s < τ := hs2.2
  have hsl := hslab s hvs hst
  have hdrift : ENNReal.ofReal (Λ * (s - v)) ≤ ENNReal.ofReal (Λ * (τ - v)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith) hΛ)
  calc d v ≤ d s + ENNReal.ofReal (Λ * (s - v)) := hsl
    _ ≤ (c * d τ + ENNReal.ofReal (ε : ℝ)) + ENNReal.ofReal (Λ * (s - v)) :=
      add_le_add hs1 le_rfl
    _ ≤ (c * d τ + ENNReal.ofReal (ε : ℝ)) + ENNReal.ofReal (Λ * (τ - v)) :=
      add_le_add le_rfl hdrift
    _ = c * d τ + ENNReal.ofReal (Λ * (τ - v)) + ε := by
      rw [ENNReal.ofReal_coe_nnreal, add_right_comm]

end DifferentialGeometry.Topology
