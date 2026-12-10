module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Collapse

section Generic

variable {M H I : Type*} [PseudoMetricSpace H]

theorem scale_ratio_of_any_preimages (f : M → H) (ρ : M → ℝ) (marker : I → H → ℝ)
    (R : I → ℝ) (hR : ∀ i, 0 < R i) (hLip : ∀ i, LipschitzWith 1 (marker i))
    (hAS : ∀ i p, 0 < marker i (f p) → 3 * R i / 4 ≤ ρ p ∧ ρ p ≤ 5 * R i / 4)
    {σ L' : ℝ} (hσ : 0 ≤ σ) (hL' : 0 ≤ L') (hLσ : L' * σ ≤ 1 / 5) {p q : M} {i j : I}
    (hi : marker i (f p) = R i) (hj : marker j (f q) = R j)
    (hd : dist (f q) (f p) ≤ L' * max (σ * ρ q) (σ * ρ p)) :
    (3 / 5 : ℝ) * ρ p ≤ ρ q ∧ ρ q ≤ (5 / 3 : ℝ) * ρ p := by
  have hp := hAS i p (by rw [hi]; exact hR i)
  have hq := hAS j q (by rw [hj]; exact hR j)
  have hshort : ∀ k, R i ≤ R k → R j ≤ R k → dist (f q) (f p) ≤ R k / 4 := by
    intro k hik hjk
    have hmax : max (σ * ρ q) (σ * ρ p) ≤ σ * (5 * R k / 4) :=
      max_le (mul_le_mul_of_nonneg_left (by linarith [hq.2]) hσ)
        (mul_le_mul_of_nonneg_left (by linarith [hp.2]) hσ)
    calc dist (f q) (f p) ≤ L' * (σ * (5 * R k / 4)) :=
          hd.trans (mul_le_mul_of_nonneg_left hmax hL')
      _ = (L' * σ) * (5 * R k / 4) := by ring
      _ ≤ 1 / 5 * (5 * R k / 4) := mul_le_mul_of_nonneg_right hLσ (by linarith [hR k])
      _ = R k / 4 := by ring
  have hcommon : ∃ k, 3 * R k / 4 ≤ ρ p ∧ ρ p ≤ 5 * R k / 4 ∧
      3 * R k / 4 ≤ ρ q ∧ ρ q ≤ 5 * R k / 4 := by
    rcases le_total (R j) (R i) with hji | hij
    · have hd' := hshort i le_rfl hji
      have hm := (hLip i).dist_le_mul (f q) (f p)
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at hm
      have hpos : 0 < marker i (f q) := by
        have := (abs_le.mp hm).1
        linarith [hR i]
      exact ⟨i, hp.1, hp.2, hAS i q hpos⟩
    · have hd' := hshort j hij le_rfl
      have hm := (hLip j).dist_le_mul (f q) (f p)
      rw [NNReal.coe_one, one_mul, Real.dist_eq] at hm
      have hpos : 0 < marker j (f p) := by
        have := (abs_le.mp hm).2
        linarith [hR j]
      exact ⟨j, (hAS j p hpos).1, (hAS j p hpos).2, hq.1, hq.2⟩
  obtain ⟨k, h1, h2, h3, h4⟩ := hcommon
  constructor <;> linarith [hR k]

end Generic

end DifferentialGeometry.Geometry.Collapse
