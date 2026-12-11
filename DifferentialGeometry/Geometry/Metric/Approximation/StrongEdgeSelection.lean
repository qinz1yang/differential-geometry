module

public import DifferentialGeometry.Topology.MetricSpace.LipschitzBallSelection

public section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Metric.Approximation

variable {X : Type*} [MetricSpace X]

theorem exists_finite_strong_edge_selection_of_compact_envelope
    {K E N W : Set X} (hK : IsCompact K) (hEK : E ⊆ K) {ρ : X → ℝ} {Λ : NNReal} {Δ : ℝ}
    (hρ : LipschitzWith Λ ρ) (hρpos : ∀ x, 0 < ρ x) (hΔ : 1 ≤ Δ)
    (hsmall : (Λ : ℝ) * Δ ≤ 1 / 100)
    (hN : ∀ p ∈ N, ∃ q ∈ E, dist p q < Δ * ρ q) (hW : ∀ p ∈ W, ∃ q ∈ E, dist p q < ρ q) :
    ∃ I : Set X, I ⊆ E ∧ I.Finite ∧ I.PairwiseDisjoint (fun i => ball i (Δ * ρ i / 3)) ∧
      (∀ p ∈ N ∪ W, ∃ i ∈ I, dist p i < 2 * Δ * ρ i) ∧
      ∀ q ∈ E, ∃ i ∈ I, dist q i < Δ * ρ i := by
  have hΔpos : 0 < Δ := by linarith
  obtain ⟨I, hIE, hfin, hdisj, hcov⟩ :=
    Metric.exists_finite_disjoint_lipschitz_scale_selection_of_compact_envelope hK hEK hρ hρpos
      hΔpos hsmall
  refine ⟨I, hIE, hfin, hdisj, ?_, ?_⟩
  · have hnear (p : X) (q : X) (hq : q ∈ E) (hpq : dist p q < Δ * ρ q) :
        ∃ i ∈ I, dist p i < 2 * Δ * ρ i := by
      obtain ⟨i, hi, _, _, hball⟩ := hcov q hq
      exact ⟨i, hi, hball hpq⟩
    rintro p (hp | hp)
    · obtain ⟨q, hq, hpq⟩ := hN p hp
      exact hnear p q hq hpq
    · obtain ⟨q, hq, hpq⟩ := hW p hp
      exact hnear p q hq (hpq.trans_le (le_mul_of_one_le_left (hρpos q).le hΔ))
  · intro q hq
    obtain ⟨i, hi, hd, _, _⟩ := hcov q hq
    refine ⟨i, hi, hd.trans_le ?_⟩
    have := mul_pos hΔpos (hρpos i)
    nlinarith

theorem exists_finite_strong_edge_selection [CompactSpace X] {E N W : Set X} {ρ : X → ℝ}
    {Λ : NNReal} {Δ : ℝ} (hρ : LipschitzWith Λ ρ) (hρpos : ∀ x, 0 < ρ x) (hΔ : 1 ≤ Δ)
    (hsmall : (Λ : ℝ) * Δ ≤ 1 / 100)
    (hN : ∀ p ∈ N, ∃ q ∈ E, dist p q < Δ * ρ q) (hW : ∀ p ∈ W, ∃ q ∈ E, dist p q < ρ q) :
    ∃ I : Set X, I ⊆ E ∧ I.Finite ∧ I.PairwiseDisjoint (fun i => ball i (Δ * ρ i / 3)) ∧
      (∀ p ∈ N ∪ W, ∃ i ∈ I, dist p i < 2 * Δ * ρ i) ∧
      ∀ q ∈ E, ∃ i ∈ I, dist q i < Δ * ρ i := by
  exact exists_finite_strong_edge_selection_of_compact_envelope
    (K := univ) (E := E) (N := N) (W := W) isCompact_univ (subset_univ E) hρ hρpos hΔ hsmall
    hN hW

end DifferentialGeometry.Geometry.Metric.Approximation
