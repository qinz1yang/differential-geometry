module

public import DifferentialGeometry.Analysis.Calculus.MonotoneLineSection

@[expose] public section

set_option autoImplicit false
open Set

namespace DifferentialGeometry.Analysis

theorem exists_edge_cloud_section {X : Type*} [TopologicalSpace X] (j : ℝ → X) (η t : X → ℝ)
    (B : Set X) {Δ μ : ℝ} (hΔ : 0 < Δ) (hμ : 2 * μ < 1 / 100)
    (hj : ContinuousOn j (Icc (-(89 / 10 * Δ)) (89 / 10 * Δ)))
    (hφ : ContinuousOn (η ∘ j) (Icc (-(89 / 10 * Δ)) (89 / 10 * Δ)))
    (hderiv : ∀ a ∈ Ioo (-(89 / 10 * Δ)) (89 / 10 * Δ), 0 < deriv (η ∘ j) a)
    (hlo : |η (j (-(89 / 10 * Δ))) - (-(89 / 10 * Δ))| < 2 * μ * Δ)
    (hhi : |η (j (89 / 10 * Δ)) - 89 / 10 * Δ| < 2 * μ * Δ)
    (hheight : ∀ a ∈ Icc (-(89 / 10 * Δ)) (89 / 10 * Δ),
      0 ≤ t (j a) ∧ t (j a) < Δ / 100 ∧ j a ∈ B) :
    ∃ s : ℝ → X, ContinuousOn s (Icc (-(17 / 2 * Δ)) (17 / 2 * Δ)) ∧
      ∀ a ∈ Icc (-(17 / 2 * Δ)) (17 / 2 * Δ),
        η (s a) = a ∧ 0 ≤ t (s a) ∧ t (s a) < Δ / 100 ∧ s a ∈ B := by
  have hμΔ : 2 * μ * Δ < Δ / 100 := by nlinarith
  have hl := (abs_lt.mp hlo).2
  have hh := (abs_lt.mp hhi).1
  obtain ⟨s, hs, hsec⟩ := exists_continuousOn_section_of_deriv_pos j η
    (p := -(89 / 10 * Δ)) (q := 89 / 10 * Δ) (u := -(17 / 2 * Δ)) (v := 17 / 2 * Δ)
    (by linarith) hj hφ hderiv (by linarith) (by linarith)
  refine ⟨s, hs, fun a ha => ?_⟩
  obtain ⟨hηs, b, hb, hjb⟩ := hsec a ha
  obtain ⟨h1, h2, h3⟩ := hheight b hb
  rw [← hjb]
  exact ⟨hjb ▸ hηs, h1, h2, h3⟩

end DifferentialGeometry.Analysis
