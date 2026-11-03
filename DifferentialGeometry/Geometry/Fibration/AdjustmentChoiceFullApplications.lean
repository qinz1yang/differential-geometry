module

public import DifferentialGeometry.Geometry.Fibration.AdjustmentChoiceFull

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter

namespace DifferentialGeometry.Geometry.Collapse

theorem exists_chain_scale_parameters (Kj : ℕ) {ν cadj : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    (hcadj : 0 < cadj) :
    ∃ (Ξ : Fin 3 → ℝ → ℝ) (c Γ S eg : Fin 3 → ℝ),
      ((∀ j, S j ≤ Ξ j (Γ j) / 10000) ∧ c 2 < min cadj (min (1 / 1000) (1 / 512))) ∧
      (∀ j, 0 < S j ∧
        S j < min (1 / 2) (min (Ξ j (Γ j) / 10000) (Γ j / 200)) ∧
        0 < eg j ∧
        eg j < min (1 / 100) (min (Γ j * S j / 100) (min (S j / 1000)
          (1 / (200 * gafGraphOmega)))) ∧
        2 * eg j < 1 / (48 * gafGraphOmega)) ∧
      S 0 < Γ 0 ^ 3 / (100 * tcpGraphConst) ∧ S 1 < Γ 1 ^ 3 / (100 * egpGraphConst) ∧
      S 2 < Γ 2 ^ 3 / (100 * sgpGraphBound) := by
  obtain ⟨_, Ξ, c, Γ, S, eg, _, hj, h0, h1, h2, -, -, hc, hos, -⟩ :=
    exists_chain_parameters Kj hν hν1 hcadj
  refine ⟨Ξ, c, Γ, S, eg, ⟨fun j => (hj j).2.2.2.2.2.2.2.2.2.1.le, hc⟩, fun j => ?_, h0, h1, h2⟩
  obtain ⟨-, -, -, -, -, -, -, hS, hS2, hSΞ, hSΓ, he, he1, heΓ, heS, heΩ, -, -⟩ := hj j
  exact ⟨hS, lt_min hS2 (lt_min hSΞ hSΓ), he, lt_min he1 (lt_min heΓ (lt_min heS heΩ)),
    (hos j).2.2.1⟩

end DifferentialGeometry.Geometry.Collapse
