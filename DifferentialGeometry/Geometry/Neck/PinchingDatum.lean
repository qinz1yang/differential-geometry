module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import DifferentialGeometry.Analysis.Pinching.Admissible

@[expose] public section

noncomputable section

open DifferentialGeometry.Analysis

namespace DifferentialGeometry.RicciFlow.Perelman

theorem AdmissiblePinchingFunction.two_mul_add {Phi : ℝ → ℝ}
    (hPhi : AdmissiblePinchingFunction Phi) :
    AdmissiblePinchingFunction (fun s => 2 * Phi s + 2 * Phi 0) := by
  have h2 : AdmissiblePinchingFunction (fun s => 2 * Phi s) :=
    { contDiff := ContDiff.mul contDiff_const hPhi.contDiff
      pos := fun s => by have := hPhi.pos s; positivity
      mono := fun a b hab => by
        have := hPhi.mono hab
        dsimp only
        linarith
      quotientAntitoneOn := by
        intro a ha b hb hab
        have h1 := hPhi.quotientAntitoneOn ha hb hab
        dsimp only at h1 ⊢
        rw [mul_div_assoc, mul_div_assoc]
        linarith
      quotientTendsto := by
        have heq : (fun s : ℝ => 2 * Phi s / s) = fun s : ℝ => 2 * (Phi s / s) := by
          funext s
          rw [mul_div_assoc]
        rw [heq]
        simpa using hPhi.quotientTendsto.const_mul 2 }
  exact DifferentialGeometry.Analysis.AdmissiblePinchingFunction.add_const h2 (by have := hPhi.pos 0; positivity)

end DifferentialGeometry.RicciFlow.Perelman
