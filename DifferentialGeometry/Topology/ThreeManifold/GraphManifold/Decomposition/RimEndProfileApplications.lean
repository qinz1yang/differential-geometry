module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimEndProfile

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem exists_sinEndProfile :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ l, 0 < l → l ≤ l₀ → ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ τ 0 = 0 ∧
      (∀ y ∈ Ico 0 2, 0 < deriv τ y) ∧
      ∀ y ∈ Icc 0 2, Real.sin (τ y) = l * y ∧ 0 ≤ τ y ∧ τ y < 1 :=
  exists_endProfile_rim one_pos le_rfl Real.contDiff_sin.contDiffOn Real.sin_zero
    (by rw [Real.deriv_sin, Real.cos_zero]; exact one_pos) two_pos

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
