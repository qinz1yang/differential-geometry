module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

theorem exists_affine_of_deriv_sq_eq_one
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hsq : ∀ r, (deriv ψ r) ^ 2 = 1) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ r, ψ r = ε * r + ψ 0 := by
  have hcont : Continuous (deriv ψ) := hψ.continuous_deriv_one
  have hsign : ∀ a b, deriv ψ a = deriv ψ b := by
    intro a b
    rcases (sq_eq_one_iff.mp (hsq a)) with ha | ha <;>
      rcases (sq_eq_one_iff.mp (hsq b)) with hb | hb
    · exact ha.trans hb.symm
    · exfalso
      have hz := intermediate_value_univ b a hcont
        (show (0 : ℝ) ∈ Set.Icc (deriv ψ b) (deriv ψ a) by simp [ha, hb])
      rcases hz with ⟨x, hx⟩
      have h := hsq x
      simp [hx] at h
    · exfalso
      have hz := intermediate_value_univ a b hcont
        (show (0 : ℝ) ∈ Set.Icc (deriv ψ a) (deriv ψ b) by simp [ha, hb])
      rcases hz with ⟨x, hx⟩
      have h := hsq x
      simp [hx] at h
    · exact ha.trans hb.symm
  let ε := deriv ψ 0
  have hε : ε = 1 ∨ ε = -1 := sq_eq_one_iff.mp (hsq 0)
  have hderiv : ∀ r, deriv ψ r = deriv (fun r : ℝ => ε * r + ψ 0) r := by
    intro r
    rw [hsign r 0]
    simp [ε]
  refine ⟨ε, hε, ?_⟩
  have heq : ψ = (fun r : ℝ => ε * r + ψ 0) := by
    apply eq_of_fderiv_eq (hψ.differentiable (by decide)) (by fun_prop)
      (fun r => ?_) 0 (by simp)
    rw [← toSpanSingleton_deriv, ← toSpanSingleton_deriv, hderiv r]
  exact congrFun heq

end DifferentialGeometry.Analysis
