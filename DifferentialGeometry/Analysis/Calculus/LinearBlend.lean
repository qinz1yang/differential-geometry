module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

theorem scaleBlend_hasFDerivAt {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ℓ : H →L[ℝ] ℝ) (a : H → H) (ψ : H → ℝ) {y : H} (ha : DifferentiableAt ℝ a y)
    (hψ : DifferentiableAt ℝ ψ y) :
    DifferentiableAt ℝ (fun z => ℓ z + ψ z * (ℓ (a z) - ℓ z)) y ∧
      ∀ w, fderiv ℝ (fun z => ℓ z + ψ z * (ℓ (a z) - ℓ z)) y w =
        (1 - ψ y) * ℓ w + ψ y * ℓ (fderiv ℝ a y w) + fderiv ℝ ψ y w * (ℓ (a y) - ℓ y) := by
  have h1 : HasFDerivAt (fun z => ℓ (a z)) (ℓ.comp (fderiv ℝ a y)) y :=
    ℓ.hasFDerivAt.comp y ha.hasFDerivAt
  have h2 : HasFDerivAt (fun z => ℓ (a z) - ℓ z) (ℓ.comp (fderiv ℝ a y) - ℓ) y :=
    h1.sub ℓ.hasFDerivAt
  have h4 : HasFDerivAt (fun z => ℓ z + ψ z * (ℓ (a z) - ℓ z))
      (ℓ + (ψ y • (ℓ.comp (fderiv ℝ a y) - ℓ) + (ℓ (a y) - ℓ y) • fderiv ℝ ψ y)) y :=
    ℓ.hasFDerivAt.add (hψ.hasFDerivAt.mul h2)
  refine ⟨h4.differentiableAt, fun w => ?_⟩
  rw [h4.fderiv]
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    smul_eq_mul]
  ring

end DifferentialGeometry.Analysis
