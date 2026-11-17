module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.PoincareDisk

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Complex

theorem injective_fderiv_of_hasDerivAt {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z)
    (hne : f' ≠ 0) : Function.Injective (fderiv ℝ f z) := by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  intro u v huv
  have h' : u * f' = v * f' := by simpa using huv
  exact mul_right_cancel₀ hne h'

theorem injective_fderiv_comp_poincareDisk {g : ℂ → ℂ} {p : ℂ} {d : ℂ} (hd : d ≠ 0)
    (hg : HasDerivAt g d (Complex.poincareDisk p)) :
    Function.Injective (fderiv ℝ (g ∘ Complex.poincareDisk) p) := by
  rw [fderiv_comp p (hg.hasFDerivAt.restrictScalars ℝ).differentiableAt
    ((Complex.contDiff_poincareDisk.differentiable (by simp)) p)]
  exact (injective_fderiv_of_hasDerivAt hg hd).comp (Complex.fderiv_poincareDisk_injective p)

end DifferentialGeometry.Analysis.Complex
