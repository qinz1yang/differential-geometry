module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import DifferentialGeometry.Analysis.Calculus.Deriv.SecantDerivative

@[expose] public section

set_option autoImplicit false
open Set

namespace DifferentialGeometry.Geometry.Collapse.BoundaryCloud

theorem abs_deriv_sub_slope_le {f f' f'' : ℝ → ℝ} {K ℓ : ℝ} (hℓ : 0 < ℓ)
    (hf : ∀ t ∈ Icc 0 ℓ, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ Icc 0 ℓ, HasDerivAt f' (f'' t) t)
    (hK : ∀ t ∈ Icc 0 ℓ, |f'' t| ≤ K) : |f' 0 - (f ℓ - f 0) / ℓ| ≤ K * ℓ / 2 := by
  have h := DifferentialGeometry.Analysis.norm_deriv_sub_secant_le (F := ℝ) hℓ hf hf'
    (fun t ht => by simpa [Real.norm_eq_abs] using hK t ht)
  simpa [Real.norm_eq_abs, div_eq_inv_mul, smul_eq_mul, mul_comm] using h

end DifferentialGeometry.Geometry.Collapse.BoundaryCloud
