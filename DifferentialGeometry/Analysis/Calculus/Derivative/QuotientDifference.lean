module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem edgeHeight_quotient_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q S B : E → ℝ} {x : E} {dp dq dS dB : E →L[ℝ] ℝ} (hp : HasFDerivAt p dp x)
    (hq : HasFDerivAt q dq x) (hS : HasFDerivAt S dS x) (hB : HasFDerivAt B dB x)
    (hq0 : q x ≠ 0) (hS0 : S x ≠ 0) :
    HasFDerivAt (fun y => B y / S y - p y / q y)
      ((S x)⁻¹ • (dB - dp) + ((S x)⁻¹ - (q x)⁻¹) • dp - (B x / S x / S x) • dS +
        (p x / q x / q x) • dq) x := by
  have hSi : HasFDerivAt (fun y => (S y)⁻¹) ((-(S x ^ 2)⁻¹) • dS) x :=
    (hasDerivAt_inv hS0).comp_hasFDerivAt x hS
  have hqi : HasFDerivAt (fun y => (q y)⁻¹) ((-(q x ^ 2)⁻¹) • dq) x :=
    (hasDerivAt_inv hq0).comp_hasFDerivAt x hq
  have h := (hB.mul hSi).sub (hp.mul hqi)
  have hfun : (fun y => B y / S y - p y / q y) = (fun y => B y * (S y)⁻¹ - p y * (q y)⁻¹) := by
    funext y
    rw [div_eq_mul_inv, div_eq_mul_inv]
  rw [hfun]
  convert h using 1
  ext v
  simp
  field_simp
  ring

end DifferentialGeometry.Analysis
