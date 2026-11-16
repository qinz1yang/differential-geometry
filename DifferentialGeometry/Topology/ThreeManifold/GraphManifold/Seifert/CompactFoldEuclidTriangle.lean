module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldEuclid
public import DifferentialGeometry.Geometry.Euclidean.EuclideanTriangleGroup
public import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

end DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace DifferentialGeometry.Geometry.Euclidean.EuclidShape

open DifferentialGeometry.Geometry.Euclidean
open DifferentialGeometry.Topology.ThreeManifold.Seifert

variable (σ : EuclidShape)

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.vertexOne_re : σ.vertexOne.re = Real.sin σ.θ₂ * Real.cos σ.θ₃ := by
  simp only [vertexOne, mul_re, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.vertexOne_im : σ.vertexOne.im = Real.sin σ.θ₂ * Real.sin σ.θ₃ := by
  simp only [vertexOne, mul_im, ofReal_re, ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.norm_rotOne (z : ℂ) : ‖σ.rotOne z‖ = ‖z - σ.vertexOne‖ := by
  rw [rotOne, norm_neg, norm_mul,
    show -((σ.θ₃ : ℂ) * I) = ((-σ.θ₃ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.norm_rotTwo (z : ℂ) : ‖σ.rotTwo z‖ = ‖z - σ.vertexTwo‖ := by
  rw [rotTwo, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.abs_wallSide_sub_le (i : Fin 3) (z w : ℂ) :
    |σ.wallSide i z - σ.wallSide i w| ≤ ‖z - w‖ := by
  fin_cases i
  · change |z.im - w.im| ≤ _
    rw [← sub_im]
    exact Complex.abs_im_le_norm _
  · change |(exp ((σ.θ₃ : ℂ) * I) * conj z).im - (exp ((σ.θ₃ : ℂ) * I) * conj w).im| ≤ _
    rw [← sub_im, ← mul_sub, ← map_sub]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]
  · change |(σ.rotTwo z).im - (σ.rotTwo w).im| ≤ _
    rw [← sub_im]
    refine (Complex.abs_im_le_norm _).trans ?_
    have : σ.rotTwo z - σ.rotTwo w = -(exp ((σ.θ₂ : ℂ) * I) * (z - w)) := by
      simp only [rotTwo]; ring
    rw [this, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

end DifferentialGeometry.Geometry.Euclidean.EuclidShape

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

end DifferentialGeometry.Topology.ThreeManifold.Seifert
