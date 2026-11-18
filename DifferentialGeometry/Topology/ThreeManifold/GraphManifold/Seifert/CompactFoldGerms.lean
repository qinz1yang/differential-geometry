module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ConeFoldApex
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Subpath
public import DifferentialGeometry.Analysis.LinearAlgebra.ComplexDeterminant
public import DifferentialGeometry.Analysis.Complex.PolarJacobian
public import DifferentialGeometry.Analysis.Calculus.PolarJacobian
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import DifferentialGeometry.Analysis.Complex.ConformalJacobian
public import DifferentialGeometry.Analysis.Complex.Argument
public import DifferentialGeometry.Topology.LoopSpace.RadialLoopExtension

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex
open scoped ComplexConjugate ContDiff

namespace DifferentialGeometry.Geometry.Euclidean.EuclidShape

open DifferentialGeometry.Geometry.Euclidean
open DifferentialGeometry.Topology.ThreeManifold.Seifert

variable (σ : Geometry.Euclidean.EuclidShape)

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.hasDerivAt_rotOne (z : ℂ) : HasDerivAt σ.rotOne (-exp (-((σ.θ₃ : ℂ) * I))) z := by
  have h : HasDerivAt (fun y : ℂ => -(exp (-((σ.θ₃ : ℂ) * I)) * (y - σ.vertexOne)))
      (-(exp (-((σ.θ₃ : ℂ) * I)) * 1)) z :=
    (((hasDerivAt_id' z).sub_const σ.vertexOne).const_mul _).neg
  rw [mul_one] at h
  exact h

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.hasDerivAt_rotTwo (z : ℂ) : HasDerivAt σ.rotTwo (-exp ((σ.θ₂ : ℂ) * I)) z := by
  have h : HasDerivAt (fun y : ℂ => -(exp ((σ.θ₂ : ℂ) * I) * (y - σ.vertexTwo)))
      (-(exp ((σ.θ₂ : ℂ) * I) * 1)) z :=
    (((hasDerivAt_id' z).sub_const σ.vertexTwo).const_mul _).neg
  rw [mul_one] at h
  exact h

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.det_fderiv_apexOne_pos {z : ℂ} (hz : z ≠ σ.vertexOne) :
    0 < (fderiv ℝ σ.apexOne z).det := by
  have hd : HasDerivAt σ.apexOne
      ((σ.p₁ : ℂ) * σ.rotOne z ^ (σ.p₁ - 1) * -exp (-((σ.θ₃ : ℂ) * I)) / 2) z := by
    exact (((σ.hasDerivAt_rotOne z).pow σ.p₁).div_const 2).const_add (3 / 2)
  rw [det_fderiv_of_hasDerivAt hd]
  apply normSq_pos.2
  have hr : σ.rotOne z ≠ 0 := by
    intro h
    apply hz
    have : exp (-((σ.θ₃ : ℂ) * I)) * (z - σ.vertexOne) = 0 := neg_eq_zero.1 h
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 (Complex.exp_ne_zero _)
    · exact sub_eq_zero.1 h1
  have hp : (σ.p₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := σ.two_le_p₁; omega)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hp (pow_ne_zero _ hr))
    (neg_ne_zero.2 (Complex.exp_ne_zero _))) two_ne_zero

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.det_fderiv_apexTwo_pos {z : ℂ} (hz : z ≠ σ.vertexTwo) :
    0 < (fderiv ℝ σ.apexTwo z).det := by
  have hd : HasDerivAt σ.apexTwo
      ((σ.p₂ : ℂ) * σ.rotTwo z ^ (σ.p₂ - 1) * -exp ((σ.θ₂ : ℂ) * I) / 2) z := by
    exact (((σ.hasDerivAt_rotTwo z).pow σ.p₂).div_const 2).const_add (-(3 / 2))
  rw [det_fderiv_of_hasDerivAt hd]
  apply normSq_pos.2
  have hr : σ.rotTwo z ≠ 0 := by
    intro h
    apply hz
    have : exp ((σ.θ₂ : ℂ) * I) * (z - σ.vertexTwo) = 0 := neg_eq_zero.1 h
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 (Complex.exp_ne_zero _)
    · exact sub_eq_zero.1 h1
  have hp : (σ.p₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := σ.two_le_p₂; omega)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hp (pow_ne_zero _ hr))
    (neg_ne_zero.2 (Complex.exp_ne_zero _))) two_ne_zero

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.contDiff_apexOne : ContDiff ℝ ∞ σ.apexOne := by
  have h : ContDiff ℂ ∞ σ.apexOne := by
    unfold Geometry.Euclidean.EuclidShape.apexOne Geometry.Euclidean.EuclidShape.rotOne
    fun_prop
  exact h.restrict_scalars ℝ

theorem _root_.DifferentialGeometry.Geometry.Euclidean.EuclidShape.contDiff_apexTwo : ContDiff ℝ ∞ σ.apexTwo := by
  have h : ContDiff ℂ ∞ σ.apexTwo := by
    unfold Geometry.Euclidean.EuclidShape.apexTwo Geometry.Euclidean.EuclidShape.rotTwo
    fun_prop
  exact h.restrict_scalars ℝ

end DifferentialGeometry.Geometry.Euclidean.EuclidShape

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

end DifferentialGeometry.Topology.ThreeManifold.Seifert
