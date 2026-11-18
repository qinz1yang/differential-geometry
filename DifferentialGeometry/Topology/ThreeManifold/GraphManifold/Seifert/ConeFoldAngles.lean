module

public import DifferentialGeometry.Geometry.Euclidean.TwoCircle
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
public import DifferentialGeometry.Analysis.Calculus.TwoCircleAngle

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex Filter
open DifferentialGeometry.Geometry.Euclidean
open scoped ComplexConjugate ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem twoCircle_swap (a b A B w P : ℝ) : twoCircle a b A B w P = twoCircle b a B A w P := by
  by_cases hab : a = b
  · subst hab
    apply Complex.ext <;> simp
  · have hd : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    have hd' : a - b ≠ 0 := sub_ne_zero.2 hab
    apply Complex.ext
    · simp only [twoCircle_re]
      field_simp
      ring
    · simp only [twoCircle_im, abs_sub_comm]

theorem hasDerivAt_halfArg_twoCircle' {a b A₀ : ℝ} {B w P : ℝ → ℝ} {κ w' t₀ : ℝ}
    (hab : a ≠ b) (hA₀ : 0 < A₀) (hB : HasDerivAt B (w t₀ * κ) t₀) (hw : HasDerivAt w w' t₀)
    (hP : DifferentiableAt ℝ P t₀) (hP0 : ∀ᶠ t in 𝓝 t₀, 0 < P t)
    (hH : ∀ᶠ t in 𝓝 t₀,
      ((A₀ + B t) ^ 2 - (b - a) ^ 2) * ((b - a) ^ 2 - (A₀ - B t) ^ 2) = w t ^ 2 * P t)
    (hpos : 0 < A₀ + ((twoCircle a b A₀ (B t₀) (w t₀) (P t₀)).re - a)) :
    HasDerivAt (fun t => halfArg A₀ ((twoCircle a b A₀ (B t) (w t) (P t)).re - a)
        (twoCircle a b A₀ (B t) (w t) (P t)).im)
      (if w t₀ = 0 then w' * Real.sqrt (P t₀) / (2 * |b - a| * A₀)
        else 2 * |b - a| * B t₀ * κ / ((b - a) * Real.sqrt (P t₀))) t₀ := by
  refine (DifferentialGeometry.Analysis.hasDerivAt_halfArg_twoCircle hab hA₀ hB hw hP hP0 hH hpos).congr_deriv ?_
  split_ifs with h0
  · rfl
  · have hd : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    have hs : Real.sqrt (P t₀) ≠ 0 := (Real.sqrt_pos.2 hP0.self_of_nhds).ne'
    field_simp

theorem hasDerivAt_negHalfArg_twoCircle' {a b A₀ : ℝ} {B w P : ℝ → ℝ} {κ w' t₀ : ℝ}
    (hab : a ≠ b) (hA₀ : 0 < A₀) (hB : HasDerivAt B (w t₀ * κ) t₀) (hw : HasDerivAt w w' t₀)
    (hP : DifferentiableAt ℝ P t₀) (hP0 : ∀ᶠ t in 𝓝 t₀, 0 < P t)
    (hH : ∀ᶠ t in 𝓝 t₀,
      ((A₀ + B t) ^ 2 - (b - a) ^ 2) * ((b - a) ^ 2 - (A₀ - B t) ^ 2) = w t ^ 2 * P t)
    (hpos : 0 < A₀ - ((twoCircle a b A₀ (B t₀) (w t₀) (P t₀)).re - a)) :
    HasDerivAt (fun t => negHalfArg A₀ ((twoCircle a b A₀ (B t) (w t) (P t)).re - a)
        (twoCircle a b A₀ (B t) (w t) (P t)).im)
      (if w t₀ = 0 then -(w' * Real.sqrt (P t₀) / (2 * |b - a| * A₀))
        else 2 * |b - a| * B t₀ * κ / ((b - a) * Real.sqrt (P t₀))) t₀ := by
  refine (DifferentialGeometry.Analysis.hasDerivAt_negHalfArg_twoCircle hab hA₀ hB hw hP hP0 hH hpos).congr_deriv ?_
  split_ifs with h0
  · rfl
  · have hd : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
    have hs : Real.sqrt (P t₀) ≠ 0 := (Real.sqrt_pos.2 hP0.self_of_nhds).ne'
    field_simp

end DifferentialGeometry.Topology.ThreeManifold.Seifert
