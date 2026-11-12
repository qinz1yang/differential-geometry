module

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

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex
open scoped ComplexConjugate ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem det_mul_cross (A : ℂ →ₗ[ℝ] ℂ) (N V : ℂ) :
    (A N).re * (A V).im - (A V).re * (A N).im = A.det * (N.re * V.im - V.re * N.im) := by
  rw [Geometry.complex_linearMap_det]
  have hN : A N = N.re • A 1 + N.im • A I := by
    conv_lhs => rw [← Complex.re_add_im N]
    rw [map_add, show (N.im : ℂ) * I = N.im • I by simp [Complex.real_smul],
      show (N.re : ℂ) = N.re • (1 : ℂ) by simp [Complex.real_smul], map_smul, map_smul]
  have hV : A V = V.re • A 1 + V.im • A I := by
    conv_lhs => rw [← Complex.re_add_im V]
    rw [map_add, show (V.im : ℂ) * I = V.im • I by simp [Complex.real_smul],
      show (V.re : ℂ) = V.re • (1 : ℂ) by simp [Complex.real_smul], map_smul, map_smul]
  rw [hN, hV]
  simp only [add_re, add_im, smul_re, smul_im, smul_eq_mul]
  ring

theorem polar_cross (S S' a b e Θ : ℝ) :
    ((((S' * b : ℝ) : ℂ) + (S : ℂ) * e * I) * exp ((Θ : ℂ) * I)).re *
        (((S * a : ℝ) : ℂ) * I * exp ((Θ : ℂ) * I)).im -
      (((S * a : ℝ) : ℂ) * I * exp ((Θ : ℂ) * I)).re *
        ((((S' * b : ℝ) : ℂ) + (S : ℂ) * e * I) * exp ((Θ : ℂ) * I)).im =
      S * S' * a * b := by
  rw [Complex.exp_mul_I]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_re, mul_im, add_re, add_im,
    ofReal_re, ofReal_im, I_re, I_im]
  have hcs := Real.cos_sq_add_sin_sq Θ
  linear_combination (S * S' * a * b) * hcs

theorem hasDerivAt_line_of_differentiableAt {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z)
    (N : ℂ) : HasDerivAt (fun t : ℝ => F (z + t * N)) (fderiv ℝ F z N) 0 := by
  have hl : HasDerivAt (fun t : ℝ => z + (t : ℂ) * N) N 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const N).const_add z
  have hF' : HasFDerivAt F (fderiv ℝ F z) (z + ((0 : ℝ) : ℂ) * N) := by
    simpa using hF.hasFDerivAt
  exact hF'.comp_hasDerivAt 0 hl

theorem hasDerivAt_curve_of_differentiableAt {F : ℂ → ℂ} {γ : ℝ → ℂ} {V : ℂ}
    (hF : DifferentiableAt ℝ F (γ 0)) (hγ : HasDerivAt γ V 0) :
    HasDerivAt (fun t => F (γ t)) (fderiv ℝ F (γ 0) V) 0 :=
  hF.hasFDerivAt.comp_hasDerivAt 0 hγ

theorem det_fderiv_polar {c : ℂ} {S : ℝ → ℝ} {ρ Θ : ℂ → ℝ} {z V N : ℂ} {γ : ℝ → ℂ}
    {S' a b e : ℝ} (hS : HasDerivAt S S' (ρ z)) (hρ : DifferentiableAt ℝ ρ z)
    (hΘ : DifferentiableAt ℝ Θ z) (hγ : HasDerivAt γ V 0) (hγ0 : γ 0 = z)
    (hργ : ∀ᶠ t in nhds 0, ρ (γ t) = ρ z) (hΘγ : HasDerivAt (fun t => Θ (γ t)) a 0)
    (hρN : HasDerivAt (fun t : ℝ => ρ (z + t * N)) b 0)
    (hΘN : HasDerivAt (fun t : ℝ => Θ (z + t * N)) e 0) :
    (fderiv ℝ (fun u => c + (S (ρ u) : ℂ) * exp ((Θ u : ℂ) * I)) z).det *
        (N.re * V.im - V.re * N.im) =
      S (ρ z) * S' * a * b := by
  have hSd : DifferentiableAt ℝ S (ρ z) := hS.differentiableAt
  have hFd : DifferentiableAt ℝ (fun u => c + (S (ρ u) : ℂ) * exp ((Θ u : ℂ) * I)) z := by
    have h1 : DifferentiableAt ℝ (fun u => (S (ρ u) : ℂ)) z :=
      Complex.ofRealCLM.differentiableAt.comp z (hSd.comp z hρ)
    have h2 : DifferentiableAt ℝ (fun u => exp ((Θ u : ℂ) * I)) z :=
      ((Complex.ofRealCLM.differentiableAt.comp z hΘ).mul_const I).cexp
    exact (differentiableAt_const c).add (h1.mul h2)
  have hFV := hasDerivAt_curve_of_differentiableAt (hγ0 ▸ hFd) hγ
  rw [hγ0] at hFV
  have hFV' : HasDerivAt (fun t => c + (S (ρ (γ t)) : ℂ) * exp ((Θ (γ t) : ℂ) * I))
      (((S (ρ z) * a : ℝ) : ℂ) * I * exp ((Θ z : ℂ) * I)) 0 := by
    have hc : (fun t => c + (S (ρ (γ t)) : ℂ) * exp ((Θ (γ t) : ℂ) * I)) =ᶠ[nhds 0]
        fun t => c + (S (ρ z) : ℂ) * exp ((Θ (γ t) : ℂ) * I) := by
      filter_upwards [hργ] with t ht
      rw [ht]
    have h := (((hΘγ.ofReal_comp.mul_const I).cexp).const_mul (S (ρ z) : ℂ)).const_add c
    rw [hγ0] at h
    refine (h.congr_of_eventuallyEq hc).congr_deriv ?_
    push_cast
    ring
  have hFN := hasDerivAt_line_of_differentiableAt hFd N
  have hFN' : HasDerivAt (fun t : ℝ => c + (S (ρ (z + t * N)) : ℂ) *
      exp ((Θ (z + t * N) : ℂ) * I))
      ((((S' * b : ℝ) : ℂ) + (S (ρ z) : ℂ) * e * I) * exp ((Θ z : ℂ) * I)) 0 := by
    have hSρ : HasDerivAt (fun t : ℝ => S (ρ (z + t * N))) (S' * b) 0 := by
      have h0 : ρ (z + ((0 : ℝ) : ℂ) * N) = ρ z := by simp
      exact (h0 ▸ hS).comp 0 hρN
    have h := (hSρ.ofReal_comp.mul ((hΘN.ofReal_comp.mul_const I).cexp)).const_add c
    refine h.congr_deriv ?_
    simp only [zero_mul, add_zero, ofReal_zero]
    push_cast
    ring
  have e1 := hFV.unique hFV'
  have e2 := hFN.unique hFN'
  have hdet := det_mul_cross
    (fderiv ℝ (fun u => c + (S (ρ u) : ℂ) * exp ((Θ u : ℂ) * I)) z : ℂ →ₗ[ℝ] ℂ) N V
  simp only [ContinuousLinearMap.coe_coe] at hdet
  rw [e1, e2, polar_cross] at hdet
  rw [← hdet]

end DifferentialGeometry.Topology.ThreeManifold.Seifert
