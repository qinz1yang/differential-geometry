module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ConeFoldPolar

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate ContDiff

namespace DifferentialGeometry.Analysis

private theorem det_fderiv_polar_identity {c : ℂ} {S : ℝ → ℝ} {ρ Θ : ℂ → ℝ} {z V N : ℂ}
    {γ : ℝ → ℂ} {S' a b e : ℝ} (hS : HasDerivAt S S' (ρ z)) (hρ : DifferentiableAt ℝ ρ z)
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
  have hFV := Topology.ThreeManifold.Seifert.hasDerivAt_curve_of_differentiableAt (hγ0 ▸ hFd) hγ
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
  have hFN := Topology.ThreeManifold.Seifert.hasDerivAt_line_of_differentiableAt hFd N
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
  have hdet := Topology.ThreeManifold.Seifert.det_mul_cross
    (fderiv ℝ (fun u => c + (S (ρ u) : ℂ) * exp ((Θ u : ℂ) * I)) z : ℂ →ₗ[ℝ] ℂ) N V
  simp only [ContinuousLinearMap.coe_coe] at hdet
  rw [e1, e2, Topology.ThreeManifold.Seifert.polar_cross] at hdet
  rw [← hdet]

theorem det_fderiv_polar_ne_zero {c : ℂ} {S : ℝ → ℝ} {ρ Θ : ℂ → ℝ} {z V N : ℂ} {γ : ℝ → ℂ}
    {S' a b e : ℝ} (hS : HasDerivAt S S' (ρ z)) (hρ : DifferentiableAt ℝ ρ z)
    (hΘ : DifferentiableAt ℝ Θ z) (hγ : HasDerivAt γ V 0) (hγ0 : γ 0 = z)
    (hργ : ∀ᶠ t in nhds 0, ρ (γ t) = ρ z) (hΘγ : HasDerivAt (fun t => Θ (γ t)) a 0)
    (hρN : HasDerivAt (fun t : ℝ => ρ (z + t * N)) b 0)
    (hΘN : HasDerivAt (fun t : ℝ => Θ (z + t * N)) e 0)
    (hprod : S (ρ z) * S' * a * b ≠ 0) :
    (fderiv ℝ (fun u => c + (S (ρ u) : ℂ) * exp ((Θ u : ℂ) * I)) z).det ≠ 0 := by
  intro hzero
  have hdet := det_fderiv_polar_identity (c := c) hS hρ hΘ hγ hγ0 hργ hΘγ hρN hΘN
  rw [hzero, zero_mul] at hdet
  exact hprod hdet.symm

theorem det_fderiv_polar_pos {c : ℂ} {S : ℝ → ℝ} {ρ Θ : ℂ → ℝ} {z V N : ℂ} {γ : ℝ → ℂ}
    {S' a b e : ℝ} (hS : HasDerivAt S S' (ρ z)) (hρ : DifferentiableAt ℝ ρ z)
    (hΘ : DifferentiableAt ℝ Θ z) (hγ : HasDerivAt γ V 0) (hγ0 : γ 0 = z)
    (hργ : ∀ᶠ t in nhds 0, ρ (γ t) = ρ z) (hΘγ : HasDerivAt (fun t => Θ (γ t)) a 0)
    (hρN : HasDerivAt (fun t : ℝ => ρ (z + t * N)) b 0)
    (hΘN : HasDerivAt (fun t : ℝ => Θ (z + t * N)) e 0)
    (hcross : 0 < N.re * V.im - V.re * N.im)
    (hsign : 0 < S (ρ z) * S' * a * b) :
    0 < (fderiv ℝ (fun u => c + (S (ρ u) : ℂ) * exp ((Θ u : ℂ) * I)) z).det := by
  have hdet := det_fderiv_polar_identity (c := c) hS hρ hΘ hγ hγ0 hργ hΘγ hρN hΘN
  by_contra hle
  have hnonpos : (fderiv ℝ (fun u => c + (S (ρ u) : ℂ) * exp ((Θ u : ℂ) * I)) z).det ≤ 0 :=
    le_of_not_gt hle
  have hmul : (fderiv ℝ (fun u => c + (S (ρ u) : ℂ) * exp ((Θ u : ℂ) * I)) z).det *
      (N.re * V.im - V.re * N.im) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hnonpos hcross.le
  linarith

end DifferentialGeometry.Analysis
