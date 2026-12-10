module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Basic.Real.Sign
public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import DifferentialGeometry.Geometry.Bundle.PartialMfderiv.Composition
public import DifferentialGeometry.Geometry.TensorField.Defs

public section

set_option autoImplicit false

noncomputable section

open Set Function Topology Manifold Filter
open scoped ContDiff

namespace DifferentialGeometry.Topology.Ehresmann

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem surjective_mfderiv_graphCoord (f : M → H) (hf : ContMDiff I 𝓘(ℝ, H) ∞ f)
    (κ : H →L[ℝ] ℝ) (p : ℝ → H) (dom : Set ℝ) (hdom : IsOpen dom)
    (hp : ContDiffOn ℝ ∞ p dom) (hκp : ∀ b ∈ dom, κ (p b) = b) {x : M}
    (hx : f x ∈ p '' dom) (hloc : ∀ᶠ y in 𝓝 x, f y ∈ p '' dom)
    (hne : mfderiv I 𝓘(ℝ, H) f x ≠ 0) :
    Surjective (mfderiv I 𝓘(ℝ, ℝ) (fun y => κ (f y)) x) := by
  have hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => κ (f y)) :=
    κ.contDiff.comp_contMDiff hf
  have hgx : (fun y => κ (f y)) x ∈ dom := by
    obtain ⟨b, hb, hfb⟩ := hx
    change κ (f x) ∈ dom
    rw [← hfb, hκp b hb]
    exact hb
  have hev : f =ᶠ[𝓝 x] p ∘ (fun y => κ (f y)) := by
    filter_upwards [hloc] with y hy
    obtain ⟨b, hb, hfb⟩ := hy
    change f y = p (κ (f y))
    rw [← hfb, hκp b hb]
  have hpd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, H) p ((fun y => κ (f y)) x) :=
    (hp.contDiffAt (hdom.mem_nhds hgx)).contMDiffAt.mdifferentiableAt (by simp)
  have hchain : mfderiv I 𝓘(ℝ, H) f x =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, H) p ((fun y => κ (f y)) x)).comp
        (mfderiv I 𝓘(ℝ, ℝ) (fun y => κ (f y)) x) := by
    rw [hev.mfderiv_eq]
    exact mfderiv_comp x hpd (hg.mdifferentiableAt (by simp))
  by_contra hns
  apply hne
  have hzero : ∀ v : TangentSpace I x, mfderiv I 𝓘(ℝ, ℝ) (fun y => κ (f y)) x v = 0 := by
    intro v
    by_contra hv
    apply hns
    intro a
    let c : ℝ := mfderiv I 𝓘(ℝ, ℝ) (fun y => κ (f y)) x v
    have hc : c ≠ 0 := hv
    let a' : ℝ := a
    refine ⟨(a' / c) • v, ?_⟩
    rw [map_smul]
    change (a' / c) * c = a'
    exact div_mul_cancel₀ a' hc
  rw [hchain]
  ext v
  rw [ContinuousLinearMap.comp_apply, hzero v, map_zero]
  rfl

private theorem clm_eq_zero_of_comp_surjective {E₁ F₁ G₁ : Type*} [TopologicalSpace E₁]
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace F₁] [AddCommGroup F₁] [Module ℝ F₁]
    [TopologicalSpace G₁] [AddCommGroup G₁] [Module ℝ G₁] (L₁ : F₁ →L[ℝ] G₁) (L₂ : E₁ →L[ℝ] F₁)
    (hs : Surjective L₂) (h : L₁.comp L₂ = 0) : L₁ = 0 := by
  ext v
  obtain ⟨u, rfl⟩ := hs v
  exact congrArg (fun L => L u) h

variable {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]

theorem mfderiv_comp_ne_zero_of_surjective (φ : M → N) (g : N → H) (x : M)
    (hg : MDifferentiableAt J 𝓘(ℝ, H) g (φ x)) (hφ : MDifferentiableAt I J φ x)
    (hs : Surjective (mfderiv I J φ x)) (hne : mvfderiv J g (φ x) ≠ 0) :
    mfderiv I 𝓘(ℝ, H) (g ∘ φ) x ≠ 0 := by
  intro h0
  apply hne
  have h1 : mvfderiv I (g ∘ φ) x = 0 := by
    unfold mvfderiv
    rw [h0]
    simp
  rw [_root_.mvfderiv_comp x hg hφ] at h1
  exact clm_eq_zero_of_comp_surjective _ _ hs h1

theorem surjective_mfderiv_of_isLocalDiffeomorphAt {f : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I J ∞ f x) : Surjective (mfderiv I J f x) := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv (by simp)
  rw [← he]
  exact e.surjective

theorem finrank_range_clm_zero {E₁ F₁ : Type*} [TopologicalSpace E₁] [AddCommGroup E₁]
    [Module ℝ E₁] [TopologicalSpace F₁] [AddCommGroup F₁] [Module ℝ F₁] (L : E₁ →L[ℝ] F₁)
    (h : L = 0) : Module.finrank ℝ (LinearMap.range (L : E₁ →ₗ[ℝ] F₁)) = 0 := by
  subst h
  rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, finrank_bot]

theorem injective_mfderiv_of_isLocalDiffeomorphAt {f : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I J ∞ f x) : Injective (mfderiv I J f x) := by
  obtain ⟨e, he⟩ := hf.isInvertible_mfderiv (by simp)
  rw [← he]
  exact e.injective

variable {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {K' : ModelWithCorners ℝ EP HP} {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]

theorem injective_mfderiv_comp {f : M → N} {g : N → P} {x : M}
    (hg : MDifferentiableAt J K' g (f x)) (hf : MDifferentiableAt I J f x)
    (hgi : Injective (mfderiv J K' g (f x))) (hfi : Injective (mfderiv I J f x)) :
    Injective (mfderiv I K' (g ∘ f) x) := by
  rw [mfderiv_comp x hg hf]
  exact hgi.comp hfi

end DifferentialGeometry.Topology.Ehresmann
