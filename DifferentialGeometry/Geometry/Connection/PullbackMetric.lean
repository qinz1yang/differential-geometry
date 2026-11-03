module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import DifferentialGeometry.Geometry.Connection.Pullback
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.FunLike.IsApply
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [FiniteDimensional ℝ F₁]
variable {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, NormedAddCommGroup (V₁ x)] [∀ x, InnerProductSpace ℝ (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  [ContMDiffVectorBundle 1 F₁ V₁ I] [IsContMDiffRiemannianBundle I 1 F₁ V₁]
variable {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  [FiniteDimensional ℝ F₂]
variable {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, NormedAddCommGroup (V₂ x)] [∀ x, InnerProductSpace ℝ (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  [ContMDiffVectorBundle 1 F₂ V₂ I] [IsContMDiffRiemannianBundle I 1 F₂ V₂]

theorem IsMetricCompatible.pullbackFiberwiseLinearEquiv_of_inner_eq_mul
    {cov : CovariantDerivative I F₂ V₂} (hcov : cov.IsMetricCompatible)
    (φ : ∀ x, V₁ x ≃ₗ[ℝ] V₂ x)
    (hφ : ContMDiff (I.prod 𝓘(ℝ, F₁)) (I.prod 𝓘(ℝ, F₂)) 1
      (fun p : TotalSpace F₁ V₁ => (⟨p.1, φ p.1 p.2⟩ : TotalSpace F₂ V₂)))
    (c : ℝ) (hc : c ≠ 0)
    (hinner : ∀ x v w, inner ℝ (φ x v) (φ x w) = c * inner ℝ v w) :
    (CovariantDerivative.pullbackFiberwiseLinearEquiv φ hφ cov).IsMetricCompatible := by
  classical
  unfold IsMetricCompatible
  funext x
  ext v w X
  rw [derivMetricTensor_apply_eq_extend]
  let σ := FiberBundle.extend F₁ v
  let τ := FiberBundle.extend F₁ w
  have hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F₁)) (T% σ) x :=
    FiberBundle.mdifferentiableAt_extend I F₁ v
  have hτ : MDifferentiableAt I (I.prod 𝓘(ℝ, F₁)) (T% τ) x :=
    FiberBundle.mdifferentiableAt_extend I F₁ w
  have hφσ : MDifferentiableAt I (I.prod 𝓘(ℝ, F₂)) (T% (fun y => φ y (σ y))) x :=
    (hφ.mdifferentiableAt one_ne_zero).comp x hσ
  have hφτ : MDifferentiableAt I (I.prod 𝓘(ℝ, F₂)) (T% (fun y => φ y (τ y))) x :=
    (hφ.mdifferentiableAt one_ne_zero).comp x hτ
  have hmetric := hcov.mvfderiv_inner_eq
    (Function.update (fun y => (0 : TangentSpace I y)) x X) hφσ hφτ
  simp only [Function.update_self] at hmetric
  rw [← map_pullbackFiberwiseLinearEquiv_apply φ hφ cov σ x X,
    ← map_pullbackFiberwiseLinearEquiv_apply φ hφ cov τ x X] at hmetric
  simp_rw [hinner] at hmetric
  have hd := mvfderiv_smul (I := I) (a := fun _ : M => c)
    (mdifferentiableAt_const (c := c)) (hσ.inner_bundle hτ)
  simp only [mvfderiv_const, ContinuousLinearMap.zero_smulRight, add_zero] at hd
  change mvfderiv (I := I) (fun y => c * inner ℝ (σ y) (τ y)) x =
    c • mvfderiv (I := I) (fun y => inner ℝ (σ y) (τ y)) x at hd
  rw [hd, smul_apply, smul_eq_mul, ← mul_add] at hmetric
  have hcancel := mul_left_cancel₀ hc hmetric
  simp only [σ, τ, FiberBundle.extend_apply_self] at hcancel
  simp only [Pi.zero_apply, zero_apply]
  linarith

theorem IsMetricCompatible.pullbackFiberwiseLinearEquiv
    {cov : CovariantDerivative I F₂ V₂} (hcov : cov.IsMetricCompatible)
    (φ : ∀ x, V₁ x ≃ₗ[ℝ] V₂ x)
    (hφ : ContMDiff (I.prod 𝓘(ℝ, F₁)) (I.prod 𝓘(ℝ, F₂)) 1
      (fun p : TotalSpace F₁ V₁ => (⟨p.1, φ p.1 p.2⟩ : TotalSpace F₂ V₂)))
    (hφinner : ∀ x v w, inner ℝ (φ x v) (φ x w) = inner ℝ v w) :
    (CovariantDerivative.pullbackFiberwiseLinearEquiv φ hφ cov).IsMetricCompatible := by
  apply hcov.pullbackFiberwiseLinearEquiv_of_inner_eq_mul φ hφ 1 one_ne_zero
  intro x v w
  simpa only [one_mul] using hφinner x v w

end CovariantDerivative
