module

public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import DifferentialGeometry.Geometry.Metric.Euclidean
public import DifferentialGeometry.Geometry.Metric.Pullback.Product
public import DifferentialGeometry.Analysis.Calculus.Derivative.RealAffine

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry

open Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem Geometry.Metric.Pullback.pullbackMetric_euclidean (e : E ≃ₗᵢ[Real] E) :
    Diffeomorph.pullbackMetric (euclideanMetric (E := E))
        e.toContinuousLinearEquiv.toDiffeomorph =
      euclideanMetric := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Diffeomorph.pullbackMetric_inner,
    DifferentialGeometry.euclideanMetric_inner,
    DifferentialGeometry.euclideanMetric_inner]
  change inner Real
      (mfderiv 𝓘(Real, E) 𝓘(Real, E) (e : E → E) x v)
      (mfderiv 𝓘(Real, E) 𝓘(Real, E) (e : E → E) x w) =
    inner Real v w
  rw [mfderiv_eq_fderiv]
  change inner Real
      ((fderiv Real e.toContinuousLinearEquiv.toContinuousLinearMap x) v)
      ((fderiv Real e.toContinuousLinearEquiv.toContinuousLinearMap x) w) =
    inner Real v w
  rw [ContinuousLinearMap.fderiv]
  exact e.inner_map_map v w

private theorem real_affine_of_deriv_sq_eq_one
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hsq : ∀ r, (deriv ψ r) ^ 2 = 1) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ r, ψ r = ε * r + ψ 0 :=
  DifferentialGeometry.Analysis.exists_affine_of_deriv_sq_eq_one hψ hsq

theorem Geometry.Metric.Pullback.Diffeomorph.real_affine_of_pullbackMetric_eq_euclidean
    (ψ : ℝ ≃ₘ[ℝ] ℝ)
    (hmetric : Diffeomorph.pullbackMetric (euclideanMetric (E := ℝ)) ψ = euclideanMetric) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ r, ψ r = ε * r + ψ 0 := by
  apply real_affine_of_deriv_sq_eq_one (ψ.contDiff.of_le (by simp))
  intro r
  have h := congrArg (fun g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ => g.inner r 1 1) hmetric
  rw [Diffeomorph.pullbackMetric_inner, euclideanMetric_inner, euclideanMetric_inner] at h
  rw [mfderiv_eq_fderiv] at h
  change (fderiv ℝ ψ r 1) * (fderiv ℝ ψ r 1) = 1 * 1 at h
  simpa only [fderiv_apply_one_eq_deriv, one_mul, pow_two] using h

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
theorem Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_euclidean_smul (c : ℝ) (hc : c ≠ 0) :
    Diffeomorph.pullbackMetric (euclideanMetric (E := E))
      (LinearEquiv.smulOfNeZero ℝ E c hc).toContinuousLinearEquiv.toDiffeomorph =
        scaleMetric (c ^ 2) (sq_pos_of_ne_zero hc) (euclideanMetric (E := E)) := by
  let T := (LinearEquiv.smulOfNeZero ℝ E c hc).toContinuousLinearEquiv
  have hderiv (x : E) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) T.toDiffeomorph x =
      T.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (T.toContinuousLinearMap : E → E) x = _
    exact T.toContinuousLinearMap.fderiv
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Diffeomorph.pullbackMetric_inner, hderiv, scaleMetric_inner,
    euclideanMetric_inner, euclideanMetric_inner]
  change inner ℝ (c • (v : E)) (c • (w : E)) = c ^ 2 * inner ℝ (v : E) (w : E)
  rw [real_inner_smul_left (F := E), real_inner_smul_right (F := E)]
  ring

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_prod_euclidean_smul (g : SmoothRiemannianMetric I M)
    (c : ℝ) (hc : c ≠ 0) :
    Diffeomorph.pullbackMetric (g.prod (euclideanMetric (E := E)))
      ((Diffeomorph.refl I M ∞).prodCongr
        (LinearEquiv.smulOfNeZero ℝ E c hc).toContinuousLinearEquiv.toDiffeomorph) =
      g.prod (scaleMetric (c ^ 2) (sq_pos_of_ne_zero hc) (euclideanMetric (E := E))) := by
  rw [Diffeomorph.pullbackMetric_prodCongr, Diffeomorph.pullbackMetric_refl,
    Diffeomorph.pullbackMetric_euclidean_smul]

end DifferentialGeometry
