import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import DifferentialGeometry.Geometry.Connection.Hessian.Scalar
import DifferentialGeometry.Geometry.Connection.TensorNabla.Differentiability.Cotangent

noncomputable section

open Bundle FiberBundle
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem hessian_sub_eq_neg_mvfderiv_difference
    (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (x : M)
    (v w : TangentSpace I x) :
    (trivial I M ℝ).hessian cov f x v w -
        (trivial I M ℝ).hessian cov' f x v w =
      -mvfderiv (I := I) f x
        (CovariantDerivative.difference cov cov' x w v) := by
  classical
  have hf2 : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x := hf.contMDiffAt
  rw [hessian_trivial_eq_cotangentCov (I := I) cov hf2,
    hessian_trivial_eq_cotangentCov (I := I) cov' hf2]
  let X : Π b : M, TangentSpace I b := FiberBundle.extend E v
  let W : Π b : M, TangentSpace I b := FiberBundle.extend E w
  have hX : MDiffAt (T% X) x := mdifferentiableAt_extend ..
  have hW : MDiffAt (T% W) x := mdifferentiableAt_extend ..
  have hXx : X x = v := by simp [X]
  have hWx : W x = w := by simp [W]
  have hθ : MDiffAtCotangent (mvfderiv (I := I) f) x := by
    change MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      (fun b : M => TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] ℝ) b
        (mvfderiv (I := I) f b)) x
    rw [mdifferentiableAt_hom_bundle]
    refine ⟨mdifferentiableAt_id, ?_⟩
    have hf_cmd1 : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ℝ) 1
        (inTangentCoordinates I 𝓘(ℝ, ℝ) id f (mfderiv I 𝓘(ℝ, ℝ) f) x) x := by
      have := (hf x).mfderiv_const (m := 1) (le_refl _)
      simpa using this
    have hcoord_mdiff : MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] ℝ)
        (inTangentCoordinates I 𝓘(ℝ, ℝ) id f (mfderiv I 𝓘(ℝ, ℝ) f) x) x :=
      hf_cmd1.mdifferentiableAt (by norm_num)
    refine hcoord_mdiff.congr_of_eventuallyEq ?_
    filter_upwards with y
    simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.continuousLinearMapAt_trivialization,
      TangentBundle.continuousLinearMapAt_model_space,
      mvfderiv, id_eq]
    rfl
  rw [show v = X x from hXx.symm, show w = W x from hWx.symm]
  rw [cotangentCov_toFun, cotangentCovFun_apply,
    cotangentCovAt_apply_of_diff cov hθ hX hW,
    cotangentCov_toFun, cotangentCovFun_apply,
    cotangentCovAt_apply_of_diff cov' hθ hX hW]
  have hdiff := IsCovariantDerivativeOn.difference_apply
    (cov.isCovariantDerivativeOnUniv) (cov'.isCovariantDerivativeOnUniv)
    (x := x) (Set.mem_univ x) (σ := W) hW
  have hdiffv := congrArg (fun A => A (X x)) hdiff
  have hdiffvw :
      CovariantDerivative.difference cov cov' x (W x) (X x) =
        cov.toFun W x (X x) - cov'.toFun W x (X x) := by
    rw [CovariantDerivative.difference]
    exact hdiffv
  unfold cotangentScalar
  rw [hdiffvw, map_sub]
  ring

end CovariantDerivative
