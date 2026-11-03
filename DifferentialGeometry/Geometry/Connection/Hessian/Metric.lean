module

public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import DifferentialGeometry.Geometry.Connection.Hessian.Scalar
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient

@[expose] public section

noncomputable section

open Bundle FiberBundle
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

theorem hessian_eq_inner_cov_gradient_of_metricCompatible
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : DifferentialGeometry.Geometry.Connection.IsMetricCompatible cov g)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M)
    (v w : TangentSpace I x) :
    (trivial I M ℝ).hessian cov f x v w =
      g.inner x
        ((cov (fun y => DifferentialGeometry.Geometry.Operator.gradFun (I := I) g f y) x) v) w := by
  classical
  have hf2 : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x := hf.contMDiffAt.of_le (by norm_num)
  rw [hessian_trivial_eq_cotangentCov (I := I) cov hf2]
  set W : Π b : M, TangentSpace I b := FiberBundle.extend E w with hW_def
  have hW : MDiffAt (T% W) x := mdifferentiableAt_extend ..
  have hWx : W x = w := by simp [W]
  set θ : Π b : M, TangentSpace I b →L[ℝ] ℝ := mvfderiv (I := I) f with hθ_def
  have hθ : MDiffAtCotangent θ x := by
    have hsmooth := cotangentCov_mvfderiv_smooth (I := I) hf
    exact (hsmooth x).mdifferentiableAt (by simp)
  have hgrad_smooth : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y : M => TotalSpace.mk' E (E := TangentSpace I) y
        (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g f y)) :=
    DifferentialGeometry.Geometry.Operator.gradFun_contMDiff_total
      (I := I) g hf
  have hgrad_at : MDiffAt
      (T% (fun b => DifferentialGeometry.Geometry.Operator.gradFun (I := I) g f b)) x :=
    (hgrad_smooth x).mdifferentiableAt (by simp)
  have hpair := cotangentCov_dualPairing cov hθ hW v
  have h_eq_fn : (fun b : M => θ b (W b)) =
      (fun b : M => g.inner b
        (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g f b) (W b)) := by
    funext b
    exact (DifferentialGeometry.Geometry.Connection.gradFun_metricDual_mvfderiv
      (I := I) g f b (W b)).symm
  have hmc := hcov.apply hgrad_at hW v
  have hmc' : mvfderiv (I := I)
      (fun b => g.inner b
        (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g f b) (W b)) x v =
      g.inner x
          ((cov (fun y => DifferentialGeometry.Geometry.Operator.gradFun (I := I) g f y) x) v)
          (W x) +
        g.inner x
          (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g f x)
          ((cov (fun y : M => W y) x) v) := by
    have hext_eq : mvfderiv (I := I)
        (fun b => g.inner b
          (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g f b) (W b)) x v =
          (mfderiv I 𝓘(ℝ)
            (fun b : M => g.inner b
              (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g f b) (W b)) x) v := rfl
    rw [hext_eq, hmc]
  have h_lhs_eq : mvfderiv (I := I) (fun b : M => θ b (W b)) x v =
      mvfderiv (I := I)
        (fun b : M => g.inner b
          (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g f b) (W b)) x v := by
    rw [h_eq_fn]
  rw [h_lhs_eq] at hpair
  have h_grad_inner :
      g.inner x (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g f x)
          ((cov (fun y : M => W y) x) v) =
        θ x ((cov (fun y : M => W y) x) v) := by
    rw [DifferentialGeometry.Geometry.Connection.gradFun_metricDual_mvfderiv]
  have hkey :
      ((cotangentCov cov).toFun θ x v) (W x) =
        g.inner x
          ((cov (fun y => DifferentialGeometry.Geometry.Operator.gradFun (I := I) g f y) x) v)
          (W x) := by
    have hlhs := hmc'
    rw [h_grad_inner] at hlhs
    linarith [hlhs, hpair]
  rw [show w = W x from hWx.symm]
  rw [hkey]

end CovariantDerivative
