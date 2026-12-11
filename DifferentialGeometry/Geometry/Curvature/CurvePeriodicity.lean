module

public import DifferentialGeometry.Geometry.Curvature.CurveReparametrization
public import DifferentialGeometry.Topology.Homotopy.LoopModel

public section

noncomputable section

open Set Function Manifold DifferentialGeometry
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem riemannianCurveCurvature_loop_add_period
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → M)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
      (fun t : ℝ => γ (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
    (himm : ∀ x, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (fun t : ℝ => γ (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) x 1 ≠ 0)
    (y : ℝ) :
    riemannianCurveCurvature g
        (fun t : ℝ => γ (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) (y + 1) =
      riemannianCurveCurvature g
        (fun t : ℝ => γ (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) y := by
  have hφ : ContDiff ℝ ∞ (fun t : ℝ => t + 1) := contDiff_id.add contDiff_const
  have hpos : 0 < deriv (fun t : ℝ => t + 1) y := by simp
  have h := riemannianCurveCurvature_reparam_pos (g := g)
    (γ := fun t : ℝ => γ (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
    hsm himm hφ hpos
  have hcomp : (fun t : ℝ => γ (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) ∘
      (fun t : ℝ => t + 1) =
      (fun t : ℝ => γ (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) := by
    funext s
    simp
  rw [hcomp] at h
  exact h.symm

theorem riemannianCurveCurvature_loop_periodic
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle → M)
    (hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
      (fun t : ℝ => γ (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
    (himm : ∀ x, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      (fun t : ℝ => γ (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) x 1 ≠ 0) :
    Function.Periodic (fun y : ℝ => riemannianCurveCurvature g
      (fun t : ℝ => γ (t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) y) 1 :=
  fun y => riemannianCurveCurvature_loop_add_period g γ hsm himm y

end DifferentialGeometry.Geometry
