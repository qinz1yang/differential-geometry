module

public import DifferentialGeometry.Geometry.Connection.Hessian
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Sections

@[expose] public section

noncomputable section

open Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

theorem hessian_commutator_with_torsion
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (base : CovariantDerivative I E (TangentSpace I : M → Type _))
    (s : Cₛ^∞⟮I; F, V⟯)
    (x : M) (X Y : TangentSpace I x) :
    (cov.hessian base s x X) Y - (cov.hessian base s x Y) X =
      DifferentialGeometry.Geometry.Curvature.riemannSec cov
        (DifferentialGeometry.Geometry.Curvature.smoothExtensionTangent (I := I) x X)
        (DifferentialGeometry.Geometry.Curvature.smoothExtensionTangent (I := I) x Y) s x -
      cov s x (base.torsion x X Y) := by
  classical
  let Xf : (y : M) → TangentSpace I y :=
    DifferentialGeometry.Geometry.Curvature.smoothExtensionTangent (I := I) x X
  let Yf : (y : M) → TangentSpace I y :=
    DifferentialGeometry.Geometry.Curvature.smoothExtensionTangent (I := I) x Y
  have hXf : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% Xf) x := by
    simpa [Xf] using
      (DifferentialGeometry.Geometry.Curvature.smoothExtensionTangent_contMDiff
        (I := I) x X).mdifferentiableAt (by simp)
  have hYf : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% Yf) x := by
    simpa [Yf] using
      (DifferentialGeometry.Geometry.Curvature.smoothExtensionTangent_contMDiff
        (I := I) x Y).mdifferentiableAt (by simp)
  have hXfx : Xf x = X :=
    DifferentialGeometry.Geometry.Curvature.smoothExtensionTangent_eq (I := I) x X
  have hYfx : Yf x = Y :=
    DifferentialGeometry.Geometry.Curvature.smoothExtensionTangent_eq (I := I) x Y
  have hs : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% (fun y : M => s y)) x :=
    (s.contMDiff.contMDiffAt).of_le (by norm_num)
  have hXY := CovariantDerivative.hessian_apply_of_contMDiffAt
    (cov := cov) (hcov := inferInstance) (base := base)
    (σ := fun y : M => s y) (Y := Yf) (x := x) hs hYf X
  have hYX := CovariantDerivative.hessian_apply_of_contMDiffAt
    (cov := cov) (hcov := inferInstance) (base := base)
    (σ := fun y : M => s y) (Y := Xf) (x := x) hs hXf Y
  rw [hYfx] at hXY
  rw [hXfx] at hYX
  rw [hXY, hYX]
  change (cov (fun y : M => cov s y (Yf y)) x X - cov s x (base Yf x X)) -
      (cov (fun y : M => cov s y (Xf y)) x Y - cov s x (base Xf x Y)) =
    DifferentialGeometry.Geometry.Curvature.riemannSec cov Xf Yf (fun y : M => s y) x -
      cov s x (base.torsion x X Y)
  rw [DifferentialGeometry.Geometry.Curvature.riemannSec_def]
  rw [← hXfx, ← hYfx]
  rw [base.torsion_apply hXf hYf]
  unfold DifferentialGeometry.Geometry.Curvature.covApply
  rw [map_sub, map_sub]
  abel

end DifferentialGeometry.Geometry.Connection
