import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.TensorCommutator
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.TensorAction.HomBundleLeibniz

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace Filter CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor0SNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]

omit [I.Boundaryless] in
omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
theorem riemannSec_tensorCov_apply_eval
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (X W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (τ : Cₛ^∞⟮I; TensorRSModel r s ℝ E, (fun x : M => TensorRSSpace r s I x)⟯)
    (Y : Cₛ^∞⟮I; Tensor0SModel r ℝ E, (fun x : M => Tensor0SSpace r I x)⟯)
    (x : M) (u : Fin s → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
            riemannSec (tensorCov (I := I) g r s)
              (fun b => X b) (fun b => W b) (fun b => τ b) x) (Y x)) u =
      Tensor0SSpace.toModel
          (riemannSec (tensor0SCovariantDerivative I M s (LeviCivita (I := I) g))
            (fun b => X b) (fun b => W b)
            (fun b => (show Tensor0SSpace r I b →L[ℝ] Tensor0SSpace s I b from τ b) (Y b)) x) u -
        Tensor0SSpace.toModel
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from τ x)
            (riemannSec (tensor0SCovariantDerivative I M r (LeviCivita (I := I) g))
              (fun b => X b) (fun b => W b) (fun b => Y b) x)) u := by
  classical
  have hkey :=
    HomConnection.riemannSec_homBundle_apply_eq I M
      (Tensor0SModel r ℝ E) (fun x : M => Tensor0SSpace r I x)
      (Tensor0SModel s ℝ E) (fun x : M => Tensor0SSpace s I x)
      (tensor0SCovariantDerivative I M r (LeviCivita (I := I) g))
      (tensor0SCovariantDerivative I M s (LeviCivita (I := I) g))
      X W τ Y x
  have heq :
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          riemannSec (tensorCov (I := I) g r s)
            (fun b => X b) (fun b => W b) (fun b => τ b) x) (Y x) =
        riemannSec (tensor0SCovariantDerivative I M s (LeviCivita (I := I) g))
            (fun b => X b) (fun b => W b)
            (HomConnection.pairedSection (M := M)
              (U := fun x : M => Tensor0SSpace r I x) (V := fun x : M => Tensor0SSpace s I x)
              (fun b => τ b) (fun b => Y b)) x -
          (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from τ x)
            (riemannSec (tensor0SCovariantDerivative I M r (LeviCivita (I := I) g))
              (fun b => X b) (fun b => W b) (fun b => Y b) x) := hkey
  rw [heq, Tensor0SSpace.toModel_sub, sub_apply]
  rfl

end Connection
end Geometry
end DifferentialGeometry

end
