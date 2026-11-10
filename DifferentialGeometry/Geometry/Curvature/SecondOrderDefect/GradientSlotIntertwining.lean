module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

public import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Commutator.GradientField

@[expose] public section

open Bundle Manifold
open scoped ContDiff

local instance DifferentialGeometry.Geometry.Curvature.SecondOrderDefect.GradientSlotIntertwining.leviCivitaConnection_isContMDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [BoundarylessManifold I M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g) ∞ :=
  DifferentialGeometry.Geometry.Connection.LeviCivita_isContMDiff (I := I) g

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SNabla
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem tensor0S_curry_covGradBundleEquiv_unit
    (x : M) (Φ : TangentSpace I x →L[ℝ] TensorRSSpace 0 2 I x)
    (v : TangentSpace I x) :
    tensor0SCurry (I := I) (M := M) 2 x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          covGradBundleEquiv (I := I) (M := M) 0 2 x Φ)
          (unitZeroSec (I := I) (M := M) x)) v =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from Φ v)
        (unitZeroSec (I := I) (M := M) x) := by
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro u
  rw [TensorMultilinear.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)]
  rw [covGradBundleEquiv_apply_toModel (I := I) (M := M) 0 2 x Φ
    (unitZeroSec (I := I) (M := M) x)
    (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x v) u)]
  have hzero : (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
      ((Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x v) u : Fin 3 → E) 0) = v := by
    rw [Fin.cons_zero, ContinuousLinearEquiv.symm_apply_apply]
  have htail : Matrix.vecTail
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x v) u : Fin 3 → E) = u := by
    funext k; rw [Matrix.vecTail, Function.comp_apply, Fin.cons_succ]
  rw [hzero, htail]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem covGradBundleEquiv_tensorCov_unit_curry_eq_abstractCovDeriv
    (g : SmoothRiemannianMetric I M)
    (σ : Cₛ^∞⟮I; TensorRSModel 0 2 ℝ E, (fun y : M => TensorRSSpace 0 2 I y)⟯)
    (x : M) (v : TangentSpace I x) :
    tensor0SCurry (I := I) (M := M) 2 x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          covGradBundleEquiv (I := I) (M := M) 0 2 x
            (tensorRSCovariantDerivative I M 0 2 (leviCivitaConnection (I := I) g)
              (fun y : M => σ y) x))
          (unitZeroSec (I := I) (M := M) x)) v =
      Tensor0SNabla.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g)
        (fun y : M =>
          (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 2 I y from σ y)
            (unitZeroSec (I := I) (M := M) y))
        x v := by
  rw [tensor0S_curry_covGradBundleEquiv_unit (I := I) (M := M) x
    (tensorRSCovariantDerivative I M 0 2 (leviCivitaConnection (I := I) g) (fun y : M => σ y) x) v]
  exact DifferentialGeometry.Geometry.Curvature.covDeriv_unit_eval_eq (I := I) (M := M) g 2 σ x v

end Curvature
end Geometry
end DifferentialGeometry

end
