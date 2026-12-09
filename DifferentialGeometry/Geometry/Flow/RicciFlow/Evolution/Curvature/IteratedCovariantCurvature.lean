module

public import DifferentialGeometry.Geometry.Curvature.Metric.CurvatureDerivativeNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.HeatEquation

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [IsManifold I 2 M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}

omit [SigmaCompactSpace M] in
theorem nablaKRm04Field_succ_eq_covStep (S : SolutionFamily (I := I) (M := M)) (t : ℝ)
    (k : ℕ) :
    nablaKRm04Field (I := I) S t (k + 1) =
      CheegerGromovCompactness.covStep (S.metric t) (4 + k)
        (nablaKRm04Field (I := I) S t k) := by
  refine DFunLike.ext _ _ (fun x => ?_)
  rw [CheegerGromovCompactness.covStep_apply]
  rfl

omit [SigmaCompactSpace M] in
theorem nablaKRm04Field_eq_iteratedCurvatureTensor (S : SolutionFamily (I := I) (M := M))
    (t : ℝ) (k : ℕ) :
    nablaKRm04Field (I := I) S t k = iteratedCurvatureTensor (S.metric t) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [nablaKRm04Field_succ_eq_covStep, ih, iteratedCurvatureTensor_succ_eq_covStep]

omit [SigmaCompactSpace M] in
theorem nablaKRm04Field_heq_curvCovDeriv (S : SolutionFamily (I := I) (M := M)) (t : ℝ)
    (k : ℕ) :
    HEq (nablaKRm04Field (I := I) S t k)
      (CheegerGromovCompactness.curvCovDeriv (S.metric t) k) := by
  rw [nablaKRm04Field_eq_iteratedCurvatureTensor]
  exact (curvCovDeriv_heq_iteratedCurvatureTensor (S.metric t) k).symm

omit [SigmaCompactSpace M] in
theorem nablaKRm04NormSqIntrinsic_eq_curvDerivNormSq (S : SolutionFamily (I := I) (M := M))
    (k : ℕ) (t : ℝ) (x : M) :
    nablaKRm04NormSqIntrinsic (I := I) S k t x =
      CheegerGromovCompactness.curvDerivNormSq k (S.metric t) x := by
  rw [nablaKRm04NormSqIntrinsic, CheegerGromovCompactness.curvDerivNormSq]
  exact normSq0S_apply_eq_of_heq (S.metric t) x (Nat.add_comm 4 k)
    (nablaKRm04Field_heq_curvCovDeriv S t k)

omit [SigmaCompactSpace M] in
theorem nablaKRm04NormSqIntrinsic_eq_curvDerivNorm_sq (S : SolutionFamily (I := I) (M := M))
    (k : ℕ) (t : ℝ) (x : M) :
    nablaKRm04NormSqIntrinsic (I := I) S k t x =
      CheegerGromovCompactness.curvDerivNorm k (S.metric t) x ^ 2 := by
  rw [nablaKRm04NormSqIntrinsic_eq_curvDerivNormSq, CheegerGromovCompactness.curvDerivNorm]
  exact (Real.sq_sqrt (normSq0S_nonneg _ x _ _)).symm

omit [SigmaCompactSpace M] in
theorem sqrt_nablaKRm04NormSqIntrinsic_eq_curvDerivNorm (S : SolutionFamily (I := I) (M := M))
    (k : ℕ) (t : ℝ) (x : M) :
    Real.sqrt (nablaKRm04NormSqIntrinsic (I := I) S k t x) =
      CheegerGromovCompactness.curvDerivNorm k (S.metric t) x := by
  rw [nablaKRm04NormSqIntrinsic_eq_curvDerivNormSq]
  rfl

end DifferentialGeometry.RicciFlow
