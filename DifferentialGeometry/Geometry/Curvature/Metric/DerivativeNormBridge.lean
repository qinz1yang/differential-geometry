module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Scaling
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormCompatibility

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem iteratedCurvatureTensor_succ_eq_covStep (g : SmoothRiemannianMetric I M) (k : ℕ) :
    iteratedCurvatureTensor g (k + 1) =
      CheegerGromovCompactness.covStep g (4 + k) (iteratedCurvatureTensor g k) := by
  refine DFunLike.ext _ _ (fun x => ?_)
  rw [CheegerGromovCompactness.covStep_apply]
  rfl

omit [SigmaCompactSpace M] in
theorem covStep_heq_of_heq (g : SmoothRiemannianMetric I M) {s s' : ℕ} (hs : s = s')
    {A : Tensor0SField (I := I) (M := M) (n := ∞) s}
    {B : Tensor0SField (I := I) (M := M) (n := ∞) s'} (hAB : HEq A B) :
    HEq (CheegerGromovCompactness.covStep g s A) (CheegerGromovCompactness.covStep g s' B) := by
  subst hs
  cases eq_of_heq hAB
  rfl

omit [SigmaCompactSpace M] in
theorem curvCovDeriv_heq_iteratedCurvatureTensor (g : SmoothRiemannianMetric I M) (k : ℕ) :
    HEq (CheegerGromovCompactness.curvCovDeriv g k) (iteratedCurvatureTensor g k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [CheegerGromovCompactness.curvCovDeriv_succ, CheegerGromovCompactness.curvStep_eq_covStep,
      iteratedCurvatureTensor_succ_eq_covStep]
    exact covStep_heq_of_heq g (Nat.add_comm k 4) ih

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
theorem normSq0S_apply_eq_of_heq (g : SmoothRiemannianMetric I M) (x : M) {s s' : ℕ}
    (hs : s = s') {A : Tensor0SField (I := I) (M := M) (n := ∞) s}
    {B : Tensor0SField (I := I) (M := M) (n := ∞) s'} (hAB : HEq A B) :
    normSq0S g x s (A x) = normSq0S g x s' (B x) := by
  subst hs
  cases eq_of_heq hAB
  rfl

omit [SigmaCompactSpace M] in
theorem curvatureDerivativeNorm_sq_eq_curvDerivNormSq (g : SmoothRiemannianMetric I M) (k : ℕ)
    (x : M) :
    curvatureDerivativeNorm g k x ^ 2 = CheegerGromovCompactness.curvDerivNormSq k g x := by
  rw [curvatureDerivativeNorm_sq_eq_normSq0S, iteratedMetricCovariantDerivative_metricRm04At_eq_iteratedCurvatureTensor,
    CheegerGromovCompactness.curvDerivNormSq]
  exact normSq0S_apply_eq_of_heq g x (Nat.add_comm 4 k)
    (curvCovDeriv_heq_iteratedCurvatureTensor g k).symm

omit [SigmaCompactSpace M] in
theorem curvatureDerivativeNorm_scaleMetric_div (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c)
    (k : ℕ) (x : M) :
    curvatureDerivativeNorm (scaleMetric c hc g) k x =
      curvatureDerivativeNorm g k x / (c * Real.sqrt c ^ k) := by
  rw [curvatureDerivativeNorm_eq_curvDerivNorm, curvatureDerivativeNorm_eq_curvDerivNorm,
    CheegerGromovCompactness.curvDerivNorm_scaleMetric]

end DifferentialGeometry.Geometry.Curvature
