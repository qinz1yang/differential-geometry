module

public import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.Pullback.Cartan.Cancellation
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
public import DifferentialGeometry.Geometry.Metric.Pullback.Evaluation.DiagonalChainRule
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Geometry.Connection.Coordinates.CovariantDerivativeRealization
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Operator.RoughLaplacian.Hessian

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.DeTurck (lieDerivMetric lieDerivMetric_smul_vectorField)
open DifferentialGeometry.RicciFlow.Pullback
  (cartan_formula_for_lie_deriv_metric deTurck_evalForm_chain_hasDerivWithinAt)
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open Bundle Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {T : ℝ} {hT : 0 < T}

def tracelessHessAt (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) : Tensor0SSpace (E := E) (H := H) (I := I) (M := M) 2 x :=
  hessTensorAt g f x - (ΔG g f x / 2) • metricTensor0S g x

omit [T2Space M] [CompactSpace M] in
theorem tracelessHessAt_vec2 (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) (v w : TangentSpace I x) :
    tracelessHessAt g f x (vec2 v w) = hessFun g f x v w - ΔG g f x / 2 * g.inner x v w := by
  simp only [tracelessHessAt, sub_apply,
    smul_apply, hessTensorAt_apply, metricTensor0S_apply, smul_eq_mul]
  rfl

omit [CompactSpace M] in
theorem tracelessHessAt_frameTuple (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (x₀ x : M) (n : Fin 2 → CoordinateIdx (𝕜 := ℝ) E) :
    tracelessHessAt g f x (frameTuple (coordinateFrameAt (I := I) x₀) x n) =
      iterCov g 0 (Tensor0SField.fromScalarField (∞ : WithTop ℕ∞) f f.contMDiff) 2 x
          (frameTuple (coordinateFrameAt (I := I) x₀) x n) -
        ΔG g f x / 2 * g.inner x (coordinateFrameAt (I := I) x₀ (n 0) x)
          (coordinateFrameAt (I := I) x₀ (n 1) x) := by
  have hv : frameTuple (coordinateFrameAt (I := I) x₀) x n =
      vec2 (coordinateFrameAt (I := I) x₀ (n 0) x) (coordinateFrameAt (I := I) x₀ (n 1) x) := by
    funext i; fin_cases i <;> rfl
  have hv' : frameTuple (coordinateFrameAt (I := I) x₀) x n =
      ![coordinateFrameAt (I := I) x₀ (n 0) x, coordinateFrameAt (I := I) x₀ (n 1) x] := by
    funext i; fin_cases i <;> rfl
  rw [hv, tracelessHessAt_vec2, ← hv, hv']
  congr 1
  change _ = covStep g 1 (covStep g 0 (Tensor0SField.fromScalarField (∞ : WithTop ℕ∞) f
    f.contMDiff)) x _
  rw [← duSec_eq_covStep_fromScalarField, covStep_duSec_apply_vec]

end DifferentialGeometry.Geometry
