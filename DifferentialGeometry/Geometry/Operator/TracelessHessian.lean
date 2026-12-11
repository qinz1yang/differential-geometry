module

public import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.Pullback.Cartan.Cancellation
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
public import DifferentialGeometry.Geometry.Metric.Pullback.Evaluation.DiagonalChainRule
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Geometry.Connection.Coordinates.CovariantDerivativeRealization
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Operator.RoughLaplacian.Hessian
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.Bochner
public import DifferentialGeometry.Geometry.Operator.Hessian
public import DifferentialGeometry.Geometry.Operator.Laplacian

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.LieDerivative (lieDerivMetric lieDerivMetric_smul_vectorField)
open DifferentialGeometry.Geometry.Metric.LieDerivative (cartan_formula_for_lie_deriv_metric)
open DifferentialGeometry.Geometry.Metric.Pullback.Evaluation (deTurck_evalForm_chain_hasDerivWithinAt)
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Coordinates
open Bundle Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {T : ℝ} {hT : 0 < T}

def tracelessHessAt (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) : TensorField.Tensor0SSpace (E := E) (H := H) (I := I) (M := M) 2 x :=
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

omit [CompactSpace M] in
theorem tracelessHess_normSq_continuous [NeZero (Module.finrank ℝ E)]
    (hdim : Module.finrank ℝ E = 2)
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) :
    Continuous (fun x : M => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 2 (tracelessHessAt g f x)) := by
  have hΔ : Continuous (fun x : M => ΔG (I := I) g f x) := (Δ_g_contMDiff g f).continuous
  exact ((continuous_normSq_hessTensor hdim g f).sub ((hΔ.pow 2).div_const 2)).congr
    fun x => (surfaceEntropy_traceFree_hessian_norm g hdim f x).symm

omit [CompactSpace M] in
theorem tracelessHessAt_pullback_scale (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c)
    (ψ : M ≃ₘ⟮I, I⟯ M) (u : C^∞⟮I, M; ℝ⟯) (x : M) (v : Fin 2 → TangentSpace I x) :
    tracelessHessAt (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (scaleMetric c hc g) ψ) (u.comp ψ.toContMDiffMap)
        x v = tracelessHessAt g u (ψ x) (fun j => mfderiv I I ψ x (v j)) := by
  have hv : v = vec2 (v 0) (v 1) := by funext j; fin_cases j <;> rfl
  have hw : (fun j => mfderiv I I ψ x (v j)) =
      vec2 (mfderiv I I ψ x (v 0)) (mfderiv I I ψ x (v 1)) := by
    funext j; fin_cases j <;> rfl
  rw [hw, hv, tracelessHessAt_vec2, tracelessHessAt_vec2, laplacian_pullback_scale,
    ← DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric, hessFun_pullbackCross,
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, scaleMetric_inner, hessFun_scaleMetric]
  simp only [vec2, ↓reduceIte, show ¬((1 : Fin 2) = 0) from by decide]
  field_simp

end DifferentialGeometry.Geometry
