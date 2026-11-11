module

public import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.Pullback.Cartan.Cancellation
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
public import DifferentialGeometry.Geometry.Metric.Pullback.Evaluation.DiagonalChainRule
public import DifferentialGeometry.Geometry.Metric.Path.Composition

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.DeTurck (lieDerivMetric lieDerivMetric_smul_vectorField)
open DifferentialGeometry.RicciFlow.Pullback
  (cartan_formula_for_lie_deriv_metric deTurck_evalForm_chain_hasDerivWithinAt)
open DifferentialGeometry.Tensor0SBundle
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

end DifferentialGeometry.Geometry
