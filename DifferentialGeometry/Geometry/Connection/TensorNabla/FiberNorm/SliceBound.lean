module

public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry.Parseval
public import DifferentialGeometry.Geometry.Connection.Laplacian.Iterates

public section


noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace Filter CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Connection.TensorNabla.FiberNorm



open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (fiberNormSqComponent riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (riemannianFiberNormSq_eq_sum_component_sq_of_basis)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry (riemannianFiberNormSq_covGradBundleEquiv_symm_eq_sum_slice)
open DifferentialGeometry.Geometry.TensorField.Reindexing.CovariantSlot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_covGradBundleEquiv_symm_slice_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (T : TensorField.TensorRSSpace r (s + 1) I x)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b)
    (hBorth : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (B i x) (B j x) = if i = j then (1 : ℝ) else 0)
    (i : Fin (Module.finrank ℝ E)) :
    riemannianFiberNormSq (I := I) (M := M) g r s x
        ((covGradBundleEquiv (I := I) (M := M) r s x).symm T (B i x)) ≤
      riemannianFiberNormSq (I := I) (M := M) g r (s + 1) x T := by
  classical
  set eC : Fin (Module.finrank ℝ E) → TangentSpace I x := fun j => B j x with heC_def
  have hnC : Module.finrank ℝ E = Module.finrank ℝ (TangentSpace I x) := rfl
  have horthC : ∀ a b : Fin (Module.finrank ℝ E),
      g.inner x (eC a) (eC b) = if a = b then (1 : ℝ) else 0 := fun a b => hBorth a b
  rw [riemannianFiberNormSq_covGradBundleEquiv_symm_eq_sum_slice (I := I) (M := M)
    g r s x T eC hnC horthC]
  exact Finset.single_le_sum
    (f := fun a => riemannianFiberNormSq (I := I) (M := M) g r s x
      ((covGradBundleEquiv (I := I) (M := M) r s x).symm T (eC a)))
    (fun b _ => riemannianFiberNormSq_nonneg (I := I) (M := M) g r s x _)
    (Finset.mem_univ i)




end DifferentialGeometry.Geometry.Connection.TensorNabla.FiberNorm
