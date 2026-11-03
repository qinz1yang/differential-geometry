module

public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry.Parseval
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Iterates

@[expose] public section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace Filter CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric (fiberNormSqComponent riemannianFiberNormSq
  riemannianFiberNormSq_eq_sum_component_sq_of_basis
  riemannianFiberNormSq_covGradBundleEquiv_symm_eq_sum_slice riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor0SNabla

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_covGradBundleEquiv_symm_slice_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (T : TensorRSSpace r (s + 1) I x)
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


end Elliptic
end Analysis
end DifferentialGeometry
