module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.CovariantTwoTensor
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace DifferentialGeometry.Geometry.Neck.MetricComparisonOn

open Set Filter DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff

variable {E H N M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]
  [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]

def singleton
    {h : ℝ → SmoothRiemannianMetric I N} {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M}
    {F : N → M} {U : Set N} {J : Set ℝ} {order : ℕ} {eps : ℝ}
    (C : MetricComparisonOn h g F U J order eps) {t : ℝ} (ht : t ∈ J) :
    MetricComparisonOn h g F U {t} order eps := by
  let jet := fun q s => if q = 0 then C.jet 0 s else 0
  refine {
    pullback := C.pullback
    pullback_eq := C.pullback_eq
    jet := jet
    jet_zero := ?_
    jet_succ := ?_
    equivalence := ?_
    close := ?_ }
  · intro s y v
    exact C.jet_zero s y v
  · intro q s hs y _hy v
    obtain rfl := mem_singleton_iff.mp hs
    simp only [jet, ite_eq_right (Nat.add_one_ne_zero q)]
    change 0 = derivWithin (fun a => (if q = 0 then C.jet 0 a else 0) y v) {s} s
    symm
    apply derivWithin_zero_of_not_accPt
    rw [accPt_iff_clusterPt, inf_principal]
    simp [ClusterPt]
  · intro s hs y hy v
    obtain rfl := mem_singleton_iff.mp hs
    exact C.equivalence _ ht y hy v
  · intro a b hab s hs y hy
    obtain rfl := mem_singleton_iff.mp hs
    by_cases hb : b = 0
    · simpa only [jet, ite_eq_left hb] using C.close a 0 (by omega) _ ht y hy
    · have heps : 0 ≤ eps :=
        (Real.sqrt_nonneg _).trans (C.close 0 0 (by omega) _ ht y hy)
      simp only [jet, ite_eq_right hb]
      rw [Bounds.tensor02CovDerivNormWith, tensor02_cov_deriv_eq_cov_deriv_of_field,
        covDerivOfField_zero_tensor]
      simpa only [ContMDiffSection.coe_zero, Pi.zero_apply, normSq0S, inner0S,
        DifferentialGeometry.Geometry.Metric.MetricFiberData.inner, map_zero, Real.sqrt_zero] using heps

end DifferentialGeometry.Geometry.Neck.MetricComparisonOn

end
