module

public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.TensorField.Evaluation
public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.WithinTower

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric.Comparison

open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

omit [T2Space M] [SigmaCompactSpace M] in
theorem MetricComparisonOn.jet_eq_of_genuine_towers
    {h : ℝ → SmoothRiemannianMetric I N} {g : ℝ → SmoothRiemannianMetric ThreeSpaceModel M}
    {F : N → M} {U : Set N} {J : Set ℝ} {order : ℕ} {eps : ℝ}
    (C : MetricComparisonOn h g F U J order eps) (hJ : UniqueDiffOn ℝ J)
    (A B : ℕ → ℝ → Tensor0SField (I := I) (M := N) (n := ∞) 2)
    (hA : ∀ q s, s ∈ J → ∀ y ∈ U,
      HasDerivWithinAt (fun r => A q r y) (A (q + 1) s y) J s)
    (hB : ∀ q s, s ∈ J → ∀ y ∈ U,
      HasDerivWithinAt (fun r => B q r y) (B (q + 1) s y) J s)
    (hzero : ∀ s ∈ J, ∀ y ∈ U, ∀ v : Fin 2 → TangentSpace I y,
      C.pullback s y v - (h s).inner y (v 0) (v 1) = A 0 s y v - B 0 s y v) :
    ∀ q s, s ∈ J → ∀ y ∈ U, C.jet q s y = A q s y - B q s y := by
  intro q s hs y hy
  ext v
  apply DifferentialGeometry.Analysis.derivWithin_tower_eq_of_hasDerivWithinAt hJ
    (fun j r => C.jet j r y v) (fun j r => A j r y v - B j r y v)
    (fun j r hr => C.jet_succ j r hr y hy v) ?_ ?_ q s hs
  · intro j r hr
    exact ((tensor0SEvalCLM (I := I) (M := N) (x := y) v).hasFDerivAt.comp_hasDerivWithinAt
      r (hA j r hr y hy)).sub
      ((tensor0SEvalCLM (I := I) (M := N) (x := y) v).hasFDerivAt.comp_hasDerivWithinAt
        r (hB j r hr y hy))
  · intro r hr
    exact (C.jet_zero r y v).trans (hzero r hr y hy v)

end DifferentialGeometry.Geometry.Metric.Comparison
