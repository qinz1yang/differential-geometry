module

public import DifferentialGeometry.Geometry.Measure.Area.FreeLoopLeastArea
public import DifferentialGeometry.Geometry.Measure.Area.LeastAreaContinuity
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

noncomputable section
open DifferentialGeometry.Geometry.Measure

open Bundle Manifold Set MeasureTheory Topology ContinuousMap Function
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.RicciFlow.Extinction.Width

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

omit [FiniteDimensional ℝ E] in
theorem diskBoundary_eq_topologicalDiskBoundary (θ : Surgery.Topology.Circle) :
    (DifferentialGeometry.Topology.diskBoundary θ : Disk) = diskBoundary θ := rfl

omit [FiniteDimensional ℝ E] in
theorem diskTrace_eq_iff (u : C(Disk, Q)) (γ : ContinuousFreeLoop Q) :
    DifferentialGeometry.Topology.diskTrace u = γ ↔
      ∀ θ : Surgery.Topology.Circle, u (diskBoundary θ) = γ θ := by
  constructor
  · intro h θ
    exact congrFun (congrArg DFunLike.coe h) θ
  · intro h
    exact ContinuousMap.ext h

omit [FiniteDimensional ℝ E] in
theorem mem_spanningDiskCompetitors_iff (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (γ : ContinuousFreeLoop Q) (u : C(Disk, Q)) :
    u ∈ Geometry.spanningDiskCompetitors g γ ↔
      (∀ θ : Surgery.Topology.Circle, u (diskBoundary θ) = γ θ) ∧
        ∃ L : ℝ≥0, ∀ z w : Disk,
          riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w := by
  rw [Geometry.spanningDiskCompetitors, Set.mem_ofPred_eq, diskTrace_eq_iff]

end DifferentialGeometry.RicciFlow.Extinction.Width
