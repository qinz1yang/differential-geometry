module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Maximal.Flow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.RicciNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Regularity

public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  [BoundarylessManifold I M]

omit [CompactSpace M] in
theorem FlowTo.isSmoothSolutionOn {g₀ : SmoothRiemannianMetric I M} {τ : ℝ} (F : FlowTo g₀ τ) :
    IsSmoothSolutionOn F.S (DifferentialGeometry.Geometry.Curvature.RealTimeInterval.closedOpen 0 _ F.time_pos) :=
  smoothOfSolution F.S F.isSolution

omit [I.Boundaryless] [CompactSpace M] in
theorem FlowTo.Icc_subset_carrier {g₀ : SmoothRiemannianMetric I M} {τ T : ℝ} (F : FlowTo g₀ τ)
    (hT : T < τ) : Icc 0 T ⊆ (RealTimeInterval.closedOpen 0 τ F.time_pos).carrier :=
  fun _ ht => ⟨ht.1, ht.2.trans_lt hT⟩

omit [I.Boundaryless] [CompactSpace M] in
theorem FlowTo.Ioc_subset_regular {g₀ : SmoothRiemannianMetric I M} {τ T : ℝ} (F : FlowTo g₀ τ)
    (hT : T < τ) : Ioc 0 T ⊆ (RealTimeInterval.closedOpen 0 τ F.time_pos).regular :=
  fun _ ht => ⟨ht.1, ht.2.trans_lt hT⟩

end DifferentialGeometry.RicciFlow
