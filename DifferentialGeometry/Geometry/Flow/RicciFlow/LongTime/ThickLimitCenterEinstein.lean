module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitInterface
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.EinsteinFromScalar

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.RicciFlow.Surgery.Topology
open Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.LongTime

section Algebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]

end Algebra

section Flow

variable {V : Type*} [TopologicalSpace V] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace V]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ V] [T2Space V] [SigmaCompactSpace V]

omit [SigmaCompactSpace V] in
theorem ricci_of_scalar_eq_flow (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V) {a b σ₀ : ℝ}
    (hab : a < b) (hpos : 0 < σ₀ + a)
    (hS : DifferentialGeometry.RicciFlow.IsSolutionOn ({ metric := g } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily
      (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := V)) (Analysis.TimeInterval.RealTimeInterval.closed a b hab.le))
    (hR : ∀ s ∈ Icc a b, ∀ x, metricScalarAt (g s) x = -3 / (2 * (σ₀ + s))) :
    ∀ s ∈ Icc a b, RicciEqualsMetricMultiple (g s) (-(2 * (σ₀ + s))⁻¹) := by
  intro s hs
  exact DifferentialGeometry.RicciFlow.ricci_eq_of_scalar_eq_of_ricci_flow
    hab hpos hS hR s hs

omit [SigmaCompactSpace V] in
theorem continuousOn_scalar_time (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V) {a b : ℝ}
    (hab : a ≤ b)
    (hS : DifferentialGeometry.RicciFlow.IsSolutionOn ({ metric := g } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily
      (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := V)) (Analysis.TimeInterval.RealTimeInterval.closed a b hab)) (y : V) :
    ContinuousOn (fun r => metricScalarAt (g r) y) (Icc a b) := by
  have h : ContinuousOn (fun q : ℝ × V => metricScalarAt (g q.1) q.2) (Icc a b ×ˢ univ) :=
    hS.scalarCont
  have hmaps : MapsTo (fun r : ℝ => (r, y)) (Icc a b) (Icc a b ×ˢ (univ : Set V)) :=
    fun r hr => ⟨hr, mem_univ _⟩
  have hf : ContinuousOn (fun r : ℝ => ((r, y) : ℝ × V)) (Icc a b) :=
    (continuous_id.prodMk continuous_const).continuousOn
  exact ContinuousOn.comp (g := fun q : ℝ × V => metricScalarAt (g q.1) q.2)
    (f := fun r : ℝ => ((r, y) : ℝ × V)) h hf hmaps

end Flow
end DifferentialGeometry.RicciFlow.LongTime
