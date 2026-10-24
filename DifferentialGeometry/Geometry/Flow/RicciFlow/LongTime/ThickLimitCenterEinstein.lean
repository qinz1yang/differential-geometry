import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitInterface
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.EinsteinFromScalar

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.RicciFlow.Surgery.Topology
open Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.LongTime

section Algebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M]

theorem ricci_eq_of_normSq_le [T2Space M] (g : SmoothRiemannianMetric ThreeModel M) (x : M)
    (h : normSq0S g x 2 (metricRicciAt g x) ≤ (metricScalarAt g x) ^ 2 / 3) :
    ∀ v w : TangentSpace ThreeModel x,
      ricciTensor g x v w = metricScalarAt g x / 3 * g.inner x v w := by
  intro v w
  exact DifferentialGeometry.PDE.RicciFlow.ricci_eq_of_normSq_le g x h v w


end Algebra

section Flow

variable {V : Type*} [TopologicalSpace V] [ChartedSpace ThreeSpace V]
  [IsManifold ThreeModel ∞ V] [T2Space V] [SigmaCompactSpace V]

theorem ricci_of_scalar_eq_flow (g : ℝ → SmoothRiemannianMetric ThreeModel V) {a b σ₀ : ℝ}
    (hab : a < b) (hpos : 0 < σ₀ + a)
    (hS : DifferentialGeometry.RicciFlow.IsSolutionOn ({ base.metric := g } : DifferentialGeometry.RicciFlow.SolutionOn
      (I := ThreeModel) (M := V) (RealTimeInterval.closed a b hab.le)))
    (hR : ∀ s ∈ Icc a b, ∀ x, metricScalarAt (g s) x = -3 / (2 * (σ₀ + s))) :
    ∀ s ∈ Icc a b, RicciEqualsMetricMultiple (g s) (-(2 * (σ₀ + s))⁻¹) := by
  intro s hs
  exact DifferentialGeometry.PDE.RicciFlow.ricci_eq_of_scalar_eq_of_ricci_flow
    hab hpos hS hR s hs


omit [SigmaCompactSpace V] in
theorem continuousOn_scalar_time (g : ℝ → SmoothRiemannianMetric ThreeModel V) {a b : ℝ}
    (hab : a ≤ b)
    (hS : DifferentialGeometry.RicciFlow.IsSolutionOn ({ base.metric := g } : DifferentialGeometry.RicciFlow.SolutionOn
      (I := ThreeModel) (M := V) (RealTimeInterval.closed a b hab))) (y : V) :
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
