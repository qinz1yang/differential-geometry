import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.CurvatureScale
import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.SoulNormalFlowMap
import DifferentialGeometry.Geometry.Collapse.RescaledLimits.PointedLimit
import DifferentialGeometry.Geometry.Metric.Approximation.NonnegativeSectionalCarrier
import DifferentialGeometry.Geometry.Metric.Pullback.TransportedCarrier
import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.Applications
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Metric.Approximation.NonnegativeSectionalCarrier

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

section Soul

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

end Soul

section Scale

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : ℕ → Type u} [mX : ∀ i, MetricSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, IsManifold I ∞ (X i)] [∀ i, T2Space (TangentBundle I (X i))]
  [∀ i, SigmaCompactSpace (X i)] [∀ i, CompleteSpace (X i)]

end Scale

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Topology

section Carrier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ E HX} [IX.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N]

theorem TransportedCarrier.exists_smooth_sectional_nonneg (hdim : Module.finrank ℝ E = 3)
    {r : ℕ∞} (F : X ≃ₘ^r⟮IX, I⟯ N) (hr : 3 ≤ r) {n : WithTop ℕ∞} (hn : 2 ≤ n)
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : N → Type _))
    (hsec : ∀ (x : N) (v w : TangentSpace I x), 0 ≤ g.sectionalCurvature x v w) :
    ∃ h : SmoothRiemannianMetric IX (TransportedCarrier F.toHomeomorph),
      Riemannian.SectionalBoundedBelow h 0 := by
  have hmr : (2 : WithTop ℕ∞) + 1 ≤ (r : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr hr
  exact MetricSmoothing.exists_smooth_sectional_nonneg_of_finite_metric_of_boundarylessManifold
    hdim le_rfl (TransportedCarrier.metric F g hn hmr)
    (TransportedCarrier.metric_sectionalCurvature_nonneg F g hn hmr hr le_rfl hn hsec)

end Carrier

section Classification

universe v

end Classification

end DifferentialGeometry.Geometry
