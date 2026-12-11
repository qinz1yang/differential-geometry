module

public import DifferentialGeometry.Geometry.Compactness.NormalizedNeckDetection
public import DifferentialGeometry.Topology.Order.Interval

public section

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

open DifferentialGeometry.Topology.Manifold.Background
namespace DifferentialGeometry.Geometry.Neck

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_normalizedNeck_sequence_of_pointed_cylinder_limit
    {X : PointedRiemannianSeq.{u, 0, 0} (I := ThreeModel)}
    {L : PointedRiemannianManifold.{u, 0, 0} (I := ThreeModel)} {subseq : ℕ → ℕ}
    (Phi : Convergence.PointedRiemannianConvergenceMaps (I := ThreeModel) X L subseq)
    (C : Convergence.MetricConvergenceData (I := ThreeModel) Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (g : ∀ i, SmoothRiemannianMetric ThreeModel (X.obj i).M)
    (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i)
    (hmetric : ∀ i, (X.obj i).metric = scaleMetric (Q i) (hQ i) (g i))
    (hscalar : ∀ i, Q i = metricScalarAt (g i) (X.obj i).basepoint)
    (mark : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) (e : StaticCap.NeckCylinder ≃ₘ⟮StaticCap.NeckCylinderModel, ThreeModel⟯ L.M)
    (hmark : e (mark, 0) = L.basepoint)
    (hcylinder : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross L.metric e = StaticCap.roundCylinderMetric)
    (eps : ℕ → ℝ) (heps : ∀ i, 0 < eps i) (heps1 : ∀ i, eps i < 1)
    (order : ℕ → ℕ) :
    ∃ tau : ℕ → ℕ, StrictMono tau ∧
      ∃ N : ∀ i, StaticCap.NormalizedNeck (g (subseq (tau i))) (eps i) (order i),
        (∀ i, (N i).center = (X.obj (subseq (tau i))).basepoint) ∧
        (∀ i, (N i).scale = Q (subseq (tau i))) ∧
        (∀ i, (N i).sphereMark = mark) ∧
        ∀ i z, (N i).chart z = Phi.map (tau i) (e z.val) := by
  have hevent (i : ℕ) := DifferentialGeometry.Geometry.Compactness.eventually_normalized_neck_of_pointed_cylinder_limit
    Phi C hcanonical g Q hQ hmetric hscalar mark e hmark hcylinder (heps i) (heps1 i) (order i)
  obtain ⟨tau, htau, hnecks⟩ := extraction_forall_of_eventually hevent
  choose N hcenter hscale hmarks hcharts using hnecks
  exact ⟨tau,htau,N,hcenter,hscale,hmarks,hcharts⟩

end DifferentialGeometry.Geometry.Neck
