import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.DomainMetric
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RecenterAux
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Construction
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Defs
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Maps
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Construction.Immersion
import DifferentialGeometry.Geometry.Metric.Pullback.Cross
import DifferentialGeometry.Geometry.Metric.Scaling
import DifferentialGeometry.Topology.Homotopy.LoopModel
import DifferentialGeometry.Topology.Manifold.Background
import DifferentialGeometry.Geometry.Compactness.NormalizedNeckDetection

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem eventually_normalizedNeck_of_pointed_cylinder_limit
    {X : PointedRiemannianSeq.{u, 0, 0} (I := ThreeModel)}
    {L : PointedRiemannianManifold.{u, 0, 0} (I := ThreeModel)} {subseq : ℕ → ℕ}
    (Phi : PointedRiemannianConvergenceMaps (I := ThreeModel) X L subseq)
    (C : MetricConvergenceData (I := ThreeModel) Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (g : ∀ i, SmoothRiemannianMetric ThreeModel (X.obj i).M)
    (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i)
    (hmetric : ∀ i, (X.obj i).metric = scaleMetric (Q i) (hQ i) (g i))
    (hscalar : ∀ i, Q i = metricScalarAt (g i) (X.obj i).basepoint)
    (mark : Sphere 2) (e : NeckCylinder ≃ₘ⟮NeckCylinderModel, ThreeModel⟯ L.M)
    (hmark : e (mark, 0) = L.basepoint)
    (hcylinder : Diffeomorph.pullbackMetricCross L.metric e = roundCylinderMetric)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (k : ℕ) :
    ∀ᶠ i in atTop, ∃ N : NormalizedNeck (g (subseq i)) δ k,
      N.center = (X.obj (subseq i)).basepoint ∧ N.scale = Q (subseq i) ∧
      N.sphereMark = mark ∧
      ∀ z : neckBuffer δ, N.chart z = Phi.map i (e z.val) :=
  DifferentialGeometry.Geometry.NormalizedNeck.eventually_normalized_neck_of_pointed_cylinder_limit
    Phi C hcanonical g Q hQ hmetric hscalar mark e hmark hcylinder hδ hδ1 k

theorem exists_normalizedNeck_sequence_of_pointed_cylinder_limit
    {X : PointedRiemannianSeq.{u, 0, 0} (I := ThreeModel)}
    {L : PointedRiemannianManifold.{u, 0, 0} (I := ThreeModel)} {subseq : ℕ → ℕ}
    (Phi : PointedRiemannianConvergenceMaps (I := ThreeModel) X L subseq)
    (C : MetricConvergenceData (I := ThreeModel) Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (g : ∀ i, SmoothRiemannianMetric ThreeModel (X.obj i).M)
    (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i)
    (hmetric : ∀ i, (X.obj i).metric = scaleMetric (Q i) (hQ i) (g i))
    (hscalar : ∀ i, Q i = metricScalarAt (g i) (X.obj i).basepoint)
    (mark : Sphere 2) (e : NeckCylinder ≃ₘ⟮NeckCylinderModel, ThreeModel⟯ L.M)
    (hmark : e (mark, 0) = L.basepoint)
    (hcylinder : Diffeomorph.pullbackMetricCross L.metric e = roundCylinderMetric)
    (eps : ℕ → ℝ) (heps : ∀ i, 0 < eps i) (heps1 : ∀ i, eps i < 1)
    (order : ℕ → ℕ) :
    ∃ tau : ℕ → ℕ, StrictMono tau ∧
      ∃ N : ∀ i, NormalizedNeck (g (subseq (tau i))) (eps i) (order i),
        (∀ i, (N i).center = (X.obj (subseq (tau i))).basepoint) ∧
        (∀ i, (N i).scale = Q (subseq (tau i))) ∧
        (∀ i, (N i).sphereMark = mark) ∧
        ∀ i z, (N i).chart z = Phi.map (tau i) (e z.val) := by
  have hevent (i : ℕ) := eventually_normalizedNeck_of_pointed_cylinder_limit
    Phi C hcanonical g Q hQ hmetric hscalar mark e hmark hcylinder (heps i) (heps1 i) (order i)
  obtain ⟨tau, htau, hnecks⟩ := extraction_forall_of_eventually hevent
  choose N hcenter hscale hmarks hcharts using hnecks
  exact ⟨tau,htau,N,hcenter,hscale,hmarks,hcharts⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
