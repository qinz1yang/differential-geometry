module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.OriginalSourceConeEmbedding
public import DifferentialGeometry.Geometry.Metric.ConeChart.LocalDistanceCone

@[expose] public section

section

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Neck.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u v
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  RealizedFiniteHorn.metricSpace RealizedFiniteHorn.charted RealizedFiniteHorn.smooth
  RealizedFiniteHorn.sigmaCompact Geometry.Neck.FiniteHorn.EndAngles.metric

theorem RealizedFiniteHorn.exists_marked_original_source_local_distance_cone
    {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (X : NormalizedSequence.{u} eps kappa sigma Phi) (H : RealizedFiniteHorn X.toFlowSequence)
    (angles : Geometry.Neck.FiniteHorn.EndAngles H.horn) [CompactSpace (UniformSpace.Completion angles.quotient)]
    (ray : Geometry.EndRay H.horn.endpoint) (d : ℕ → ℝ) (N : ℕ)
    (C : Geometry.Neck.FiniteHorn.AnnularConvergence H.horn angles ray d)
    (hd : ∀ i, d i ∈ Ioc 0 ray.length)
    (j psi nseq : ℕ → ℕ) (hpsi : StrictMono psi) (hnseq : StrictMono nseq)
    (hQ : ∀ n, 0 < metricScalarAt H.metric (ray.point (d (N + n))))
    {a b lambda R : ℝ} (ha : 0 < a) (hlambda : 0 < lambda)
    (ha1 : a < 1) (h1b : 1 < b) (hR : 0 < R)
    (hscale : Tendsto (fun k => Real.sqrt
      (metricScalarAt H.metric (ray.point (d (N + nseq k))) * d (N + nseq k) ^ 2))
      atTop (𝓝 lambda))
    (hcompact : ∀ n, IsCompact (riemannianClosedBallOf
      (scaleMetric (metricScalarAt H.metric (ray.point (d (N + n)))) (hQ n) H.metric)
      (ray.point (d (N + n))) R))
    (hdiagonal : ∀ i n : ℕ, n ≤ i →
      let scaled := scaleMetric (metricScalarAt H.metric (ray.point (d (N + n)))) (hQ n) H.metric
      let ball := riemannianClosedBallOf scaled (ray.point (d (N + n))) R
      ball ⊆ (H.maps (j i)).source ∧
      Nonempty (Geometry.Metric.Comparison.MetricComparisonOn (fun _ => scaled)
        (fun _ => scaleMetric (metricScalarAt H.metric (ray.point (d (N + n)))) (hQ n)
          ((X.term (H.subseq (j i))).S.base.metric 0)) (H.maps (j i)) ball {0} i
            (1 / ((i : ℝ) + 2))))
    {Q : Type v} [TopologicalSpace Q] [ChartedSpace ThreeSpace Q] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ Q]
    [T2Space Q] [SigmaCompactSpace Q]
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel Q) (V U : TopologicalSpace.Opens Q)
    (hVU : V ≤ U) (q : Q) (hq : q ∈ V)
    (f : ∀ k, PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel Q (X.term (H.subseq (j (psi (nseq k))))).M ∞)
    (G : ℕ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel U)
    (hG : MetricCInfConvergenceOnCompacts G (g.restrictOpen U) (g.restrictOpen U))
    (hsource : ∀ᶠ k in atTop, (U : Set Q) ⊆ (f k).source)
    (hmetric : ∀ᶠ k in atTop, ∀ (x : U) (v w : TangentSpace Topology.Manifold.ThreeSpaceModel x),
      (G k).inner x v w =
        (scaleMetric (metricScalarAt H.metric (ray.point (d (N + nseq k)))) (hQ (nseq k))
          ((X.term (H.subseq (j (psi (nseq k))))).S.base.metric 0)).inner (f k x)
            (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (f k) x v) (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (f k) x w))
    (hbase : ∀ k, f k q = H.maps (j (psi (nseq k))) (ray.point (d (N + nseq k))))
 :
    ∃ e : OpenPartialHomeomorph V (ℝ × UniformSpace.Completion angles.quotient),
      (⟨q, hq⟩ : V) ∈ e.source ∧
      e ⟨q, hq⟩ = (lambda, (angles.classOf ray : UniformSpace.Completion angles.quotient)) ∧
      (∀ x ∈ e.source, 0 < (e x).1) ∧
      ∀ x ∈ e.source, ∀ z ∈ e.source,
        (riemannianEDistOf (g.restrictOpen V) x z).toReal = Metric.coneDistance (e x) (e z) := by
  obtain ⟨D, hD, hoD, hradial, Psi, hemb, hrange, hmarked, hdist, _⟩ :=
    H.exists_marked_original_source_local_cone_embedding X angles ray d N C hd j psi nseq
      hpsi hnseq hQ ha hlambda ha1 h1b hR hscale hcompact hdiagonal
      g V U hVU q hq f G hG hsource hmetric hbase
  let o : D := ⟨(1, (angles.classOf ray : UniformSpace.Completion angles.quotient)), hoD⟩
  have hmark : Psi o = (⟨q, hq⟩ : V) := Subtype.ext (hmarked o rfl)
  have hrange' : range Psi ∈ 𝓝 (Psi o) := by
    have hh : (Subtype.val : V → Q) ⁻¹' range (fun x => (Psi x : Q)) ∈ 𝓝 (Psi o) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (by
        rw [hmarked o rfl]
        exact hrange)
    apply Filter.mem_of_superset hh
    rintro p ⟨x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  obtain ⟨e, he, heo, hpos, hmetric⟩ :=
    DifferentialGeometry.exists_openPartialHomeomorph_isometry_of_scaled_embedding
      (g.restrictOpen V) hD (fun x hx => ha.trans (hradial x hx).1) Psi hemb o hrange'
      hlambda hdist
  rw [hmark] at he heo
  refine ⟨e, he, ?_, hpos, hmetric⟩
  simpa only [o, mul_one] using heo

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end
