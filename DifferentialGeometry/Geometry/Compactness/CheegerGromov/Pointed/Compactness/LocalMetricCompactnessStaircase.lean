module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.BallGeometry
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.BoundedGeometry
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.LocalMetricCompactnessSeed

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

open _root_.Bundle Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

def StaircaseMetricCompactSeedFrontier
    (Y : PointedRiemannianSeq.{u, uE, uH} (I := I)) : Prop :=
  SeqMetricComplete (I := I) Y →
  (∀ i : ℕ,
    let _ : TopologicalSpace (Y.obj i).M := (Y.obj i).topology
    ConnectedSpace (Y.obj i).M) →
  BaseInjBound (I := I) Y →
  Nonempty (SeqBallGeometry (I := I) Y) →
  ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
    ∃ b : Gluing.MetricCompactness.MetricCompactSeed (I := I) (Y.subseq ψ),
      Nonempty (BoundedGeometry.NormalChart.BoundedGeometryNormalChartData (I := I) (Y.subseq ψ) b.decay)

def StaircaseApproximateIsometryFrontier
    (Y : PointedRiemannianSeq.{u, uE, uH} (I := I)) : Prop :=
  (hcomplete : SeqMetricComplete (I := I) Y) →
  (hconnected : ∀ i : ℕ,
    let _ : TopologicalSpace (Y.obj i).M := (Y.obj i).topology
    ConnectedSpace (Y.obj i).M) →
  (_hinj : BaseInjBound (I := I) Y) →
  (_hball : Nonempty (SeqBallGeometry (I := I) Y)) →
  HasSubsequencePairwiseApproximateIsometries (I := I) Y
    (fun k => CheegerGromov.Pointed.Metric.properMetricOn (I := I) (Y.obj k) (hcomplete.complete k) (hconnected k))

theorem exists_local_pointed_metric_compactness_of_staircaseApproximateIsometryFrontier
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
      ConnectedSpace (X.obj i).M)
    (hinj : BaseInjBound (I := I) X)
    (hjets : ∀ A : ℝ, 0 < A → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
        let _ : ChartedSpace H (X.obj i).M := (X.obj i).charted
        let _ : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
        let _ : T2Space (X.obj i).M := (X.obj i).t2
        let _ : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
        ∀ x : (X.obj i).M,
          riemannianEDistOf (I := I) (X.obj i).metric (X.obj i).basepoint x ≤
            ENNReal.ofReal A → CurvatureOperator.Derivatives.curvDerivNorm (I := I) p (X.obj i).metric x ≤ C)
    (hfrontier : ∀ Y : PointedRiemannianSeq.{u, uE, uH} (I := I),
      StaircaseApproximateIsometryFrontier (I := I) Y) :
    ∃ P : Convergence.MetricCompactLimit (I := I) X,
      (∀ k : ℕ, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) ∧
      (∀ k : ℕ,
        let D := P.convergence.metrics.domain k
        let _ : TopologicalSpace (Convergence.MetricSourceDomain (I := I) P.maps k) := D.topology
        let _ : ChartedSpace H (Convergence.MetricSourceDomain (I := I) P.maps k) := D.charted
        let _ : IsManifold I ∞ (Convergence.MetricSourceDomain (I := I) P.maps k) := D.smooth
        D.referenceMetric = D.limitMetric) ∧
      (let _ : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M) := by
  obtain ⟨φ, hφ, hball⟩ := exists_subseq_seqBallGeometry_of_local_jets (I := I) X hjets
  obtain ⟨σ, hσ, hpair⟩ :=
    hfrontier (X.subseq φ) (hcomplete.subseq φ)
      (PointedRiemannianSeq.connected_subseq hconnected φ) (hinj.subseq φ) hball
  have hpairX : ApproximateIsometry.PairwiseApproximation.HasPairwiseApproximateIsometries (I := I) (X := X.subseq (φ ∘ σ))
      (fun k => CheegerGromov.Pointed.Metric.properMetricOn (I := I) (X.obj ((φ ∘ σ) k))
        (hcomplete.complete ((φ ∘ σ) k)) (hconnected ((φ ∘ σ) k))) := hpair
  obtain ⟨C⟩ :=
    exists_connectedCanonicalMetricCompactness_of_hasSubsequencePairwiseApproximateIsometries
      (I := I) X hcomplete hconnected ⟨φ ∘ σ, hφ.comp hσ, hpairX⟩
  exact ⟨C.canonical.compactness, C.canonical.domain_eq_canonical,
    C.canonical.reference_eq_limit, C.connected⟩

theorem staircaseApproximateIsometryFrontier_of_metricCompactSeedFrontier
    (hseed : ∀ Y : PointedRiemannianSeq.{u, uE, uH} (I := I),
      StaircaseMetricCompactSeedFrontier (I := I) Y) :
    ∀ Y : PointedRiemannianSeq.{u, uE, uH} (I := I),
      StaircaseApproximateIsometryFrontier (I := I) Y := by
  intro Y hcomplete hconnected hinj hball
  obtain ⟨ψ, hψ, b, hd⟩ := hseed Y hcomplete hconnected hinj hball
  obtain ⟨psi, hpsi, hpair⟩ :=
    b.exists_pairwise_approximate_isometry_subsequence_of_bounded_geometry
      (Classical.choice hd) (hcomplete.subseq ψ)
      (PointedRiemannianSeq.connected_subseq hconnected ψ)
  exact ⟨ψ ∘ psi, hψ.comp hpsi, hpair⟩

theorem hasSubsequencePairwiseApproximateIsometries_of_seqBoundedGeometry
    (Y : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) Y)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (Y.obj i).M := (Y.obj i).topology
      ConnectedSpace (Y.obj i).M)
    (hgeom : SeqBoundedGeometry (I := I) Y)
    (hinj : BaseInjBound (I := I) Y) :
    HasSubsequencePairwiseApproximateIsometries (I := I) Y
      (fun k => CheegerGromov.Pointed.Metric.properMetricOn (I := I) (Y.obj k) (hcomplete.complete k) (hconnected k)) := by
  let b : Gluing.MetricCompactness.MetricCompactSeed (I := I) Y :=
    metricCompactSeedOfBoundedGeometry (I := I) Y hcomplete hgeom hinj hconnected
  have hd : Nonempty (BoundedGeometry.NormalChart.BoundedGeometryNormalChartData (I := I) Y b.decay) :=
    BoundedGeometry.NormalChart.nonempty_bounded_geometry_normal_chart_data (I := I) Y hcomplete hconnected hgeom
      b.decay b.realizes
  obtain ⟨psi, hpsi, hpair⟩ :=
    b.exists_pairwise_approximate_isometry_subsequence_of_bounded_geometry
      (Classical.choice hd) hcomplete hconnected
  exact ⟨psi, hpsi, hpair⟩

theorem staircaseMetricCompactSeedFrontier_of_seqBoundedGeometry
    (Y : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hgeom : SeqBoundedGeometry (I := I) Y) :
    StaircaseMetricCompactSeedFrontier (I := I) Y := by
  intro hcomplete hconnected hinj _hball
  exact exists_metricCompactSeed_of_seqBoundedGeometry (I := I) Y hcomplete hconnected
    hgeom hinj

theorem staircaseApproximateIsometryFrontier_of_seqBoundedGeometry
    (Y : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hgeom : SeqBoundedGeometry (I := I) Y) :
    StaircaseApproximateIsometryFrontier (I := I) Y :=
  fun hcomplete hconnected hinj _hball =>
    hasSubsequencePairwiseApproximateIsometries_of_seqBoundedGeometry (I := I) Y
      hcomplete hconnected hgeom hinj

theorem exists_local_pointed_metric_compactness_of_staircaseMetricCompactSeedFrontier
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconnected : ∀ i : ℕ,
      let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
      ConnectedSpace (X.obj i).M)
    (hinj : BaseInjBound (I := I) X)
    (hjets : ∀ A : ℝ, 0 < A → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.obj i).M := (X.obj i).topology
        let _ : ChartedSpace H (X.obj i).M := (X.obj i).charted
        let _ : IsManifold I ∞ (X.obj i).M := (X.obj i).smooth
        let _ : T2Space (X.obj i).M := (X.obj i).t2
        let _ : SigmaCompactSpace (X.obj i).M := (X.obj i).sigmaCompact
        ∀ x : (X.obj i).M,
          riemannianEDistOf (I := I) (X.obj i).metric (X.obj i).basepoint x ≤
            ENNReal.ofReal A → CurvatureOperator.Derivatives.curvDerivNorm (I := I) p (X.obj i).metric x ≤ C)
    (hseed : ∀ Y : PointedRiemannianSeq.{u, uE, uH} (I := I),
      StaircaseMetricCompactSeedFrontier (I := I) Y) :
    ∃ P : Convergence.MetricCompactLimit (I := I) X,
      (∀ k : ℕ, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) ∧
      (∀ k : ℕ,
        let D := P.convergence.metrics.domain k
        let _ : TopologicalSpace (Convergence.MetricSourceDomain (I := I) P.maps k) := D.topology
        let _ : ChartedSpace H (Convergence.MetricSourceDomain (I := I) P.maps k) := D.charted
        let _ : IsManifold I ∞ (Convergence.MetricSourceDomain (I := I) P.maps k) := D.smooth
        D.referenceMetric = D.limitMetric) ∧
      (let _ : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M) :=
  exists_local_pointed_metric_compactness_of_staircaseApproximateIsometryFrontier (I := I) X
    hcomplete hconnected hinj hjets
    (staircaseApproximateIsometryFrontier_of_metricCompactSeedFrontier (I := I) hseed)


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

end
