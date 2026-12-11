module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.PairwiseApproximation.PartialDiffeomorphs
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.PairwiseApproximation.PrescribedRadii
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.CanonicalLimit

public section

set_option autoImplicit false
noncomputable section
open Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_subsequence_bidirectional_pairwise_metric_approximation_within_radius
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k, ConnectedSpace (X.obj k).M)
    {rho : ℝ} (hrho : 0 < rho)
    (hjets : ∀ R : ℝ, 0 < R → R < rho → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, NormalCoordinates.Metric.LocalJetBounds.HasLocalCurvDerivBound (I := I)
        (X.obj k) (X.obj k).basepoint R p C)
    (hinj : ∀ r : ℝ, 0 < r → r < rho → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ k in atTop, ∀ x : (X.obj k).M,
        riemannianEDistOf (I := I) (X.obj k).metric (X.obj k).basepoint x ≤
          ENNReal.ofReal r → Bounds.HasInjRadiusAt (I := I) (X.obj k) x η) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∀ r : ℝ, 0 < r → r < rho → ∀ eps : ℝ, 0 < eps → eps < 1 → ∀ p : ℕ,
        ∃ n₀ : ℕ, ∀ k l : ℕ, n₀ ≤ k → n₀ ≤ l →
          ∃ Ψ : PartialDiffeomorph I I (X.obj (phi k)).M (X.obj (phi l)).M ∞,
            Ψ (X.obj (phi k)).basepoint = (X.obj (phi l)).basepoint ∧
            Nonempty (ApproximateIsometry.MetricApproximation.PartialDiffeomorphMetricApproximation
              (riemannianClosedBallOf (X.obj (phi k)).metric (X.obj (phi k)).basepoint r)
              eps p Ψ (X.obj (phi k)).metric (X.obj (phi l)).metric) ∧
            Nonempty (ApproximateIsometry.MetricApproximation.PartialDiffeomorphMetricApproximation
              (riemannianClosedBallOf (X.obj (phi l)).metric (X.obj (phi l)).basepoint r)
              eps p Ψ.symm (X.obj (phi l)).metric (X.obj (phi k)).metric) := by
  let radii : ℕ → ℝ := fun n => rho - rho / ((n : ℝ) + 2)
  have hpos : ∀ n, 0 < radii n := by
    intro n
    have h := div_lt_self hrho (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < (n : ℝ) + 2)
    exact sub_pos.mpr h
  have hlt : ∀ n, radii n < rho := fun n => sub_lt_self _ (by positivity)
  have hlim : Filter.Tendsto radii atTop (nhds rho) := by
    have hden : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      Filter.tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by norm_num))
        tendsto_natCast_atTop_atTop
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop hden)
  obtain ⟨phi, hphi, hp⟩ :=
    ApproximateIsometry.PairwiseApproximation.exists_subsequence_bidirectional_pairwise_metric_approximation_on_radii X hcomplete hconn radii
      (fun n => (radii n + rho) / 2) (fun n => (hpos n).le)
      (fun n => by linarith [hlt n])
      (fun n p => hjets ((radii n + rho) / 2)
        (by linarith [hpos n]) (by linarith [hlt n]) p)
      (fun n => hinj (radii n) (hpos n) (hlt n))
  refine ⟨phi, hphi, fun r _ hr eps heps heps1 p => ?_⟩
  obtain ⟨q, hq⟩ := (hlim.eventually (eventually_gt_nhds hr)).exists
  obtain ⟨N, hN⟩ := hp q eps heps heps1 p
  refine ⟨N, fun k l hk hl => ?_⟩
  obtain ⟨Ψ, hbase, ⟨hforward⟩, ⟨hreverse⟩⟩ := hN k l hk hl
  exact ⟨Ψ, hbase, ⟨hforward.mono
    (riemannianClosedBallOf_mono _ _ hq.le) le_rfl heps1⟩,
    ⟨hreverse.mono (riemannianClosedBallOf_mono _ _ hq.le) le_rfl heps1⟩⟩

theorem exists_subsequence_pairwise_metric_approximation_within_radius
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k, ConnectedSpace (X.obj k).M)
    {rho : ℝ} (hrho : 0 < rho)
    (hjets : ∀ R : ℝ, 0 < R → R < rho → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, NormalCoordinates.Metric.LocalJetBounds.HasLocalCurvDerivBound (I := I)
        (X.obj k) (X.obj k).basepoint R p C)
    (hinj : ∀ r : ℝ, 0 < r → r < rho → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ k in atTop, ∀ x : (X.obj k).M,
        riemannianEDistOf (I := I) (X.obj k).metric (X.obj k).basepoint x ≤
          ENNReal.ofReal r → Bounds.HasInjRadiusAt (I := I) (X.obj k) x η) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∀ r : ℝ, 0 < r → r < rho → ∀ eps : ℝ, 0 < eps → eps < 1 → ∀ p : ℕ,
        ∃ n₀ : ℕ, ∀ k l : ℕ, n₀ ≤ k → n₀ ≤ l →
          ∃ Ψ : PartialDiffeomorph I I (X.obj (phi k)).M (X.obj (phi l)).M ∞,
            Ψ (X.obj (phi k)).basepoint = (X.obj (phi l)).basepoint ∧
            Nonempty (ApproximateIsometry.MetricApproximation.PartialDiffeomorphMetricApproximation
              (riemannianClosedBallOf (X.obj (phi k)).metric (X.obj (phi k)).basepoint r)
              eps p Ψ (X.obj (phi k)).metric (X.obj (phi l)).metric) := by
  obtain ⟨phi, hphi, hcompare⟩ :=
    exists_subsequence_bidirectional_pairwise_metric_approximation_within_radius
      X hcomplete hconn hrho hjets hinj
  refine ⟨phi, hphi, ?_⟩
  intro r hr hrho eps heps heps1 p
  obtain ⟨N, hN⟩ := hcompare r hr hrho eps heps heps1 p
  refine ⟨N, fun k l hk hl => ?_⟩
  obtain ⟨Ψ, hbase, hfwd, _⟩ := hN k l hk hl
  exact ⟨Ψ, hbase, hfwd⟩

theorem exists_subsequence_pairwise_metric_approximation_of_local_curvature_injectivity_on_balls
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k, ConnectedSpace (X.obj k).M)
    (hjets : ∀ R : ℝ, 0 < R → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, NormalCoordinates.Metric.LocalJetBounds.HasLocalCurvDerivBound (I := I)
        (X.obj k) (X.obj k).basepoint R p C)
    (hinj : ∀ r : ℝ, 0 < r → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ k in atTop, ∀ x : (X.obj k).M,
        riemannianEDistOf (I := I) (X.obj k).metric (X.obj k).basepoint x ≤
          ENNReal.ofReal r → Bounds.HasInjRadiusAt (I := I) (X.obj k) x η) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∀ r : ℝ, 0 < r → ∀ eps : ℝ, 0 < eps → eps < 1 → ∀ p : ℕ,
        ∃ n₀ : ℕ, ∀ k l : ℕ, n₀ ≤ k → n₀ ≤ l →
          ∃ Ψ : PartialDiffeomorph I I (X.obj (phi k)).M (X.obj (phi l)).M ∞,
            Ψ (X.obj (phi k)).basepoint = (X.obj (phi l)).basepoint ∧
            Nonempty (ApproximateIsometry.MetricApproximation.PartialDiffeomorphMetricApproximation
              (riemannianClosedBallOf (X.obj (phi k)).metric (X.obj (phi k)).basepoint r)
              eps p Ψ (X.obj (phi k)).metric (X.obj (phi l)).metric) := by
  apply ApproximateIsometry.PairwiseApproximation.exists_subsequence_pairwise_partialDiffeomorph_metric_approximation X
  intro q phi hphi
  obtain ⟨η, hη, hηbound⟩ := hinj ((q : ℝ) + 1) (by positivity)
  have hsubjets : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, NormalCoordinates.Metric.LocalJetBounds.HasLocalCurvDerivBound (I := I)
        ((X.subseq phi).obj k) ((X.subseq phi).obj k).basepoint ((q : ℝ) + 2) p C := by
    intro p
    obtain ⟨C, hC, hbound⟩ := hjets ((q : ℝ) + 2) (by positivity) p
    exact ⟨C, hC, hphi.tendsto_atTop.eventually hbound⟩
  exact ApproximateIsometry.PairwiseApproximation.exists_subsequence_pairwise_metric_approximation_of_local_curvature_injectivity
    (X.subseq phi) (hcomplete.subseq phi) (fun k => hconn (phi k))
    (by positivity : (0 : ℝ) ≤ (q : ℝ) + 1) (by linarith : (q : ℝ) + 1 < (q : ℝ) + 2)
    hη hsubjets (hphi.tendsto_atTop.eventually hηbound)

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

end

set_option autoImplicit false
noncomputable section
open Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_canonical_metric_compact_limit_with_source_geometry_of_local_curvature_injectivity
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k, ConnectedSpace (X.obj k).M)
    (hjets : ∀ R : ℝ, 0 < R → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, NormalCoordinates.Metric.LocalJetBounds.HasLocalCurvDerivBound (I := I)
        (X.obj k) (X.obj k).basepoint R p C)
    (hinj : ∀ r : ℝ, 0 < r → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ k in atTop, ∀ x : (X.obj k).M,
        riemannianEDistOf (I := I) (X.obj k).metric (X.obj k).basepoint x ≤
          ENNReal.ofReal r → Bounds.HasInjRadiusAt (I := I) (X.obj k) x η) :
    ∃ P : Convergence.MetricCompactLimit (I := I) X,
      (∀ k : ℕ, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) ∧
      (∀ k : ℕ,
        let D := P.convergence.metrics.domain k
        letI : TopologicalSpace (Convergence.MetricSourceDomain (I := I) P.maps k) := D.topology
        letI : ChartedSpace H (Convergence.MetricSourceDomain (I := I) P.maps k) := D.charted
        letI : IsManifold I ∞ (Convergence.MetricSourceDomain (I := I) P.maps k) := D.smooth
        D.referenceMetric = D.limitMetric) ∧
      (letI : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M ∧
       (∀ n, IsCompact (closure (P.maps.source n))) ∧
       (∀ n, IsConnected (P.maps.source n)) ∧
       ∀ n, closure (P.maps.source n) ⊆ P.maps.source (n + 1)) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨phi, hphi, hpair⟩ :=
    exists_subsequence_pairwise_metric_approximation_of_local_curvature_injectivity_on_balls X hcomplete hconn hjets hinj
  apply exists_canonical_metric_compact_limit_with_source_geometry_of_hasSubsequencePairwiseApproximateIsometries
    X hcomplete hconn
  refine ⟨phi, hphi, ?_⟩
  exact ApproximateIsometry.PairwiseApproximation.HasPairwiseApproximateIsometries.of_partial_metric_approximations (X.subseq phi)
    (fun k => CheegerGromov.Pointed.Metric.properMetricOn (X.obj (phi k)) (hcomplete.complete (phi k)) (hconn (phi k))) hpair

theorem exists_canonical_metric_compact_limit_of_local_curvature_injectivity
    (X : PointedRiemannianSeq.{u, uE, uH} (I := I))
    (hcomplete : SeqMetricComplete (I := I) X)
    (hconn : ∀ k, ConnectedSpace (X.obj k).M)
    (hjets : ∀ R : ℝ, 0 < R → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, NormalCoordinates.Metric.LocalJetBounds.HasLocalCurvDerivBound (I := I)
        (X.obj k) (X.obj k).basepoint R p C)
    (hinj : ∀ r : ℝ, 0 < r → ∃ η : ℝ, 0 < η ∧
      ∀ᶠ k in atTop, ∀ x : (X.obj k).M,
        riemannianEDistOf (I := I) (X.obj k).metric (X.obj k).basepoint x ≤
          ENNReal.ofReal r → Bounds.HasInjRadiusAt (I := I) (X.obj k) x η) :
    ∃ P : Convergence.MetricCompactLimit (I := I) X,
      (∀ k : ℕ, P.convergence.metrics.domain k =
        CanonicalMetricCompactness.canonicalSourceData (I := I) P.maps k) ∧
      (∀ k : ℕ,
        let D := P.convergence.metrics.domain k
        letI : TopologicalSpace (Convergence.MetricSourceDomain (I := I) P.maps k) := D.topology
        letI : ChartedSpace H (Convergence.MetricSourceDomain (I := I) P.maps k) := D.charted
        letI : IsManifold I ∞ (Convergence.MetricSourceDomain (I := I) P.maps k) := D.smooth
        D.referenceMetric = D.limitMetric) ∧
      (letI : TopologicalSpace P.limit.M := P.limit.topology
       ConnectedSpace P.limit.M) := by
  obtain ⟨P, hdomain, hreference, hconnected, _hprecompact, _hsourceConnected, _hnested⟩ :=
    exists_canonical_metric_compact_limit_with_source_geometry_of_local_curvature_injectivity
      X hcomplete hconn hjets hinj
  exact ⟨P, hdomain, hreference, hconnected⟩

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

end
