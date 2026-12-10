module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.SeparatingSegments
public import DifferentialGeometry.Geometry.Metric.Distance.SeparatedSidePoint

public section

set_option autoImplicit false
noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Metric.Distance

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_pointed_metric_line_of_separating_sets
    (X : PointedRiemannianSeq.{u, uE, uH} I) (L : PointedRiemannianManifold.{u, uE, uH} I)
    {subseq : ℕ → ℕ} {Phi : Convergence.PointedRiemannianConvergenceMaps X L subseq}
    (C : Convergence.MetricConvergenceData Phi)
    (href : ∀ n, (C.domain n).referenceMetric = (C.domain n).limitMetric)
    (hcomplete : MetricComplete L) (hconn : ConnectedSpace L.M)
    {S V W : ∀ n, Set (X.obj (subseq n)).M}
    (hV : ∀ n, IsOpen (V n)) (hW : ∀ n, IsOpen (W n))
    (hdisj : ∀ n, Disjoint (V n) (W n)) {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ n, ∀ z ∈ S n,
      riemannianEDistOf (X.obj (subseq n)).metric (X.obj (subseq n)).basepoint z ≤ ENNReal.ofReal B)
    (hcompact : ∀ n (A : ℝ), B < A →
      IsCompact (riemannianClosedBallOf (X.obj (subseq n)).metric
        (X.obj (subseq n)).basepoint (3 * A + 1)))
    (hpoints : ∀ A : ℝ, B < A → ∀ᶠ n in atTop,
      riemannianClosedBallOf (X.obj (subseq n)).metric
          (X.obj (subseq n)).basepoint (3 * A) \ S n ⊆ V n ∪ W n ∧
      (∃ p ∈ V n, ∃ q ∈ W n,
        ENNReal.ofReal A ≤
          riemannianEDistOf (X.obj (subseq n)).metric (X.obj (subseq n)).basepoint p ∧
        riemannianEDistOf (X.obj (subseq n)).metric (X.obj (subseq n)).basepoint p <
          ENNReal.ofReal (3 * A) ∧
        ENNReal.ofReal A ≤
          riemannianEDistOf (X.obj (subseq n)).metric (X.obj (subseq n)).basepoint q ∧
        riemannianEDistOf (X.obj (subseq n)).metric (X.obj (subseq n)).basepoint q <
          ENNReal.ofReal (3 * A))) :
    ∃ line : ℝ → L.M, ∀ a b : ℝ,
      riemannianEDistOf L.metric (line a) (line b) = ENNReal.ofReal |a - b| := by
  classical
  apply Convergence.exists_pointed_metric_line_of_eventual_minimizing_segments_intersecting_bounded_sets
    C href hcomplete hconn S hB hS
  intro R hR
  filter_upwards [hpoints R hR] with n hn
  obtain ⟨hcov, p, hpV, q, hqW, hpA, hp3A, hqA, hq3A⟩ := hn
  have hR0 : 0 < R := hB.trans_lt hR
  have hcov' : riemannianBallOf (X.obj (subseq n)).metric
      (X.obj (subseq n)).basepoint (3 * R) \ S n ⊆ V n ∪ W n := by
    intro z hz
    refine hcov ⟨?_, hz.2⟩
    change riemannianEDistOf (X.obj (subseq n)).metric
      (X.obj (subseq n)).basepoint z ≤ ENNReal.ofReal (3 * R)
    exact le_of_lt hz.1
  obtain ⟨p', hp'V, hp'd⟩ :=
    exists_mem_riemannianEDistOf_eq_of_ball_diff_subset (X.obj (subseq n)).metric
      (hV n) (hW n) (hdisj n) hB hR (hS n) hcov' hpV hpA hp3A
  obtain ⟨q', hq'W, hq'd⟩ :=
    exists_mem_riemannianEDistOf_eq_of_ball_diff_subset (X.obj (subseq n)).metric
      (hW n) (hV n) (hdisj n).symm hB hR (hS n) (by rw [union_comm]; exact hcov')
      hqW hqA hq3A
  have hp'le : riemannianEDistOf (X.obj (subseq n)).metric
      (X.obj (subseq n)).basepoint p' ≤ ENNReal.ofReal R := hp'd.le
  have hq'le : riemannianEDistOf (X.obj (subseq n)).metric
      (X.obj (subseq n)).basepoint q' ≤ ENNReal.ofReal R := hq'd.le
  obtain ⟨gamma, hgamma0, hgamma1, hgammaSmooth, hgammaMem, hgammaMin⟩ :=
    exists_distance_parametrized_minimizer_in_closedBall (X.obj (subseq n)).metric
      (X.obj (subseq n)).basepoint p' q' hR0.le hp'le hq'le (hcompact n R hR)
  let length := (riemannianEDistOf (X.obj (subseq n)).metric p' q').toReal
  have hlength : 0 ≤ length := ENNReal.toReal_nonneg
  have hinter : ∃ t ∈ Icc 0 length, gamma t ∈ S n := by
    by_contra hmiss
    simp only [not_exists, not_and] at hmiss
    have hZ : gamma '' Icc 0 length ⊆ V n ∪ W n := by
      rintro _ ⟨t, ht, rfl⟩
      exact hcov ⟨hgammaMem t ht, hmiss t ht⟩
    have hpre : IsPreconnected (gamma '' Icc 0 length) :=
      isPreconnected_Icc.image gamma hgammaSmooth.continuousOn
    rcases hpre.subset_or_subset (hV n) (hW n) (hdisj n) hZ with hZV | hZW
    · have hq'V : q' ∈ V n := hZV ⟨length, ⟨hlength, le_rfl⟩, hgamma1⟩
      exact (disjoint_left.mp (hdisj n) hq'V) hq'W
    · have hp'W : p' ∈ W n := hZW ⟨0, ⟨le_rfl, hlength⟩, hgamma0⟩
      exact (disjoint_left.mp (hdisj n) hp'V) hp'W
  refine ⟨gamma, length, hlength, hgammaMin, hinter, ?_, ?_⟩
  · rw [hgamma0, hp'd, ENNReal.toReal_ofReal hR0.le]
  · rw [hgamma1, hq'd, ENNReal.toReal_ofReal hR0.le]

end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
