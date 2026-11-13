module

public import DifferentialGeometry.Geometry.Collapse.TorusModel.LatticeTorus
public import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Metric.DistancePullback
public import DifferentialGeometry.Geometry.Metric.Euclidean
public import DifferentialGeometry.Geometry.Metric.Quotient

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem pullback_euclideanMetric_smul (Λ : TorusPeriods) (n : TorusGroup Λ) :
    Diffeomorph.pullbackMetric (euclideanMetric (E := E3))
      (MulAction.smulDiffeomorph (n := ∞) 𝓘(ℝ, E3) n) = euclideanMetric (E := E3) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Diffeomorph.pullbackMetric_inner]
  have hd : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (MulAction.smulDiffeomorph (n := ∞) 𝓘(ℝ, E3) n) x =
      ContinuousLinearMap.id ℝ E3 := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun y : E3 => y + latticeVec Λ n) x = _
    exact ((hasFDerivAt_id x).add_const (latticeVec Λ n)).fderiv
  rw [hd]
  rfl

theorem exists_torMetric (Λ : TorusPeriods) :
    ∃! h : SmoothRiemannianMetric 𝓘(ℝ, E3) (Tor Λ),
      localPullMetric h (torPi Λ) (torPi_isLocalDiffeomorph Λ) =
        euclideanMetric (E := E3) :=
  exists_unique_metric_of_surjective_localDiffeomorph (euclideanMetric (E := E3)) (torPi Λ)
    (torPi_isLocalDiffeomorph Λ) (torPi_surjective Λ)
    (metricFiberCompatible_quotientMk_of_invariant (euclideanMetric (E := E3))
      (pullback_euclideanMetric_smul Λ))

def torMetric (Λ : TorusPeriods) : SmoothRiemannianMetric 𝓘(ℝ, E3) (Tor Λ) :=
  (exists_torMetric Λ).exists.choose

theorem torMetric_localPull (Λ : TorusPeriods) :
    localPullMetric (torMetric Λ) (torPi Λ) (torPi_isLocalDiffeomorph Λ) =
      euclideanMetric (E := E3) :=
  (exists_torMetric Λ).exists.choose_spec

@[reducible] def torusMetricSpace (Λ : TorusPeriods) : MetricSpace (Tor Λ) :=
  inducedMetricSpace (torMetric Λ)

theorem torusMetricSpace_riemannianEDist_eq_dist (Λ : TorusPeriods) :
    letI := torusMetricSpace Λ
    ∀ a b : Tor Λ,
      riemannianEDistOf (torMetric Λ) a b = ENNReal.ofReal (dist a b) :=
  inducedMetricSpace_hmetric (torMetric Λ)

theorem riemannianEDistOf_euclid (x y : E3) :
    riemannianEDistOf (euclideanMetric (E := E3)) x y = ENNReal.ofReal ‖x - y‖ := by
  have h := Geometry.riemannianEDistOf_standardEuclideanMetric x y
  rw [edist_dist, dist_eq_norm] at h
  exact h

theorem edist_torPi_le (Λ : TorusPeriods) (x y : E3) :
    riemannianEDistOf (torMetric Λ) (torPi Λ x) (torPi Λ y) ≤
      ENNReal.ofReal ‖x - y‖ := by
  have h := Geometry.Metric.edistOf_le_of_quad_of_localDiffeomorph (euclideanMetric (E := E3))
    (torMetric Λ) (torPi Λ) (torPi_isLocalDiffeomorph Λ) (c := 1) one_pos
    (fun x v => by
      have h1 := localPullMetric_inner (torMetric Λ) (torPi Λ)
        (torPi_isLocalDiffeomorph Λ) x v v
      rw [torMetric_localPull] at h1
      rw [← h1, one_mul]) x y
  rw [Real.sqrt_one, ENNReal.ofReal_one, one_mul, riemannianEDistOf_euclid] at h
  exact h

theorem le_edist_torPi (Λ : TorusPeriods) (x y : E3) (r : ℝ)
    (h : ∀ n : TorusGroup Λ, r ≤ ‖x - (y + latticeVec Λ n)‖) :
    ENNReal.ofReal r ≤ riemannianEDistOf (torMetric Λ) (torPi Λ x) (torPi Λ y) := by
  refine le_edistOf_of_coveringMap_localPullMetric (euclideanMetric (E := E3))
    (torMetric Λ) (torPi_isLocalDiffeomorph Λ) (torPi_isCoveringMap Λ)
    (torMetric_localPull Λ) x (torPi Λ y) fun x' hx' => ?_
  obtain ⟨n, hn⟩ := torPi_eq_iff.mp hx'.symm
  rw [riemannianEDistOf_euclid, hn]
  exact ENNReal.ofReal_le_ofReal (h n)

end DifferentialGeometry.Geometry.Collapse
