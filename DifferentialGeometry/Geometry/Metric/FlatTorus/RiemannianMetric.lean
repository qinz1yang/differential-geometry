module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.LatticeQuotient
public import DifferentialGeometry.Geometry.Metric.Euclidean.EDist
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

namespace DifferentialGeometry.FlatTorus

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

theorem pullback_euclideanMetric_smul (Λ : LatticePeriods) (n : TorusGroup Λ) :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (euclideanMetric (E := E3))
      (MulAction.smulDiffeomorph (n := ∞) 𝓘(ℝ, E3) n) = euclideanMetric (E := E3) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner]
  have hd : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (MulAction.smulDiffeomorph (n := ∞) 𝓘(ℝ, E3) n) x =
      ContinuousLinearMap.id ℝ E3 := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun y : E3 => y + LatticePeriods.latticeVec Λ n) x = _
    exact ((hasFDerivAt_id x).add_const (LatticePeriods.latticeVec Λ n)).fderiv
  rw [hd]
  rfl

theorem exists_torMetric (Λ : LatticePeriods) :
    ∃! h : SmoothRiemannianMetric 𝓘(ℝ, E3) (Tor Λ),
      localPullMetric h (torPi Λ) (torPi_isLocalDiffeomorph Λ) =
        euclideanMetric (E := E3) :=
  exists_unique_metric_of_surjective_localDiffeomorph (euclideanMetric (E := E3)) (torPi Λ)
    (torPi_isLocalDiffeomorph Λ) (torPi_surjective Λ)
    (metricFiberCompatible_quotientMk_of_invariant (euclideanMetric (E := E3))
      (pullback_euclideanMetric_smul Λ))

def torMetric (Λ : LatticePeriods) : SmoothRiemannianMetric 𝓘(ℝ, E3) (Tor Λ) :=
  (exists_torMetric Λ).exists.choose

theorem torMetric_localPull (Λ : LatticePeriods) :
    localPullMetric (torMetric Λ) (torPi Λ) (torPi_isLocalDiffeomorph Λ) =
      euclideanMetric (E := E3) :=
  (exists_torMetric Λ).exists.choose_spec

@[reducible] def torusMetricSpace (Λ : LatticePeriods) : MetricSpace (Tor Λ) :=
  inducedMetricSpace (torMetric Λ)

attribute [local instance] torusMetricSpace

theorem torusMetricSpace_riemannianEDist_eq_dist (Λ : LatticePeriods) :
    letI := torusMetricSpace Λ
    ∀ a b : Tor Λ,
      riemannianEDistOf (torMetric Λ) a b = ENNReal.ofReal (dist a b) :=
  inducedMetricSpace_hmetric (torMetric Λ)

theorem le_dist_of_ofReal_le (Λ : LatticePeriods) (a b : Tor Λ) (r : ℝ)
    (h : ENNReal.ofReal r ≤ riemannianEDistOf (torMetric Λ) a b) : r ≤ dist a b := by
  rw [torusMetricSpace_riemannianEDist_eq_dist Λ a b] at h
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp h

theorem dist_le_of_edist_le (Λ : LatticePeriods) (a b : Tor Λ) (r : ℝ) (hr : 0 ≤ r)
    (h : riemannianEDistOf (torMetric Λ) a b ≤ ENNReal.ofReal r) : dist a b ≤ r := by
  rw [torusMetricSpace_riemannianEDist_eq_dist Λ a b] at h
  exact (ENNReal.ofReal_le_ofReal_iff hr).mp h

theorem edist_torPi_le (Λ : LatticePeriods) (x y : E3) :
    riemannianEDistOf (torMetric Λ) (torPi Λ x) (torPi Λ y) ≤
      ENNReal.ofReal ‖x - y‖ := by
  have h := Geometry.Metric.edistOf_le_of_quad_of_localDiffeomorph (euclideanMetric (E := E3))
    (torMetric Λ) (torPi Λ) (torPi_isLocalDiffeomorph Λ) (c := 1) one_pos
    (fun x v => by
      have h1 := localPullMetric_inner (torMetric Λ) (torPi Λ)
        (torPi_isLocalDiffeomorph Λ) x v v
      rw [torMetric_localPull] at h1
      rw [← h1, one_mul]) x y
  rw [Real.sqrt_one, ENNReal.ofReal_one, one_mul, DifferentialGeometry.riemannianEDistOf_euclid] at h
  exact h

theorem le_edist_torPi (Λ : LatticePeriods) (x y : E3) (r : ℝ)
    (h : ∀ n : TorusGroup Λ, r ≤ ‖x - (y + LatticePeriods.latticeVec Λ n)‖) :
    ENNReal.ofReal r ≤ riemannianEDistOf (torMetric Λ) (torPi Λ x) (torPi Λ y) := by
  refine le_edistOf_of_coveringMap_localPullMetric (euclideanMetric (E := E3))
    (torMetric Λ) (torPi_isLocalDiffeomorph Λ) (torPi_isCoveringMap Λ)
    (torMetric_localPull Λ) x (torPi Λ y) fun x' hx' => ?_
  obtain ⟨n, hn⟩ := torPi_eq_iff.mp hx'.symm
  rw [DifferentialGeometry.riemannianEDistOf_euclid, hn]
  exact ENNReal.ofReal_le_ofReal (h n)

end DifferentialGeometry.FlatTorus
