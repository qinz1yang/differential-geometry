module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Metric.Klein.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function _root_.Metric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem inner_kleinLin (k : ℤ) (v w : E3) :
    inner ℝ (Klein.kleinLin k v) (Klein.kleinLin k w) = inner ℝ v w := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Klein.kleinLin_apply, PiLp.toLp_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, RCLike.inner_apply, conj_trivial]
  have h := Klein.kSign_real_mul_self k
  linear_combination (w 1 * v 1) * h

theorem pullback_euclideanMetric_smul_kleinGroup (P : Klein.KleinPeriods) (g : Klein.KleinGroup P) :
    Diffeomorph.pullbackMetric (euclideanMetric (E := E3))
      (MulAction.smulDiffeomorph (n := ∞) 𝓘(ℝ, E3) g) = euclideanMetric (E := E3) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Diffeomorph.pullbackMetric_inner]
  have hd : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (MulAction.smulDiffeomorph (n := ∞) 𝓘(ℝ, E3) g) x =
      Klein.kleinLin g.k := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun y : E3 => Klein.kleinLin g.k y + Klein.kleinVec P g) x = _
    exact ((Klein.kleinLin g.k).hasFDerivAt.add_const (Klein.kleinVec P g)).fderiv
  rw [hd, euclideanMetric_inner, euclideanMetric_inner]
  exact inner_kleinLin g.k v w

theorem exists_kleinMetric (P : Klein.KleinPeriods) :
    ∃! h : SmoothRiemannianMetric 𝓘(ℝ, E3) (Klein P),
      localPullMetric h (Klein.kleinPi P) (Klein.kleinPi_isLocalDiffeomorph P) =
        euclideanMetric (E := E3) :=
  exists_unique_metric_of_surjective_localDiffeomorph (euclideanMetric (E := E3)) (Klein.kleinPi P)
    (Klein.kleinPi_isLocalDiffeomorph P) (Klein.kleinPi_surjective P)
    (metricFiberCompatible_quotientMk_of_invariant (euclideanMetric (E := E3))
      (pullback_euclideanMetric_smul_kleinGroup P))

def kleinMetric (P : Klein.KleinPeriods) : SmoothRiemannianMetric 𝓘(ℝ, E3) (Klein P) :=
  (exists_kleinMetric P).exists.choose

theorem kleinMetric_localPull (P : Klein.KleinPeriods) :
    localPullMetric (kleinMetric P) (Klein.kleinPi P) (Klein.kleinPi_isLocalDiffeomorph P) =
      euclideanMetric (E := E3) :=
  (exists_kleinMetric P).exists.choose_spec

@[reducible] def kleinMetricSpace (P : Klein.KleinPeriods) : MetricSpace (Klein P) :=
  inducedMetricSpace (kleinMetric P)

theorem kleinMetricSpace_riemannianEDist_eq_dist (P : Klein.KleinPeriods) :
    letI := kleinMetricSpace P
    ∀ a b : Klein P,
      riemannianEDistOf (kleinMetric P) a b = ENNReal.ofReal (dist a b) :=
  inducedMetricSpace_hmetric (kleinMetric P)

theorem edist_kleinPi_le (P : Klein.KleinPeriods) (x y : E3) :
    riemannianEDistOf (kleinMetric P) (Klein.kleinPi P x) (Klein.kleinPi P y) ≤
      ENNReal.ofReal ‖x - y‖ := by
  have h := Geometry.Metric.edistOf_le_of_quad_of_localDiffeomorph (euclideanMetric (E := E3))
    (kleinMetric P) (Klein.kleinPi P) (Klein.kleinPi_isLocalDiffeomorph P) (c := 1) one_pos
    (fun x v => by
      have h1 := localPullMetric_inner (kleinMetric P) (Klein.kleinPi P)
        (Klein.kleinPi_isLocalDiffeomorph P) x v v
      rw [kleinMetric_localPull] at h1
      rw [← h1, one_mul]) x y
  rw [Real.sqrt_one, ENNReal.ofReal_one, one_mul, DifferentialGeometry.riemannianEDistOf_euclid] at h
  exact h

theorem le_edist_kleinPi (P : Klein.KleinPeriods) (x y : E3) (r : ℝ)
    (h : ∀ g : Klein.KleinGroup P, r ≤ ‖x - g • y‖) :
    ENNReal.ofReal r ≤
      riemannianEDistOf (kleinMetric P) (Klein.kleinPi P x) (Klein.kleinPi P y) := by
  refine le_edistOf_of_coveringMap_localPullMetric (euclideanMetric (E := E3))
    (kleinMetric P) (Klein.kleinPi_isLocalDiffeomorph P) (Klein.kleinPi_isCoveringMap P)
    (kleinMetric_localPull P) x (Klein.kleinPi P y) fun x' hx' => ?_
  obtain ⟨g, hg⟩ := Klein.pi_eq_iff.mp hx'.symm
  rw [DifferentialGeometry.riemannianEDistOf_euclid, hg]
  exact ENNReal.ofReal_le_ofReal (h g)

end DifferentialGeometry.Geometry.Collapse
