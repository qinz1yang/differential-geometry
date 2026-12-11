module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Metric.Klein.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function _root_.Metric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Klein

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

theorem inner_kleinLin (k : ℤ) (v w : E3) :
    inner ℝ (Klein.kleinLin k v) (Klein.kleinLin k w) = inner ℝ v w := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Klein.kleinLin_apply, PiLp.toLp_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, RCLike.inner_apply, conj_trivial]
  have h := Klein.kSign_real_mul_self k
  linear_combination (w 1 * v 1) * h

theorem pullback_euclideanMetric_smul_kleinGroup (P : Klein.KleinPeriods) (g : Klein.KleinGroup P) :
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (euclideanMetric (E := E3))
      (MulAction.smulDiffeomorph (n := ∞) 𝓘(ℝ, E3) g) = euclideanMetric (E := E3) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner]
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
    (Klein.kleinPi_isLocalDiffeomorph P) (Quotient.mk''_surjective : Surjective (Klein.kleinPi P))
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

attribute [local instance] Klein.kleinMetricSpace

def kleinGlide (P : Klein.KleinPeriods) : Klein.KleinGroup P := ⟨0, 0, 1⟩

theorem kleinGlide_smul (P : Klein.KleinPeriods) (x y t : ℝ) :
    kleinGlide P • (WithLp.toLp 2 ![x, y, t] : E3) =
      (WithLp.toLp 2 ![x, -y, t + P.L / 2] : E3) := by
  have hs : (Klein.kSign 1 : ℝ) = -1 := by simp [Klein.kSign]
  ext i
  fin_cases i <;> simp [Klein.kleinSmul_def, Klein.kleinLin_apply, Klein.kleinVec, kleinGlide, hs]

theorem kleinPi_glide (P : Klein.KleinPeriods) (x y t : ℝ) :
    Klein.kleinPi P (WithLp.toLp 2 ![x, y, t]) =
      Klein.kleinPi P (WithLp.toLp 2 ![x, -y, t + P.L / 2]) :=
  Klein.pi_eq_iff.mpr ⟨kleinGlide P, (kleinGlide_smul P x y t).symm⟩

theorem kleinGlide_lifts_ne (P : Klein.KleinPeriods) (x y t : ℝ) :
    (WithLp.toLp 2 ![x, y, t] : E3) ≠ WithLp.toLp 2 ![x, -y, t + P.L / 2] := by
  intro h
  have h2 := congrArg (fun v : E3 => v 2) h
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
  linarith [half_pos P.L_pos]

theorem dist_kleinPi_le (P : Klein.KleinPeriods) (x y : E3) :
    dist (Klein.kleinPi P x) (Klein.kleinPi P y) ≤ ‖x - y‖ := by
  have h := Klein.edist_kleinPi_le P x y
  rw [Klein.kleinMetricSpace_riemannianEDist_eq_dist P] at h
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp h

theorem dist_kleinPi_le_smul (P : Klein.KleinPeriods) (x y : E3) (g : Klein.KleinGroup P) :
    dist (Klein.kleinPi P x) (Klein.kleinPi P y) ≤ ‖x - g • y‖ := by
  have hy : Klein.kleinPi P y = Klein.kleinPi P (g • y) := Klein.pi_eq_iff.mpr ⟨g, rfl⟩
  rw [hy]
  exact dist_kleinPi_le P x (g • y)

theorem le_dist_kleinPi (P : Klein.KleinPeriods) (x y : E3) (r : ℝ)
    (h : ∀ g : Klein.KleinGroup P, r ≤ ‖x - g • y‖) :
    r ≤ dist (Klein.kleinPi P x) (Klein.kleinPi P y) := by
  have h' := Klein.le_edist_kleinPi P x y r h
  rw [Klein.kleinMetricSpace_riemannianEDist_eq_dist P] at h'
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp h'

def kleinUnit : Klein.KleinPeriods := ⟨1, 1, 1, one_pos, one_pos, one_pos⟩

end DifferentialGeometry.Klein
