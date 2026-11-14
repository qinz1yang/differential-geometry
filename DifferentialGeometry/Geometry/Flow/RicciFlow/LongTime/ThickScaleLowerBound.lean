module

public import DifferentialGeometry.Geometry.Collapse.CurvatureScale
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Topology.ThreeManifold.EventData
public import DifferentialGeometry.Topology.MetricSpace.BallTube
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Geometry.Collapse.CuspNaturality

@[expose] public section

open DifferentialGeometry.RicciFlow.LongTime

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Tensor0SBundle
open Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

section Geometry

variable (Q : OrientedThreeStage.{u}) (ĝ : Q.Metric)

theorem exists_gt_ball_subset_of_closedBall_subset (p : Q.Carrier) {ρ : ℝ} (hρ : 0 < ρ)
    {U : Set Q.Carrier} (hU : IsOpen U) (hsub : riemannianClosedBallOf ĝ p ρ ⊆ U) :
    ∃ r' : ℝ, ρ < r' ∧ riemannianBallOf ĝ p r' ⊆ U :=
  letI : EMetricSpace Q.Carrier := inducedEMetricSpace ĝ
  show ∃ r' : ℝ, ρ < r' ∧ riemannianBallOf ĝ p r' ⊆ U from by
    have hsub' : Metric.closedEBall p (ENNReal.ofReal ρ) ⊆ U := by
      intro x hx
      apply hsub
      rw [Metric.mem_closedEBall] at hx
      rw [edist_comm] at hx
      exact hx
    obtain ⟨r', hr', hball⟩ :=
      DifferentialGeometry.Topology.exists_eball_subset_of_closedEBall_subset p hρ hU hsub'
    refine ⟨r', hr', ?_⟩
    intro x hx
    apply hball
    rw [Metric.mem_eball, edist_comm]
    exact hx

theorem sec_lower_on_ball_of_curvatureRadius (p : Q.Carrier) {ρ : ℝ} (hρ : 0 < ρ)
    (hcr : curvatureRadius ĝ p = ENNReal.ofReal ρ) :
    ∀ q ∈ riemannianBallOf ĝ p ρ, SectionalBoundedBelowAt ĝ q (-(ρ ^ 2)⁻¹) := by
  intro q hq v w
  by_contra hlt
  rw [not_le] at hlt
  set a := ĝ.inner q v v * ĝ.inner q w w - ĝ.inner q v w ^ 2 with ha
  set Rm := metricRm04StandardAt ĝ q v w w v with hRm
  have hdfin : riemannianEDistOf ĝ p q ≠ ⊤ := ne_top_of_lt hq
  set d := (riemannianEDistOf ĝ p q).toReal with hd
  have hdρ : d < ρ := by
    have := (ENNReal.toReal_lt_toReal hdfin ENNReal.ofReal_ne_top).mpr hq
    rwa [ENNReal.toReal_ofReal hρ.le] at this
  have hcontf : ContinuousAt (fun r : ℝ => -(r ^ 2)⁻¹ * a) ρ := by
    have : ContinuousAt (fun r : ℝ => (r ^ 2)⁻¹) ρ :=
      ((continuousAt_id.pow 2).inv₀ (pow_pos hρ 2).ne')
    exact this.neg.mul continuousAt_const
  have hev : ∀ᶠ r in 𝓝 ρ, Rm < -(r ^ 2)⁻¹ * a := continuousAt_const.eventually_lt hcontf hlt
  obtain ⟨ε, hε, hεball⟩ := Metric.eventually_nhds_iff.mp hev
  set r0 := max (ρ - ε / 2) d with hr0
  have hr0ρ : r0 < ρ := max_lt (by linarith) hdρ
  have hlt0 : ENNReal.ofReal r0 < curvatureRadius ĝ p := by
    rw [hcr]
    exact (ENNReal.ofReal_lt_ofReal_iff hρ).mpr hr0ρ
  unfold curvatureRadius at hlt0
  obtain ⟨r', h1⟩ := lt_iSup_iff.mp hlt0
  obtain ⟨hr'pos, h2⟩ := lt_iSup_iff.mp h1
  obtain ⟨hP, h3⟩ := lt_iSup_iff.mp h2
  have hr0r' : r0 < r' := (ENNReal.ofReal_lt_ofReal_iff hr'pos).mp h3
  have hr'ρ : r' ≤ ρ := by
    have hle : ENNReal.ofReal r' ≤ curvatureRadius ĝ p := by
      unfold curvatureRadius
      exact le_iSup_of_le r' (le_iSup_of_le hr'pos (le_iSup_of_le hP le_rfl))
    rw [hcr] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hρ.le).mp hle
  have hqr' : q ∈ riemannianBallOf ĝ p r' := by
    change riemannianEDistOf ĝ p q < ENNReal.ofReal r'
    rw [← ENNReal.ofReal_toReal hdfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hr'pos).mpr
      (lt_of_le_of_lt (le_max_right _ _) hr0r')
  have hdist : dist r' ρ < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_left (ρ - ε / 2) d]
  have := hεball hdist
  have hsec := hP q hqr' v w
  linarith

theorem exists_negative_plane_of_curvatureRadius (p : Q.Carrier) {ρ : ℝ} (hρ : 0 < ρ)
    (hcr : curvatureRadius ĝ p = ENNReal.ofReal ρ) :
    ∃ z ∈ connectedComponent p, ¬ SectionalBoundedBelowAt ĝ z 0 := by
  by_contra hno
  push Not at hno
  have hr1 : 0 < ρ + 1 := by linarith
  have hP : ∀ q ∈ riemannianBallOf ĝ p (ρ + 1),
      SectionalBoundedBelowAt ĝ q (-((ρ + 1) ^ 2)⁻¹) := by
    intro q hq
    have hmem : q ∈ connectedComponent p :=
      (isPathConnected_riemannianBallOf ĝ p hr1).isConnected.isPreconnected.subset_connectedComponent
        (by
          change riemannianEDistOf ĝ p p < ENNReal.ofReal _
          rw [riemannianEDistOf_self]
          exact ENNReal.ofReal_pos.mpr hr1) hq
    exact (hno q hmem).mono (by
      have : 0 ≤ ((ρ + 1) ^ 2)⁻¹ := by positivity
      linarith)
  have hle : ENNReal.ofReal (ρ + 1) ≤ curvatureRadius ĝ p := by
    unfold curvatureRadius
    exact le_iSup_of_le _ (le_iSup_of_le hr1 (le_iSup_of_le hP le_rfl))
  rw [hcr] at hle
  have := (ENNReal.ofReal_le_ofReal_iff hρ.le).mp hle
  linarith

end Geometry

end DifferentialGeometry.RicciFlow.LongTime
