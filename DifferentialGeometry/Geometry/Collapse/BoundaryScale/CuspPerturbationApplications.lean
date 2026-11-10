module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.AnalyticData
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CurvatureBuffers
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspMetricEquivalence
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.FirstScaleInterior
public import DifferentialGeometry.Geometry.Curvature.Bounds.SectionalPerturbationUpper
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.SmoothRiemannianMetric (abs_metric_inner_le_sqrt_metric_quadratic)
open DifferentialGeometry.Topology.ThreeManifold Bundle
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Collapse
universe u

section Model

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]

local instance (g : SmoothRiemannianMetric I M) :
    (leviCivitaConnection g).ContMDiffCovariantDerivative ∞ :=
  LeviCivita_eq_leviCivitaConnection g ▸ LeviCivita_isContMDiff g

theorem sectional_pinching_of_exact_cusp_model (G : SmoothRiemannianMetric I M) (x : M) {K : ℝ}
    (hK : K ≤ 10)
    (hmodel : ∀ u v w : TangentSpace I x,
      let r := riemannOp (leviCivitaConnection G) x u v w
      Real.sqrt (G.inner x r r) ≤
        K * Real.sqrt (G.inner x u u) * Real.sqrt (G.inner x v v) *
          Real.sqrt (G.inner x w w))
    (hconst : ∀ u v : TangentSpace I x,
      metricRm04StandardAt G x u v v u =
        -(1 / 4 : ℝ) * (G.inner x u u * G.inner x v v - (G.inner x u v) ^ 2)) :
    SectionalBoundedBelowAt G x (-(1 / 2)) ∧
      ∀ u v : TangentSpace I x,
        metricRm04StandardAt G x u v v u ≤
          -((1 / 8 : ℝ) * (G.inner x u u * G.inner x v v - (G.inner x u v) ^ 2)) :=
  cusp_sectional_pinching_of_small_metric_derivatives G G x (by norm_num) hK
    (fun k _ => (metricDerivNorm_self k G G x).le) hmodel hconst

theorem curvatureRadius_lt_three_of_small_metric_derivatives
    (g G : SmoothRiemannianMetric I M) (p : M) {ε K : ℝ} (hε : ε ≤ 1 / 4000) (hK : K ≤ 10)
    (hsmall : ∀ k : ℕ, k ≤ 2 → metricDerivNorm k g G G p ≤ ε)
    (hmodel : ∀ u v w : TangentSpace I p,
      let r := riemannOp (leviCivitaConnection G) p u v w
      Real.sqrt (G.inner p r r) ≤
        K * Real.sqrt (G.inner p u u) * Real.sqrt (G.inner p v v) *
          Real.sqrt (G.inner p w w))
    (hconst : ∀ u v : TangentSpace I p,
      metricRm04StandardAt G p u v v u =
        -(1 / 4 : ℝ) * (G.inner p u u * G.inner p v v - (G.inner p u v) ^ 2))
    (v w : TangentSpace I p) (hgram : 0 < g.inner p v v * g.inner p w w - g.inner p v w ^ 2) :
    curvatureRadius g p < 3 := by
  have h := (cusp_sectional_pinching_of_small_metric_derivatives g G p hε hK hsmall hmodel
    hconst).2 v w
  exact curvatureRadius_lt_three_of_negative_plane g p v w hgram (by linarith)

theorem one_le_curvatureRadius_of_small_metric_derivatives
    (g G : SmoothRiemannianMetric I M) (p : M) {ε K : ℝ} (hε : ε ≤ 1 / 4000) (hK : K ≤ 10)
    (hsmall : ∀ q ∈ riemannianBallOf g p 1, ∀ k : ℕ, k ≤ 2 → metricDerivNorm k g G G q ≤ ε)
    (hmodel : ∀ q ∈ riemannianBallOf g p 1, ∀ u v w : TangentSpace I q,
      let r := riemannOp (leviCivitaConnection G) q u v w
      Real.sqrt (G.inner q r r) ≤
        K * Real.sqrt (G.inner q u u) * Real.sqrt (G.inner q v v) *
          Real.sqrt (G.inner q w w))
    (hconst : ∀ q ∈ riemannianBallOf g p 1, ∀ u v : TangentSpace I q,
      metricRm04StandardAt G q u v v u =
        -(1 / 4 : ℝ) * (G.inner q u u * G.inner q v v - (G.inner q u v) ^ 2)) :
    1 ≤ curvatureRadius g p := by
  refine one_le_curvatureRadius_of_sectional_ball g p fun q hq u v => ?_
  have h := (cusp_sectional_pinching_of_small_metric_derivatives g G q hε hK (hsmall q hq)
    (hmodel q hq) (hconst q hq)).1 u v
  have hcs := abs_metric_inner_le_sqrt_metric_quadratic g q u v
  have hsq : (g.inner q u v) ^ 2 ≤ g.inner q u u * g.inner q v v := by
    have h2 := sq_le_sq' (abs_le.mp hcs).1 (abs_le.mp hcs).2
    rwa [mul_pow, Real.sq_sqrt (metric_inner_self_nonneg g q u),
      Real.sq_sqrt (metric_inner_self_nonneg g q v)] at h2
  nlinarith

end Model

theorem NearlyCuspidalBoundary.abs_height_deriv_le {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ) (hδ : δ ≤ 1 / 100) (i : Fin B.count)
    {p : CuspHalfSpace} (hp : p ∈ cuspDomain) (v : TangentSpace halfCollarModel p) :
    |v.2 0| ≤ 1.01 * Real.sqrt (g.inner ((B.collar i).toFun p)
      (mfderiv halfCollarModel W.model (B.collar i).toFun p v)
      (mfderiv halfCollarModel W.model (B.collar i).toFun p v)) :=
  (B.collar i).abs_height_deriv_le_of_le_hundredth hδ hp v

theorem ballVolume_firstVolumeScale_eq_of_distanceToBoundary_pos (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier) (p : W.Carrier)
    (hd : 0 < distanceToBoundary W g p) {w : ℝ} (hw : 0 < w)
    (hwc : w < euclideanThreeUnitBallVolume) :
    ballVolume g p (firstVolumeScale g p w) = ENNReal.ofReal (w * firstVolumeScale g p w ^ 3) :=
  ballVolume_firstVolumeScale_eq_of_pos g p hw
    (firstVolumeScale_pos_of_distanceToBoundary_pos W g p hd hw hwc)

end DifferentialGeometry.Geometry.Collapse
