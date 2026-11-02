import DifferentialGeometry.Geometry.Comparison.Toponogov.PuncturedConeConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ConeTerminalExclusion
import DifferentialGeometry.Geometry.Metric.ConeChart.Construction
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import DifferentialGeometry.Analysis.TimeInterval
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
import DifferentialGeometry.Geometry.Comparison.Toponogov.AngleKernel
import DifferentialGeometry.Geometry.Comparison.Toponogov.PuncturedConeApproximation
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.Metric.Scaling
import DifferentialGeometry.Topology.Homotopy.LoopModel

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {M : Type*} [MetricSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M]
  [SigmaCompactSpace M] {W : Type*} [MetricSpace W]

theorem solution_not_rescaled_cone_limit
    {tau : ℝ} (htau : 0 < tau)
    (S : SolutionOn (I := ThreeSpaceModel) (M := M) (RealTimeInterval.closed (-tau) 0 (by linarith)))
    (hS : IsSolutionOn S)
    (hmetric : ∀ a b : M, edist a b = riemannianEDistOf (S.base.metric 0) a b)
    (hsec : ∀ t ∈ Icc (-tau) 0, SecLower (S.base.metric t) 0 univ)
    (p : M) (hscalar : metricScalarAt (S.base.metric 0) p ≠ 0)
    {q : UniformSpace.Completion W} {d : ℝ}
    (cone : DifferentialGeometry.Toponogov.PuncturedConeApproximation q d)
    (x : ℕ → W) (f : ℕ → M → W) (rho : ℕ → ℝ)
    (hrho : ∀ i, 0 < rho i) (hrho0 : Tendsto rho atTop (𝓝 0))
    (hbase : ∀ i, f i p = x i)
    {R lower B : ℝ} (hR : 0 < R) (hlower : 0 < lower)
    (hcompact : IsCompact (Metric.closedBall p R))
    (hcenter : ∀ᶠ i in atTop, dist (x i : UniformSpace.Completion W) q / rho i ∈ Icc lower B)
    (hcover : ∀ᶠ i in atTop, Metric.closedBall (x i) (R / 4 * rho i) ⊆ f i '' Metric.closedBall p R)
    (hdist : ∀ eps : ℝ, 0 < eps → ∀ᶠ i in atTop,
      ∀ a ∈ Metric.closedBall p R, ∀ b ∈ Metric.closedBall p R,
        |dist (f i a) (f i b) / rho i - dist a b| < eps) : False := by
  let _ := cone.angles.metricSpace
  obtain ⟨e, hp, hpositive, he⟩ := cone.exists_cone_coordinates_of_rescaled_convergence
    p x f rho hrho hrho0 hbase hR hlower hcompact hcenter hcover hdist
  obtain ⟨U, hpU, _, ⟨chart⟩⟩ := DifferentialGeometry.Geometry.Riemannian.exists_cone_chart_of_coneDistance
    (S.base.metric 0) hmetric e hpositive he (m := 2) (by simp [ThreeSpace]) hp
  exact solution_cone_terminal_exclusion S hS (show -tau < 0 by linarith)
    (subset_refl _) (subset_refl _) U chart
    (fun t ht a _ v w => hsec t ht a (mem_univ _) v w)
    ⟨p, hpU, hscalar⟩

private local instance pointedLimitRegular (L : PointedRiemannianManifold.{u, 0, 0} ThreeSpaceModel) :
    RegularSpace L.M := by
  let _ : LocallyCompactSpace L.M := ChartedSpace.locallyCompactSpace ThreeSpace L.M
  infer_instance

theorem riemannian_rescaled_cone_solution_exclusion
    [ChartedSpace ThreeSpace W] [IsManifold ThreeSpaceModel ∞ W]
    (gW : SmoothRiemannianMetric ThreeSpaceModel W)
    (hWmetric : ∀ a b : W, edist a b = riemannianEDistOf gW a b)
    {q0 : UniformSpace.Completion W} {d : ℝ}
    (cone : DifferentialGeometry.Toponogov.PuncturedConeApproximation q0 d)
    (x : ℕ → W) (A : ℕ → ℝ) (hA : ∀ n, 0 < A n)
    (hAtop : Tendsto A atTop atTop) (lower B : ℝ) (hlower : 0 < lower)
    (hcenter : ∀ᶠ n in atTop, dist (x n : UniformSpace.Completion W) q0 /
      (1 / Real.sqrt (A n)) ∈ Icc lower B)
    (P : PointedRiemannianManifold.{0, 0, 0} ThreeSpaceModel) (hpath : PathConnectedSpace P.M)
    (tau : ℝ) (htau : 0 < tau)
    (S : SolutionOn (I := ThreeSpaceModel) (M := P.M) (RealTimeInterval.closed (-tau) 0 (by linarith)))
    (C : ℕ → P.M → W) (hS : IsSolutionOn S) (hterminal : S.base.metric 0 = P.metric)
    (hsec : ∀ t ∈ Icc (-tau) 0, SecLower (S.base.metric t) 0 univ)
    (hscalar : metricScalarAt P.metric P.basepoint ≠ 0)
    (hbase : ∀ n, C n P.basepoint = x n)
    (r : ℝ) (hr : 0 < r) (hK : IsCompact (riemannianClosedBallOf P.metric P.basepoint r))
    (hcapture : ∀ᶠ n in atTop,
      riemannianClosedBallOf (scaleMetric (A n) (hA n) gW) (x n) (r / 4) ⊆
        (C n) '' riemannianClosedBallOf P.metric P.basepoint r)
    (hdist : ∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop,
      ∀ a ∈ riemannianClosedBallOf P.metric P.basepoint r,
      ∀ b ∈ riemannianClosedBallOf P.metric P.basepoint r,
        |metricDistance (scaleMetric (A n) (hA n) gW) (C n a) (C n b) -
          metricDistance P.metric a b| < eta) : False := by
  let H := fun n => scaleMetric (A n) (hA n) gW
  let _ : PathConnectedSpace P.M := hpath
  let _ : PseudoMetricSpace P.M := P.metric.toPseudoMetricSpace
  let _ : MetricSpace P.M := MetricSpace.ofT0PseudoMetricSpace P.M
  have hPmetric : ∀ a b : P.M, edist a b = riemannianEDistOf P.metric a b := fun _ _ => rfl
  let rho := fun n => 1 / Real.sqrt (A n)
  have hrho (n : ℕ) : 0 < rho n := one_div_pos.mpr (Real.sqrt_pos.mpr (hA n))
  have hrho0 : Tendsto rho atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hAtop)
  have hballP : riemannianClosedBallOf P.metric P.basepoint r = Metric.closedBall P.basepoint r := by
    ext y
    change riemannianEDistOf P.metric P.basepoint y ≤ ENNReal.ofReal r ↔ dist y P.basepoint ≤ r
    rw [← hPmetric, edist_dist, ENNReal.ofReal_le_ofReal_iff hr.le, dist_comm]
  have hballH (n : ℕ) : riemannianClosedBallOf (H n) (x n) (r / 4) =
      Metric.closedBall (x n) (r / 4 * rho n) := by
    have hscale : r / 4 = Real.sqrt (A n) * (r / 4 * rho n) := by
      dsimp [rho]
      field_simp [(Real.sqrt_pos.mpr (hA n)).ne']
    dsimp only [H]
    conv_lhs => rw [hscale]
    rw [riemannianClosedBallOf_scaleMetric]
    ext y
    change riemannianEDistOf gW (x n) y ≤ ENNReal.ofReal (r / 4 * rho n) ↔
      dist y (x n) ≤ r / 4 * rho n
    rw [← hWmetric, edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity), dist_comm]
  have hdistP (a b : P.M) : metricDistance P.metric a b = dist a b := by
    rw [metricDistance, ← hPmetric, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hdistH (n : ℕ) (a b : W) : metricDistance (H n) a b = dist a b / rho n := by
    rw [metricDistance, edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      ← hWmetric, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
    dsimp [rho]
    rw [one_div, div_inv_eq_mul, mul_comm]
  apply solution_not_rescaled_cone_limit htau S hS
    (fun a b => by rw [hterminal]; exact hPmetric a b) hsec P.basepoint
    (by rw [hterminal]; exact hscalar) cone
    x C rho hrho hrho0 hbase hr hlower
    (by rwa [← hballP]) hcenter
  · filter_upwards [hcapture] with n hn
    have hc := hn
    change riemannianClosedBallOf (H n) (x n) (r / 4) ⊆
      (C n) '' riemannianClosedBallOf P.metric P.basepoint r at hc
    rwa [hballH, hballP] at hc
  · intro eta heta
    filter_upwards [hdist eta heta] with n hn
    intro a ha b hb
    have hh := hn a (hballP.symm ▸ ha) b (hballP.symm ▸ hb)
    change |metricDistance (H n) (C n a) (C n b) - metricDistance P.metric a b| < eta at hh
    rwa [hdistH, hdistP] at hh

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
