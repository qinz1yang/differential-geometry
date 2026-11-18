module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HornNeckImprovement
public import DifferentialGeometry.Geometry.Neck.CylinderAxialDistance
public import DifferentialGeometry.Geometry.Neck.SpatialNeckRays

@[expose] public section

noncomputable section

open DifferentialGeometry.Geometry.Riemannian.Geodesic

open Set
open DifferentialGeometry.Geometry.Comparison.Toponogov
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold

open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private theorem pi_div_two_le_arccos_neck_cosine {eps : ℝ} (heps0 : 0 ≤ eps)
    (heps : eps ≤ 1 / 3) :
    Real.pi / 2 ≤ Real.arccos ((3 * eps - 1) / (1 + eps)) := by
  refine le_of_not_gt fun hlt => ?_
  have hpos := Real.arccos_lt_pi_div_two.mp hlt
  have hnonpos : (3 * eps - 1) / (1 + eps) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

theorem _root_.DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.StrongNeck.exists_axial_minimizingArms {J : RealTimeInterval}
    {S : SolutionOn (I := ThreeSpaceModel) (M := M) J} {eps : ℝ} {x : M} {t : ℝ} (nk : StrongNeck S eps x t)
    (hg : RiemannianMetricComplete (S.base.metric t)) {D : ℝ} (hD : 0 < D)
    (hDeps : 9 * D < eps⁻¹) :
    ∃ (arms : Fin 2 → Topology.ThreeManifold.MinimizingArm (S.base.metric t) x) (ell : Fin 2 → ℝ),
      (∀ j, ell j ∈ Ioc 0 (arms j).length) ∧
      (∀ j, Real.sqrt (S.scalar t x) * ell j ∈ Icc D (2 * D)) ∧
      Real.arccos ((3 * eps - 1) / (1 + eps)) ≤ comparisonAngle (ell 0) (ell 1)
        (metricDistance (S.base.metric t) ((arms 0).point (ell 0)) ((arms 1).point (ell 1))) :=
  Geometry.Neck.SpatialNeck.exists_axial_minimizingArms hg nk.toSpatialNeck hD hDeps

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u

theorem exists_strongNeck_threshold_of_spatialNeck
    {delta : ℝ} (hdelta : 0 < delta) (hdelta1 : delta < 1 / 11)
    {kappa : ℝ} (hkappa : 0 < kappa) {rho : ℝ} (hrho : 0 < rho) {Phi : ℝ → ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ eps Q₀ theta : ℝ, 0 < eps ∧ 0 < Q₀ ∧ 0 < theta ∧
      ∀ (P : OrientedThreeStage.{u}) (a s : ℝ) (G : P.IncomingSlab a s)
        (x : P.Carrier) (t : ℝ), t < s → Q₀ ≤ G.flow.scalar t x →
        a ≤ t - theta / G.flow.scalar t x →
        Perelman.PhiAlmostNonnegative G.flow (Icc (t - theta / G.flow.scalar t x) t) Phi →
        (∀ (τ : (RealTimeInterval.closedOpen a s G.lt).FlowTime)
          (B : Perelman.FlowMetricBall G.flow τ),
          t - theta / G.flow.scalar t x ≤ τ → (τ : ℝ) ≤ t → B.radius ≤ rho →
            B.IsParabolicallyRmControlled → B.IsKappaNoncollapsed kappa) →
        Geometry.Neck.SpatialNeck (G.flow.base.metric t) eps x →
        Nonempty (StrongNeck G.flow delta x t) := by
  obtain ⟨D, Q₀, theta, hD, hQ₀, htheta, hthr⟩ :=
    exists_strongNeck_threshold_of_minimizing_arms.{u} hdelta hdelta1 Real.pi_div_two_pos
      hkappa hrho hPhi
  refine ⟨(9 * D + 11)⁻¹, Q₀, theta, by positivity, hQ₀, htheta, ?_⟩
  intro P a s G x t hts hQ hwin hpinch hnc nk
  have hDeps : 9 * D < ((9 * D + 11)⁻¹)⁻¹ := by
    rw [inv_inv]
    linarith
  obtain ⟨arms, ell, hell, hlen, hang⟩ :=
    Geometry.Neck.SpatialNeck.exists_axial_minimizingArms (RiemannianMetricComplete.of_compact _) nk
      hD hDeps
  exact hthr P a s G x t hts hQ hwin hpinch hnc arms ell hell hlen
    ((pi_div_two_le_arccos_neck_cosine nk.eps_pos.le (by linarith [nk.eps_small])).trans hang)

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab
