module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ProductNeck
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData

public section

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Metric.Convergence
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
  {eps epsc C1 C2 t : ℝ} {x y : M}
  {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [T2Space N] [ConnectedSpace N] [SigmaCompactSpace N]

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Metric.Convergence

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)
  {eps epsc C1 C2 t : ℝ} {x y : P.Carrier}
  {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [T2Space N] [ConnectedSpace N] [SigmaCompactSpace N]

theorem scalar_derivWithin_pos_of_canonical_product_chart
    (W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) epsc C1 C2 x t)
    (hchart : W.capTubeHasNeckChart eps) (heps : eps ≤ 1 / 1000)
    (hy : y ∈ connectedComponent x) (hscalar : C2 * G.flow.scalar t y < G.flow.scalar t x)
    (hprod : SmoothRiemannianMetric J N) (hdim : Module.finrank ℝ F = 2)
    (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens P.Carrier)
    (Φ : O ≃ₘ⟮J.prod 𝓘(ℝ), DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ V)
    (hcapture : W.domain.carrier ⊆ V)
    {eta : ℝ} (heta : eta ≤ 1 / 4) (hsmall : 720 * eta < (C2⁻¹ * G.flow.scalar t x) / 16)
    (hclose : ∀ z : V, ∀ b : ℕ, b ≤ 2 →
      metricDerivNorm b (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross ((G.flow.metric t).restrictOpen V) Φ)
        ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O)
        ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O) (Φ.symm z) ≤ eta) :
    0 < derivWithin (fun v => G.flow.scalar v x) (Iic t) t := by
  obtain ⟨neck,_⟩ := W.exists_localNeck_of_product_chart hchart heps hy hscalar
    hprod hdim O V Φ hcapture heta hsmall hclose
  have htime := neck.strong.time_domain ⟨le_rfl,sub_le_self _ (inv_nonneg.mpr neck.strong.Q_pos.le)⟩
  have ht := W.time_mem
  apply neck.strong.scalar_derivWithin_pos G.equation
  intro v hv
  change a < RicciFlow.parabolicTime t (G.flow.scalar t x) v ∧ RicciFlow.parabolicTime t (G.flow.scalar t x) v < s
  change a ≤ t - (G.flow.scalar t x)⁻¹ ∧ t - (G.flow.scalar t x)⁻¹ < s at htime
  change a ≤ t ∧ t < s at ht
  have hlow := (div_lt_div_of_pos_right hv.1 neck.strong.Q_pos)
  have hhigh := div_neg_of_neg_of_pos hv.2 neck.strong.Q_pos
  simp only [neg_div,one_div] at hlow
  unfold RicciFlow.parabolicTime
  constructor <;> linarith

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
