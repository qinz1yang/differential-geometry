import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalCapCollar
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapTruncation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.StrongNeckScalarTime
import DifferentialGeometry.Geometry.Neck.ProductCapExclusion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ProductNeck

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval} {S : SolutionOn (I := ThreeSpaceModel) (M := M) D}
  {eps epsc C1 C2 t : ℝ} {x y : M}
  {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [T2Space N] [ConnectedSpace N] [SigmaCompactSpace N]

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)
  {eps epsc C1 C2 t : ℝ} {x y : P.Carrier}
  {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  [T2Space N] [ConnectedSpace N] [SigmaCompactSpace N]

theorem scalar_derivWithin_pos_of_canonical_product_chart
    (W : CanonicalWitness G.flow epsc C1 C2 x t)
    (hchart : W.capTubeHasNeckChart eps) (heps : eps ≤ 1 / 1000)
    (hy : y ∈ connectedComponent x) (hscalar : C2 * G.flow.scalar t y < G.flow.scalar t x)
    (hprod : SmoothRiemannianMetric J N) (hdim : Module.finrank ℝ F = 2)
    (O : TopologicalSpace.Opens (N × ℝ)) (V : TopologicalSpace.Opens P.Carrier)
    (Φ : O ≃ₘ⟮J.prod 𝓘(ℝ), ThreeModel⟯ V)
    (hcapture : W.domain.carrier ⊆ V)
    {eta : ℝ} (heta : eta ≤ 1 / 4) (hsmall : 720 * eta < (C2⁻¹ * G.flow.scalar t x) / 16)
    (hclose : ∀ z : V, ∀ b : ℕ, b ≤ 2 →
      metricDerivNorm b (Diffeomorph.pullbackMetricCross ((G.flow.base.metric t).restrictOpen V) Φ)
        ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O)
        ((hprod.prod (euclideanMetric (E := ℝ))).restrictOpen O) (Φ.symm z) ≤ eta) :
    0 < derivWithin (fun v => G.flow.scalar v x) (Iic t) t := by
  obtain ⟨neck,_⟩ := W.exists_localNeck_of_product_chart hchart heps hy hscalar
    hprod hdim O V Φ hcapture heta hsmall hclose
  have htime := neck.strong.time_domain ⟨le_rfl,sub_le_self _ (inv_nonneg.mpr neck.strong.Q_pos.le)⟩
  have ht := W.time_mem
  apply neck.strong.scalar_derivWithin_pos G.equation
  intro v hv
  change a < parabolicTime t (G.flow.scalar t x) v ∧ parabolicTime t (G.flow.scalar t x) v < s
  change a ≤ t - (G.flow.scalar t x)⁻¹ ∧ t - (G.flow.scalar t x)⁻¹ < s at htime
  change a ≤ t ∧ t < s at ht
  have hlow := (div_lt_div_of_pos_right hv.1 neck.strong.Q_pos)
  have hhigh := div_neg_of_neg_of_pos hv.2 neck.strong.Q_pos
  simp only [neg_div,one_div] at hlow
  unfold parabolicTime
  constructor <;> linarith

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab
