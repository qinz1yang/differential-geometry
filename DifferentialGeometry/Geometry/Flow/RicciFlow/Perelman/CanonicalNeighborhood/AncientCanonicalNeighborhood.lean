module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureModelBounds
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Topology.Manifold.Background

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped _root_.Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Neck.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Tensor0SBundle
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem scalar_zero_base_eq_one (P : PointedFlowData.{u, 0, 0} Topology.Manifold.ThreeSpaceModel ancientTimeInterval)
    (hbase : PointedFlowScalarAtBase P 1) :
    P.S.scalar 0 P.basepoint = 1 := by
  simpa only [PointedFlowScalarAtBase, SolutionOn.scalar, SolutionFamily.scalar] using hbase

theorem rescaledMetric_zero_of_scalar_one (P : PointedFlowData.{u, 0, 0} Topology.Manifold.ThreeSpaceModel ancientTimeInterval)
    (hbase : P.S.scalar 0 P.basepoint = 1) {hQ : 0 < P.S.scalar 0 P.basepoint} :
    rescaledMetric (I := Topology.Manifold.ThreeSpaceModel) (M := P.M) P.S 0 (P.S.scalar 0 P.basepoint) hQ =
      P.S.base.metric := by
  funext s
  apply SmoothRiemannianMetric.ext_inner
  intro y v w
  rw [rescaledMetric, scaleMetric_inner, parabolicTime, hbase, div_one, zero_add, one_mul]

theorem orientedWitness_self (P : PointedFlowData.{u, 0, 0} Topology.Manifold.ThreeSpaceModel ancientTimeInterval)
    {kappa delta : ℝ} (hanc : IsAncientKappaSolution kappa P)
    (hbase : PointedFlowScalarAtBase P 1) (o : TangentOrientationSection P.M)
    (hdelta : 0 < delta) (hdelta1 : delta < 1) :
    OrientedWitness P.S o delta kappa P.basepoint 0 := by
  have hbase' : P.S.scalar 0 P.basepoint = 1 := scalar_zero_base_eq_one P hbase
  have hQpos : 0 < P.S.scalar 0 P.basepoint := by rw [hbase']; norm_num
  let K : Set P.M :=
    riemannianClosedBallOf (I := Topology.Manifold.ThreeSpaceModel) (P.S.base.metric 0) P.basepoint (modelRadius delta)
  refine ⟨{ eps_pos := hdelta
            eps_lt_one := hdelta1
            time_mem := by simp only [ancientTimeInterval_carrier, Set.mem_Iic]; exact le_rfl
            scalar_pos := hQpos
            window_mem := by
              intro s hs
              simpa only [ancientTimeInterval_carrier, Set.mem_Iic] using hs.2
            model := P
            model_ancient := hanc
            model_scalar_base := hbase
            embedding := PartialDiffeomorph.refl (I := Topology.Manifold.ThreeSpaceModel) P.M
            buffered_ball := fun y _ => Set.mem_univ y
            base_map := rfl
            comparison := by
              rw [rescaledMetric_zero_of_scalar_one P hbase' (hQ := hQpos)]
              exact Geometry.Metric.Comparison.metricComparisonOnRefl P.S.base.metric K
                (Set.Icc (-(modelDepth delta)) 0) (modelOrder delta) hdelta
            source_capture := fun y _ => ⟨y, Set.mem_univ y, rfl⟩ }, ?_⟩
  refine ⟨o, fun y _ => ?_⟩
  have hd : mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (PartialDiffeomorph.refl (I := Topology.Manifold.ThreeSpaceModel) P.M : P.M → P.M) y =
      ContinuousLinearMap.id ℝ (TangentSpace Topology.Manifold.ThreeSpaceModel y) := mfderiv_id
  have hbij : Function.Bijective
      (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (PartialDiffeomorph.refl (I := Topology.Manifold.ThreeSpaceModel) P.M : P.M → P.M) y) := by
    rw [hd]
    exact Function.bijective_id
  exact ⟨hbij, preservesTangentOrientationAt_refl o y hbij⟩

theorem kappa_canonical_neighborhood_of_buffered_canonical_pullback :
    ∃ epsCan : ℝ, 0 < epsCan ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsCan →
      ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧ ∀ kappa : ℝ, 0 < kappa →
        ∀ P : PointedFlowData.{u, 0, 0} Topology.Manifold.ThreeSpaceModel ancientTimeInterval,
          IsAncientKappaSolution kappa P → PointedFlowScalarAtBase P 1 →
          TangentOrientationSection P.M →
            Nonempty (CanonicalWitness P.S eps C1 C2 P.basepoint 0) := by
  obtain ⟨epsCan, hepsCan, hpb⟩ := buffered_canonical_pullback.{u}
  refine ⟨epsCan, hepsCan, fun eps heps hle => ?_⟩
  obtain ⟨C1, C2, hC1, hC2, htransfer⟩ := hpb eps heps hle
  refine ⟨C1, C2, hC1, hC2, fun kappa hkappa P hanc hbase o => ?_⟩
  obtain ⟨delta, hd, hd1, hdelta⟩ := htransfer kappa hkappa
  exact hdelta (M := P.M) (D := ancientTimeInterval) (S := P.S) P.isSolution
    (o := o) (x := P.basepoint) (t := 0) (fun _ hs => hs.2)
    (orientedWitness_self P hanc hbase o hd hd1)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
