module

public import DifferentialGeometry.Geometry.Curvature.SectionalLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Predicates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.Interfaces
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.ScalarDifferential
public import DifferentialGeometry.Geometry.Neck.ModelWitness
public import DifferentialGeometry.Geometry.Metric.ConeChart.Defs
public import DifferentialGeometry.Geometry.Neck.CylinderReference
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Topology.Homotopy.LoopModel
open MeasureTheory
open scoped _root_.Manifold ContDiff ENNReal

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

structure WindowedModelWitness
    (eps kappa : ℝ) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (D : Analysis.TimeInterval.RealTimeInterval) (x : M) (t : ℝ) where
  eps_pos : 0 < eps
  eps_lt_one : eps < 1
  time_mem : t ∈ D.carrier
  scalar_pos : 0 < S.scalar t x
  window_mem : Set.Icc (t - (eps * S.scalar t x)⁻¹) t ⊆ D.carrier
  model : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval
  model_ancient : IsAncientKappaSolution kappa model
  model_scalar_base : PointedFlowScalarAtBase model 1
  embedding :
    letI := model.topology
    letI := model.charted
    PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel model.M M ∞
  buffered_ball :
    letI := model.topology
    letI := model.charted
    letI := model.smooth
    letI := model.t2
    letI := model.sigmaCompact
    riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (model.S.metric 0)
      model.basepoint (modelRadius eps + 1) ⊆ embedding.source
  base_map : embedding model.basepoint = x
  comparison :
    letI := model.topology
    letI := model.charted
    letI := model.smooth
    letI := model.t2
    letI := model.sigmaCompact
    DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun s => model.S.metric s)
      (rescaledMetric S t (S.scalar t x) scalar_pos) embedding
      (riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (model.S.metric 0) model.basepoint (modelRadius eps))
      (Set.Icc (-modelDepth eps) 0) (modelOrder eps) eps
  source_capture : riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    (rescaledMetric S t (S.scalar t x) scalar_pos 0) x (modelRadius eps - 1) ⊆
      embedding '' embedding.source

def OrientedWitness (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (D : Analysis.TimeInterval.RealTimeInterval)
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (eps kappa : ℝ) (x : M) (t : ℝ) : Prop :=
  ∃ W : WindowedModelWitness eps kappa S D x t,
    letI : TopologicalSpace W.model.M := W.model.topology
    letI : ChartedSpace ThreeSpace W.model.M := W.model.charted
    letI : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W.model.M := W.model.smooth
    ∃ oN : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection W.model.M,
      ∀ y ∈ W.embedding.source,
        ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W.embedding y),
          DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientationAt oN o W.embedding y hf

structure StrongNeck (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (D : Analysis.TimeInterval.RealTimeInterval)
    (eps : ℝ) (x : M) (t : ℝ) where
  eps_pos : 0 < eps
  eps_small : eps < 1 / 11
  Q_pos : 0 < S.scalar t x
  cylinder : Geometry.Neck.CylinderReference
  map : PartialDiffeomorph Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Geometry.Neck.Cylinder M ∞
  center : Sphere 2
  center_eq : map (center, 0) = x
  domain : Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹ ⊆ map.source
  time_domain : Set.Icc (t - (S.scalar t x)⁻¹) t ⊆ D.carrier
  comparison : DifferentialGeometry.Geometry.Neck.MetricComparisonOn cylinder.metric
    (rescaledMetric S t (S.scalar t x) Q_pos) map
    (Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹) (Set.Icc (-1) 0)
    (⌈eps⁻¹⌉₊) eps

structure LocalNeck (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (D : Analysis.TimeInterval.RealTimeInterval)
    (eps : ℝ) (x : M) (t : ℝ) (U : Set M) where
  strong : StrongNeck S D eps x t
  region_eq : U = strong.map '' (Set.univ ×ˢ Set.Icc (-10) 10)
  boundary_eq : frontier U = strong.map '' (Set.univ ×ˢ ({-10, 10} : Set ℝ))

structure OrderedNeckChain
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (D : Analysis.TimeInterval.RealTimeInterval) (eps t : ℝ) (V : Set M) where
  count : ℕ
  count_pos : 0 < count
  centers : Fin count → M
  necks : ∀ i, StrongNeck S D eps (centers i) t
  lo : Fin count → ℝ
  hi : Fin count → ℝ
  lo_lt_hi : ∀ i, lo i < hi i
  inside : ∀ i, Set.univ ×ˢ Set.Icc (lo i) (hi i) ⊆ (necks i).map.source
  swept_eq : V = ⋃ i, (necks i).map '' (Set.univ ×ˢ Set.Icc (lo i) (hi i))
  transition_increasing : ∀ i j : Fin count, j.val = i.val + 1 →
    ∀ z ∈ (necks i).map.source, (necks i).map z ∈ (necks j).map.target →
      0 < fderiv ℝ (fun a : ℝ =>
        ((necks j).map.symm ((necks i).map (z.1, a))).2) z.2 1

structure LocalCap (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (D : Analysis.TimeInterval.RealTimeInterval)
    (eps : ℝ) (x : M) (t : ℝ) (U : Set M) where
  core : Geometry.Neck.CompactDomain M
  core_inside : core.carrier ⊆ interior U
  center_inside : x ∈ interior core.carrier
  coreModel : DifferentialGeometry.Topology.ThreeManifold.CapCore core.carrier
  tube : Set M
  tubeMap : PartialDiffeomorph Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Geometry.Neck.Cylinder M ∞
  tube_domain : Set.univ ×ˢ Set.Icc (0 : ℝ) 1 ⊆ tubeMap.source
  tube_eq : tubeMap '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) = tube
  union_eq : U = core.carrier ∪ tube
  overlap_eq : core.carrier ∩ tube = frontier core.carrier
  inner_boundary : tubeMap '' (Set.univ ×ˢ ({0} : Set ℝ)) = frontier core.carrier
  outer_boundary : tubeMap '' (Set.univ ×ˢ ({1} : Set ℝ)) = frontier U
  boundary_eq : frontier tube = frontier core.carrier ∪ frontier U
  boundaries_disjoint : Disjoint (frontier core.carrier) (frontier U)
  chain : OrderedNeckChain S D eps t tube
  coreBoundaryMap : Sphere 2 → M
  core_boundary_eq : ∀ z, coreBoundaryMap z = tubeMap (z, 0)

structure RoundComponent (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (eps : ℝ) (x : M) (t : ℝ) (U : Set M) where
  Z : Type u
  [topology : TopologicalSpace Z]
  [charted : ChartedSpace ThreeSpace Z]
  [smooth : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Z]
  [t2 : T2Space Z]
  [compact : CompactSpace Z]
  [connected : ConnectedSpace Z]
  metric : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Z
  p : Z
  scalar_one : ∀ z, metricScalarAt metric z = 1
  constant_curvature : ∀ z (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z),
    metricRm04At metric z (fun i : Fin 4 => ![v, w, w, v] i) =
      (1 / 6 : ℝ) * (metric.inner z v v * metric.inner z w w - (metric.inner z v w) ^ 2)
  map : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Z M ∞
  source_eq : map.source = Set.univ
  target_eq : map.target = U
  center_eq : map p = x
  Q_pos : 0 < S.scalar t x
  comparison : DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => metric)
    (fun _ => scaleMetric (S.scalar t x) Q_pos (S.metric t)) map Set.univ {0} (⌈eps⁻¹⌉₊) eps
  metric_bounds : ∀ z (v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z),
    (1 / 2 : ℝ) * metric.inner z v v ≤
      S.scalar t x * (S.metric t).inner (map z)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel map z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel map z v) ∧
    S.scalar t x * (S.metric t).inner (map z)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel map z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel map z v) ≤ 2 * metric.inner z v v

inductive CanonicalAlternative
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (D : Analysis.TimeInterval.RealTimeInterval) (eps C : ℝ) (x : M) (t : ℝ) (U : Set M)
    : Type (u + 1)
  | neck (data : LocalNeck S D eps x t U) : CanonicalAlternative S D eps C x t U
  | cap (data : LocalCap S D eps x t U)
      (deep : ∀ y ∈ data.tube,
        10000 / Real.sqrt (S.scalar t x) ≤ DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) x y) :
      CanonicalAlternative S D eps C x t U
  | positive (whole : U = connectedComponent x) (data : Geometry.Neck.PositiveComponent U)
      (sec : SecLower (S.metric t) (C⁻¹ * S.scalar t x) U) :
      CanonicalAlternative S D eps C x t U
  | round (whole : U = connectedComponent x) (data : RoundComponent S eps x t U) :
      CanonicalAlternative S D eps C x t U

def CanonicalAlternative.requiresVolume {D : Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {eps C : ℝ} {x : M} {t : ℝ} {U : Set M} :
    CanonicalAlternative S D eps C x t U → Prop
  | .round _ _ => False
  | _ => True

structure CanonicalWitness
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (D : Analysis.TimeInterval.RealTimeInterval) (eps C1 C2 : ℝ) (x : M) (t : ℝ) where
  Q_pos : 0 < S.scalar t x
  time_mem : t ∈ D.carrier
  eps_pos : 0 < eps
  eps_lt_one : eps < 1
  domain : Geometry.Neck.CompactDomain M
  center_inside : x ∈ interior domain.carrier
  radius : ℝ
  radius_lower : (Real.sqrt (S.scalar t x))⁻¹ ≤ radius
  radius_upper : radius ≤ C1 / Real.sqrt (S.scalar t x)
  ball_inside : riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) x radius ⊆ domain.carrier
  inside_ball : domain.carrier ⊆ riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (S.metric t) x (2 * radius)
  scalar_bounds : ∀ y ∈ domain.carrier,
    C2⁻¹ * S.scalar t x ≤ S.scalar t y ∧ S.scalar t y ≤ C2 * S.scalar t x
  rm_bound : ∀ y ∈ domain.carrier,
    Real.sqrt (Noncollapsing.FlowMetricBall.rmNormSq S t y) ≤ C2 * S.scalar t x
  alternative : CanonicalAlternative S D eps C2 x t domain.carrier
  volume : alternative.requiresVolume →
    ENNReal.ofReal (C2⁻¹ / (S.scalar t x * Real.sqrt (S.scalar t x))) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M (S.metric t) domain.carrier
  gradient : ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
    |Evolution.Curvature.scalarDifferential S t x v| ≤ C2 * S.scalar t x * Real.sqrt (S.scalar t x) *
      Real.sqrt ((S.metric t).inner x v v)
  time_derivative : |derivWithin (fun s => S.scalar s x) (Set.Iic t) t| ≤ C2 * S.scalar t x ^ 2

abbrev ConeChart (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (U : Set M) :=
  DifferentialGeometry.Geometry.Metric.ConeChart.{u, 0, 0, u} 2 g U

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
