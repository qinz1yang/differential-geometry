module

public import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.Local
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.EntropyBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.MaximalPointSlabReduction

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds

public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)]

theorem highCurvatureFlowSequence_hasInjRadiusAt_eventually_on_carrier
    {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hmax : ∀ i s, s ∈ Icc 0 (t i) → ∀ y : M,
      S.scalar s y ≤ S.scalar (t i) (x i))
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ᶠ i in atTop,
      ∀ s ∈ (highCurvatureInterval S x t htpos hpos i).carrier,
      ∀ y : ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i).M,
        HasInjRadiusAt
          (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i).atTime s)
          y rho := by
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  obtain ⟨kappa, hkappa, hbelow⟩ :=
    spatial_no_local_collapsing (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) hT S hS hdim (rho := 1) one_pos
  obtain ⟨iota, hiota, hinj⟩ := DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.local_metric_injectivity (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) hkappa
  refine ⟨iota * (1 / 4), mul_pos hiota (by norm_num), ?_⟩
  have hrm := highCurvatureFlowSequence_rmNormSq_eventually_le_of_past_scalar_maximum
    hT S hS x t htmem htpos hpos hmax hscalar
  filter_upwards [hrm, hscalar.eventually_ge_atTop 1] with i hi hQi s hs y
  let F := (highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i
  let P := parabolicSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) S (t i) (S.scalar (t i) (x i)) (hpos i)
  have hsP : s ∈ (parabolicInterval (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)
      (t i) (S.scalar (t i) (x i)) (htmem i)).carrier :=
    highCurvatureInterval_carrier_subset hT S x t htpos hpos htmem i hs
  let B : Noncollapsing.FlowMetricBall P ⟨s, hsP⟩ := ⟨y, 1 / 4, by norm_num⟩
  have hcontrol : B.IsSpatiallyRmControlled := by
    intro z hz
    have h := hi s hs z
    change (1 / 4 : ℝ) ^ 4 * F.rmNormSq s z ≤ 1
    norm_num
    linarith
  have hnoncollapse := parabolic_spatial_noncollapse (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) S (t i)
    (S.scalar (t i) (x i)) (hpos i) (htmem i) kappa 1 hbelow
  have hscale : B.radius ≤ Real.sqrt (S.scalar (t i) (x i)) * 1 := by
    have hsqrt : 1 ≤ Real.sqrt (S.scalar (t i) (x i)) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hQi
    change (1 / 4 : ℝ) ≤ _
    linarith
  have hvol := (hnoncollapse.2 ⟨s, hsP⟩ B hscale hcontrol).2
  have hcurv : ∀ z ∈ riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric s) y (1 / 4),
      (1 / 4 : ℝ) ^ 4 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric s) z 4
        (metricRm04At (F.S.metric s) z) ≤ 1 := by
    intro z hz
    exact hcontrol z hz
  have hvol' : ENNReal.ofReal (kappa * (1 / 4 : ℝ) ^ Module.finrank ℝ ThreeSpace) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F.M (F.S.metric s)
        (riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (F.S.metric s) y (1 / 4)) := by
    rw [ENNReal.ofReal_mul hkappa.le,
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    convert hvol using 1
    rfl
  let : CompactSpace F.M := ‹CompactSpace M›
  have hcomplete : RiemannianMetricComplete (F.S.metric s) :=
    RiemannianMetricComplete.of_compact _
  exact hasInjRadiusAt_of_expMap_injOn (F.atTime s) y (mul_pos hiota (by norm_num))
    (hinj F.M (F.S.metric s) hcomplete y (1 / 4) (by norm_num) hcurv hvol')

theorem highCurvatureFlowSequence_hasInjRadiusAt_eventually
    {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hmax : ∀ i s, s ∈ Icc 0 (t i) → ∀ y : M,
      S.scalar s y ≤ S.scalar (t i) (x i))
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ᶠ i in atTop,
      ∀ y : ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i).M,
        HasInjRadiusAt
          (((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i).atTime 0)
          y rho := by
  obtain ⟨rho, hrho, hbound⟩ :=
    highCurvatureFlowSequence_hasInjRadiusAt_eventually_on_carrier
      hT S hS x t htmem htpos hpos hmax hscalar
  refine ⟨rho, hrho, ?_⟩
  filter_upwards [hbound] with i hi
  exact hi 0 ⟨neg_nonpos.mpr (mul_pos (htpos i) (hpos i)).le, le_rfl⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
