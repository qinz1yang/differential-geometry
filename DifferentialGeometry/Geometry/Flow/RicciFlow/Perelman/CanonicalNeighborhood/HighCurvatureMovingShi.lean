module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureInjectivity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureSequenceEstimates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.FiniteArcWindowCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi.CurvatureDerivativeBounds

public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel
open KappaSolutions

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

section

private theorem atTime_cast {D D' : Analysis.TimeInterval.RealTimeInterval} (h : D = D')
    (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel D) (s : ℝ) :
    (h ▸ F).atTime s = F.atTime s := by
  cases h
  rfl

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]

@[simp] theorem highCurvatureArcSeq_atTime [SigmaCompactSpace M] {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i)) (i : ℕ) (s : ℝ) :
    ((highCurvatureArcSeq hT S hS x t htmem htpos hpos).term i).atTime s =
      ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i).atTime s := by
  exact atTime_cast (highCurvatureInterval_eq_arcInterval S x t htpos hpos i) _ s

theorem exists_highCurvatureArcSeq_window_estimates [CompactSpace M] [ConnectedSpace M]
    [T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)] {T theta A : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hmax : ∀ i s, s ∈ Icc 0 (t i) → ∀ y : M,
      S.scalar s y ≤ S.scalar (t i) (x i))
    (htheta : 0 < theta) (htlower : ∀ᶠ i in atTop, theta ≤ t i)
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop) (hA : 0 < A) :
    ∃ N : ℕ, ∃ hcov : ∀ k,
        A ≤ ((highCurvatureArcSeq hT S hS x t htmem htpos hpos).tail N).horizon k,
      Nonempty (WindowCompactnessEstimates
        ((highCurvatureArcSeq hT S hS x t htmem htpos hpos).tail N) A hA hcov) ∧
      ∀ k m : ℕ, ∀ s ∈ Icc (-A) 0,
        ∀ y : ((((highCurvatureArcSeq hT S hS x t htmem htpos hpos).tail N).window
            A hA hcov).term k).M,
          CurvatureOperator.Derivatives.curvDerivNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) m
            (((((highCurvatureArcSeq hT S hS x t htmem htpos hpos).tail N).window
              A hA hcov).term k).S.metric s) y ≤
            shiLocalUniformBound 3 m 16 4 * 16 := by
  let X := highCurvatureArcSeq hT S hS x t htmem htpos hpos
  obtain ⟨rho, hrho, hinj⟩ := highCurvatureFlowSequence_hasInjRadiusAt_eventually
    hT S hS x t htmem htpos hpos hmax hscalar
  have hwindow := high_curvature_interval_eventually_contains_closed_window
    S x t htpos hpos htheta htlower hscalar A
  have hrm := highCurvatureFlowSequence_rmNormSq_eventually_le_of_past_scalar_maximum
    hT S hS x t htmem htpos hpos hmax hscalar
  have hspatial := highCurvatureFlowSequence_curvDerivNorm_eventually_le_on_closed_window
    hT S hS x t htmem htpos hpos hmax htheta htlower hscalar A
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hwindow.and (hrm.and (hinj.and hspatial)))
  have hcov : ∀ k, A ≤ (X.tail N).horizon k := by
    intro k
    have h := ((hN (k + N) (Nat.le_add_left _ _)).1.1
      (show -A ∈ Icc (-A) 0 from ⟨le_rfl, neg_nonpos.mpr hA.le⟩)).1
    change A ≤ t (k + N) * S.scalar (t (k + N)) (x (k + N))
    linarith
  let Y := (X.tail N).window A hA hcov
  have htime (k : ℕ) (s : ℝ) :
      (Y.term k).atTime s =
        ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term (k + N)).atTime s := by
    exact highCurvatureArcSeq_atTime hT S hS x t htmem htpos hpos (k + N) s
  refine ⟨N, hcov, ?_, ?_⟩
  · refine ⟨{ complete := ?_, curvature := ?_, injectivity := ?_, connected := ?_ }⟩
    · refine ⟨fun k s hs => ?_⟩
      change MetricComplete ((Y.term k).atTime s)
      rw [htime]
      exact (RiemannianMetricComplete.of_compact
        (rescaledMetric S (t (k + N)) (S.scalar (t (k + N)) (x (k + N)))
          (hpos (k + N)) s)).complete
    · refine ⟨fun a b hab => ⟨243, by norm_num, fun k s hs => ?_⟩⟩
      let rmBound (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) : Prop :=
        ∀ y : P.M, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.metric y 4
          (metricRm04At P.metric y) ≤ 243
      change rmBound ((Y.term k).atTime s)
      rw [htime]
      have hsi : s ∈ Icc (-A) 0 := by
        have h := hab hs
        change s ∈ (arcInterval A).carrier at h
        rwa [arcInterval_carrier hA] at h
      exact (hN (k + N) (Nat.le_add_left _ _)).2.1 s
        ((hN (k + N) (Nat.le_add_left _ _)).1.1 hsi)
    · refine ⟨rho, hrho, fun k => ?_⟩
      change Bounds.HasInjRadiusAt ((Y.term k).atTime 0) (((Y.term k).atTime 0).basepoint) rho
      rw [htime]
      exact (hN (k + N) (Nat.le_add_left _ _)).2.2.1 _
    · intro k
      change @ConnectedSpace ((Y.term k).atTime 0).M ((Y.term k).atTime 0).topology
      rw [htime]
      exact ‹ConnectedSpace M›
  · intro k m s hs
    let derivBound (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) : Prop :=
      ∀ y : P.M, CurvatureOperator.Derivatives.curvDerivNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) m P.metric y ≤
        shiLocalUniformBound 3 m 16 4 * 16
    change derivBound ((Y.term k).atTime s)
    rw [htime]
    exact (hN (k + N) (Nat.le_add_left _ _)).2.2.2 m s hs

end

section

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]

theorem exists_highCurvatureArcSeq_window_movingShi_bounds [CompactSpace M] [ConnectedSpace M]
    [T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)] {T theta A : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hmax : ∀ i s, s ∈ Icc 0 (t i) → ∀ y : M,
      S.scalar s y ≤ S.scalar (t i) (x i))
    (htheta : 0 < theta) (htlower : ∀ᶠ i in atTop, theta ≤ t i)
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop) (hA : 0 < A) :
    ∃ N : ℕ, ∃ hcov : ∀ k,
        A ≤ ((highCurvatureArcSeq hT S hS x t htmem htpos hpos).tail N).horizon k,
      Nonempty (WindowCompactnessEstimates
        ((highCurvatureArcSeq hT S hS x t htmem htpos hpos).tail N) A hA hcov) ∧
      (∀ k m : ℕ, ∀ s ∈ Icc (-A) 0,
        ∀ y : ((((highCurvatureArcSeq hT S hS x t htmem htpos hpos).tail N).window
            A hA hcov).term k).M,
          CurvatureOperator.Derivatives.curvDerivNorm (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) m
            (((((highCurvatureArcSeq hT S hS x t htmem htpos hpos).tail N).window
              A hA hcov).term k).S.metric s) y ≤
            shiLocalUniformBound 3 m 16 4 * 16) ∧
      ∀ n : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ k : ℕ,
        DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn univ (-A) 0
          (fun _ s => ((((highCurvatureArcSeq hT S hS x t htmem htpos hpos).tail N).window
            A hA hcov).term k).S.metric s) n K := by
  have hmain := exists_highCurvatureArcSeq_window_estimates
    hT S hS x t htmem htpos hpos hmax htheta htlower hscalar hA
  obtain ⟨N, hcov, hest, hspatial⟩ := hmain
  exact ⟨N, hcov, hest, hspatial, fun n =>
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi.movingShiBoundOn_of_curvDerivNorm_on_closed_interval
      (((highCurvatureArcSeq hT S hS x t htmem htpos hpos).tail N).window A hA hcov)
      n (fun m => shiLocalUniformBound 3 m 16 4 * 16)
      (fun k m _ s hs y => hspatial k m s hs y)⟩

end

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
