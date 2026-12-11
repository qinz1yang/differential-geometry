module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.MaximalPointSlabLimit.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureModelFrontier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.MaximalPointSlabReduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.AncientCanonicalNeighborhood
public import DifferentialGeometry.Topology.Exhaustion.Constant
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.FiniteMetricLimit

public section

set_option autoImplicit false

noncomputable section

open scoped Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

omit [I.Boundaryless] in
@[simp] theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps.atTimeSlice_source
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D} {phi : ℕ → ℕ}
    (F : Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := I) (X.atTime (I := I) 0)
      (L.atTime (I := I) 0) phi) (t : ℝ) (k : ℕ) :
    (F.atTimeSlice (I := I) t).source k = F.source k :=
  rfl

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u uE uH

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

section Capture

variable {X : PointedRiemannianSeq.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)}
variable {Lp : PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)} {phi : ℕ → ℕ}

end Capture

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.metricSourceCapture_self (P : PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel))
    (hcomplete : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.metric) :
    Convergence.MetricSourceCapture (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.MaximalPointSlabLimit.pointedRiemannianConvergenceMapsSelf P) := by
  refine DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.metricSourceCapture_of_metricComparisonOn (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.MaximalPointSlabLimit.pointedRiemannianConvergenceMapsSelf P)
    hcomplete (fun _ => P.metric) rfl (fun _ _ => P.metric) (fun _ => rfl) ?_
  intro K _ A hA order eta heta
  filter_upwards with i
  exact ⟨Set.subset_univ K,
    ⟨DifferentialGeometry.Geometry.Metric.Convergence.metricComparisonOnRefl (fun _ => P.metric) K (Set.Icc (-A) 0) order heta⟩⟩

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.orientedConvergenceMaps_self (P : PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel))
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection P.M) :
    ∃ ori : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection P.M, ∀ i y, y ∈
        ((DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.MaximalPointSlabLimit.pointedRiemannianConvergenceMapsSelf P).partialDiffeomorph i).source →
      ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel
          ((DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.MaximalPointSlabLimit.pointedRiemannianConvergenceMapsSelf P).partialDiffeomorph i) y),
        DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientationAt ori o
          ((DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.MaximalPointSlabLimit.pointedRiemannianConvergenceMapsSelf P).partialDiffeomorph i) y hf := by
  refine ⟨o, fun i y _ => ⟨?_, ?_⟩⟩
  · have hd : mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ((DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.M) : P.M → P.M) y =
        ContinuousLinearMap.id ℝ (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) := mfderiv_id
    change Function.Bijective
      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ((DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.M) : P.M → P.M) y)
    rw [hd]
    exact Function.bijective_id
  · exact DifferentialGeometry.Topology.Manifold.preservesTangentOrientationAt_refl o y _

theorem slabSourceBallCapture_of_canonicalMetricComparison {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem0 : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (L : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (phi : ℕ → ℕ)
    (F : Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      ((highCurvatureFlowSequence hT S hS x t htmem0 htpos hpos).atTime 0)
      (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0) phi)
    (hcomplete : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (L.S.metric 0))
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A →
      ∀ order : ℕ, ∀ eta : ℝ, 0 < eta → ∀ᶠ i in Filter.atTop,
        K ⊆ (F.partialDiffeomorph i).source ∧
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun s => L.S.metric s)
          (fun s => ((highCurvatureFlowSequence hT S hS x t htmem0 htpos hpos).term
            (phi i)).S.metric s)
          (F.partialDiffeomorph i) K (Set.Icc (-A) 0) order eta)) :
    ∀ r : ℝ, 0 < r → ∀ᶠ i in Filter.atTop,
      riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
          (rescaledMetric S (t (phi i)) (S.scalar (t (phi i)) (x (phi i)))
            (hpos (phi i)) 0) (x (phi i)) r ⊆
        (fun a => F.partialDiffeomorph i a) '' (F.partialDiffeomorph i).source := by
  have hmain : Convergence.MetricSourceCapture F :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.metricSourceCapture_of_metricComparisonOn
      (X := (highCurvatureFlowSequence hT S hS x t htmem0 htpos hpos).atTime 0)
      (Lp := L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0) F hcomplete (fun s => L.S.metric s) rfl
      (fun i s => ((highCurvatureFlowSequence hT S hS x t htmem0 htpos hpos).term
        (phi i)).S.metric s) (fun _ => rfl) hcmp
  intro r hr
  filter_upwards [hmain r hr] with i hi
  exact hi

theorem maximalPointSlabLimitSelection_of_maximalPointSlabCompactnessAtPastMaximum {T : ℝ}
    (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M)
    (h : MaximalPointSlabCompactnessAtPastMaximum.{u} hT S hS o) :
    ∃ kappa : ℝ, 0 < kappa ∧ MaximalPointSlabLimitSelection.{u} hT S hS o kappa := by
  obtain ⟨kappa, hkpos, hmain⟩ := h
  refine ⟨kappa, hkpos, fun theta htheta x t htpos htmem0 hpos htlower hscalar hmax => ?_⟩
  obtain ⟨L, phi, F, hphi, hanc, _hbase, hconvT, hcmp, _hcap, ori, hor⟩ :=
    hmain theta htheta x t htpos htmem0 hpos htlower hscalar hmax
  exact ⟨L, phi, F, hphi, hanc, hconvT, hcmp, ori, hor⟩

theorem maximalPointSlabCompactnessAtPastMaximum_of_maximalPointSlabLimitSelection {T : ℝ}
    (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) {kappa : ℝ} (hkappa : 0 < kappa)
    (h : MaximalPointSlabLimitSelection.{u} hT S hS o kappa) :
    MaximalPointSlabCompactnessAtPastMaximum.{u} hT S hS o := by
  refine ⟨kappa, hkappa, fun theta htheta x t htpos htmem0 hpos htlower hscalar hmax => ?_⟩
  obtain ⟨L, phi, F, hphi, hanc, hconvT, hcmp, ori, hor⟩ :=
    h theta htheta x t htpos htmem0 hpos htlower hscalar hmax
  obtain ⟨F0, hF0⟩ := hconvT 0 le_rfl
  have hbase : PointedFlowScalarAtBase (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) L 1 :=
    pointedFlowScalarAtBase_of_metricConvergence_at_zero hT S hS x t htmem0 htpos hpos L phi F0 hF0
  have hzero_mem : (0 : ℝ) ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := by
    rw [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier]
    exact Set.mem_Iic.mpr le_rfl
  have hcomplete : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (L.S.metric 0) :=
    ⟨MetricComplete.complete _ (hanc.complete 0 hzero_mem)⟩
  have hcap := slabSourceBallCapture_of_canonicalMetricComparison hT S hS x t htmem0 htpos hpos
    L phi F hcomplete hcmp
  exact ⟨L, phi, F, hphi, hanc, hbase, hconvT, hcmp, hcap, ori, hor⟩

theorem maximalPointSlabCompactnessAtPastMaximum_iff_exists_maximalPointSlabLimitSelection
    {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) :
    MaximalPointSlabCompactnessAtPastMaximum.{u} hT S hS o ↔
      ∃ kappa : ℝ, 0 < kappa ∧ MaximalPointSlabLimitSelection.{u} hT S hS o kappa := by
  constructor
  · exact maximalPointSlabLimitSelection_of_maximalPointSlabCompactnessAtPastMaximum hT S hS o
  · rintro ⟨kappa, hkpos, h⟩
    exact maximalPointSlabCompactnessAtPastMaximum_of_maximalPointSlabLimitSelection hT S hS o
      hkpos h

theorem maximalPointSlabLimitSelection_of_forall_scalar_eq_zero {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) {kappa : ℝ}
    (hscalar : ∀ (t : ℝ) (x : M), S.scalar t x = 0) :
    MaximalPointSlabLimitSelection.{u} hT S hS o kappa := by
  intro theta htheta x t htpos htmem0 hpos
  exact absurd (hpos 0) (by rw [hscalar (t 0) (x 0)]; exact lt_irrefl 0)

theorem maximalPointSlabCompactnessAtPastMaximum_of_forall_scalar_eq_zero {T : ℝ}
    (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M)
    (hscalar : ∀ (t : ℝ) (x : M), S.scalar t x = 0) :
    MaximalPointSlabCompactnessAtPastMaximum.{u} hT S hS o :=
  maximalPointSlabCompactnessAtPastMaximum_of_maximalPointSlabLimitSelection hT S hS o
    one_pos (maximalPointSlabLimitSelection_of_forall_scalar_eq_zero hT S hS o hscalar)

theorem maximalPointSlabLimitSelection_euclidean {T : ℝ} (hT : 0 < T)
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection ThreeSpace) {kappa : ℝ} :
    MaximalPointSlabLimitSelection (M := ThreeSpace) hT
      (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.const (euclideanMetric (E := ThreeSpace))
        )
      (isSolutionOn_const_of_ricciTensor_eq_zero (euclideanMetric (E := ThreeSpace))
        (fun x v w => DifferentialGeometry.Geometry.euclideanMetric_ricciTensor x v w)
        (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) o kappa := by
  refine maximalPointSlabLimitSelection_of_forall_scalar_eq_zero hT _ _ o ?_
  intro t x
  simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.const_metric]
  exact metricScalarAt_eq_zero_of_ricciTensor_eq_zero (euclideanMetric (E := ThreeSpace)) x
    (fun v w => DifferentialGeometry.Geometry.euclideanMetric_ricciTensor x v w)

theorem maximalPointSlabCompactnessAtPastMaximum_euclidean {T : ℝ} (hT : 0 < T)
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection ThreeSpace) :
    MaximalPointSlabCompactnessAtPastMaximum (M := ThreeSpace) hT
      (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.const (euclideanMetric (E := ThreeSpace))
        )
      (isSolutionOn_const_of_ricciTensor_eq_zero (euclideanMetric (E := ThreeSpace))
        (fun x v w => DifferentialGeometry.Geometry.euclideanMetric_ricciTensor x v w)
        (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) o := by
  refine maximalPointSlabCompactnessAtPastMaximum_of_forall_scalar_eq_zero hT _ _ o ?_
  intro t x
  simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.const_metric]
  exact metricScalarAt_eq_zero_of_ricciTensor_eq_zero (euclideanMetric (E := ThreeSpace)) x
    (fun v w => DifferentialGeometry.Geometry.euclideanMetric_ricciTensor x v w)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
