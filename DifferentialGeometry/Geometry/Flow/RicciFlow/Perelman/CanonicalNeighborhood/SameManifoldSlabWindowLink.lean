module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.FlowLayerAncientLimit
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
theorem sameManifoldSlab_isSolutionOn_intervalCast {D₁ D₂ : Analysis.TimeInterval.RealTimeInterval} (h : D₁ = D₂)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (hS : IsSolutionOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) S D₁) :
    IsSolutionOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) S D₂ := by
  cases h
  exact hS

theorem highCurvatureSlabIntervalEq {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i)) (i : ℕ) :
    (highCurvatureFlowSequence hT S hS x t htmem htpos hpos).interval i =
      KappaSolutions.arcInterval (t i * S.scalar (t i) (x i)) :=
  KappaSolutions.highCurvatureInterval_eq_arcInterval S x t htpos hpos i

noncomputable def highCurvatureSlabFlow {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i)) (i : ℕ) :
    PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      (KappaSolutions.arcInterval (t i * S.scalar (t i) (x i))) :=
  { (highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i with
    isSolution := by
      have h := ((highCurvatureFlowSequence hT S hS x t htmem htpos hpos).term i).isSolution
      have he := highCurvatureSlabIntervalEq hT S hS x t htmem htpos hpos i
      exact isSolutionOn_timeRestrict h (fun _ hx => by rwa [he]) (fun _ hx => by rwa [he]) }

@[simp] theorem highCurvatureSlabFlow_basepoint {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i)) (i : ℕ) :
    (highCurvatureSlabFlow hT S hS x t htmem htpos hpos i).basepoint = x i :=
  rfl

theorem highCurvatureSlabFlow_metric {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i)) (i : ℕ) (s : ℝ) :
    (highCurvatureSlabFlow hT S hS x t htmem htpos hpos i).S.metric s =
      rescaledMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) S (t i) (S.scalar (t i) (x i)) (hpos i) s :=
  congrFun (highCurvatureFlowSequence_metric hT S hS x t htmem htpos hpos i) s

noncomputable def highCurvatureSameManifoldFlowSeq {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i)) :
    KappaSolutions.SameManifoldFlowSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M where
  horizon i := t i * S.scalar (t i) (x i)
  horizon_pos i := mul_pos (htpos i) (hpos i)
  basepoint i := x i
  t2TangentBundle := (highCurvatureSlabFlow hT S hS x t htmem htpos hpos 0).t2TangentBundle
  solution i := (highCurvatureSlabFlow hT S hS x t htmem htpos hpos i).S
  isSolution i := (highCurvatureSlabFlow hT S hS x t htmem htpos hpos i).isSolution

@[simp] theorem highCurvatureSameManifoldFlowSeq_horizon {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i)) (i : ℕ) :
    (highCurvatureSameManifoldFlowSeq hT S hS x t htmem htpos hpos).horizon i =
      t i * S.scalar (t i) (x i) :=
  rfl

@[simp] theorem highCurvatureSameManifoldFlowSeq_basepoint {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i)) (i : ℕ) :
    (highCurvatureSameManifoldFlowSeq hT S hS x t htmem htpos hpos).basepoint i = x i :=
  rfl

@[simp] theorem highCurvatureSameManifoldFlowSeq_metricFamily {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i)) (i : ℕ) (s : ℝ) :
    ((highCurvatureSameManifoldFlowSeq hT S hS x t htmem htpos hpos).solution i).metric s =
      rescaledMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) S (t i) (S.scalar (t i) (x i)) (hpos i) s :=
  highCurvatureSlabFlow_metric hT S hS x t htmem htpos hpos i s

@[simp] theorem highCurvatureSameManifoldFlowSeq_term_metric {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i)) (i : ℕ) (u : ℝ) :
    (((highCurvatureSameManifoldFlowSeq hT S hS x t htmem htpos hpos).toFiniteArcFlowSeq.term
      i).atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) u).metric =
      rescaledMetric (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) S (t i) (S.scalar (t i) (x i)) (hpos i) u :=
  highCurvatureSlabFlow_metric hT S hS x t htmem htpos hpos i u

theorem highCurvatureSameManifoldFlowSeq_horizon_tendsto {T theta : ℝ} (hT : 0 < T)
    (htheta : 0 < theta)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i)) (htle : ∀ i, theta ≤ t i)
    (hscalar : Filter.Tendsto (fun i => S.scalar (t i) (x i)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (highCurvatureSameManifoldFlowSeq hT S hS x t htmem htpos hpos).horizon
      Filter.atTop Filter.atTop := by
  have hfun : (highCurvatureSameManifoldFlowSeq hT S hS x t htmem htpos hpos).horizon =
      fun i => t i * S.scalar (t i) (x i) := rfl
  rw [hfun]
  exact DifferentialGeometry.Analysis.tendsto_mul_atTop_of_pos_le theta htheta t
    (fun i => S.scalar (t i) (x i)) htle hscalar

noncomputable def highCurvatureSlabArcSeq {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i)) :
    KappaSolutions.FiniteArcFlowSeq.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) :=
  (highCurvatureSameManifoldFlowSeq hT S hS x t htmem htpos hpos).toFiniteArcFlowSeq

def SlabSameManifoldWindowCompactness {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hTend : Filter.Tendsto (highCurvatureSlabArcSeq hT S hS x t htmem htpos hpos).horizon
      Filter.atTop Filter.atTop) : Prop :=
  KappaSolutions.SameManifoldWindowCompactness
    (highCurvatureSameManifoldFlowSeq hT S hS x t htmem htpos hpos) hTend

noncomputable def SlabWindowEstimates {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hTend : Filter.Tendsto (highCurvatureSlabArcSeq hT S hS x t htmem htpos hpos).horizon
      Filter.atTop Filter.atTop) :=
  let X := highCurvatureSlabArcSeq hT S hS x t htmem htpos hpos
  ∀ m : ℕ, KappaSolutions.WindowCompactnessEstimates (X.tail (X.windowShift hTend m))
    (KappaSolutions.windowHorizon m) (KappaSolutions.windowHorizon_pos m)
    (fun k => X.le_horizon_add_windowShift hTend m k)

theorem slabSameManifoldWindowCompactness_of_windowCompactnessFrontier {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hTend : Filter.Tendsto (highCurvatureSlabArcSeq hT S hS x t htmem htpos hpos).horizon
      Filter.atTop Filter.atTop)
    (hfrontier : KappaSolutions.WindowCompactnessFrontier
      (highCurvatureSlabArcSeq hT S hS x t htmem htpos hpos) hTend) :
    SlabSameManifoldWindowCompactness hT S hS x t htmem htpos hpos hTend :=
  KappaSolutions.sameManifoldWindowCompactness_of_windowCompactnessFrontier _ _ hfrontier

theorem finiteArcWindowCompactnessInput_of_slabSameManifoldWindowCompactness {T : ℝ}
    (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hTend : Filter.Tendsto (highCurvatureSlabArcSeq hT S hS x t htmem htpos hpos).horizon
      Filter.atTop Filter.atTop)
    (h : SlabSameManifoldWindowCompactness hT S hS x t htmem htpos hpos hTend)
    (hest : SlabWindowEstimates hT S hS x t htmem htpos hpos hTend) :
    KappaSolutions.FiniteArcWindowCompactnessInput
      (highCurvatureSlabArcSeq hT S hS x t htmem htpos hpos) hTend :=
  fun m φ hφ => h m φ hφ (hest m)

theorem exists_strictMono_windowConverges_of_slabSameManifoldWindowCompactness {T : ℝ}
    (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (x : ℕ → M) (t : ℕ → ℝ)
    (htmem : ∀ i, t i ∈ Set.Ico (0 : ℝ) T) (htpos : ∀ i, 0 < t i)
    (hpos : ∀ i, 0 < S.scalar (t i) (x i))
    (hTend : Filter.Tendsto (highCurvatureSlabArcSeq hT S hS x t htmem htpos hpos).horizon
      Filter.atTop Filter.atTop)
    (h : SlabSameManifoldWindowCompactness hT S hS x t htmem htpos hpos hTend)
    (hest : SlabWindowEstimates hT S hS x t htmem htpos hpos hTend) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ,
      (highCurvatureSlabArcSeq hT S hS x t htmem htpos hpos).WindowConverges
        hTend m (fun k => φ (m + k)) :=
  KappaSolutions.exists_strictMono_forall_shift_windowConverges _ hTend
    (finiteArcWindowCompactnessInput_of_slabSameManifoldWindowCompactness hT S hS x t htmem htpos
      hpos hTend h hest)
    (fun m φ ψ L hψ hconv =>
      KappaSolutions.FiniteArcFlowSeq.windowConverges_subseqClosure _ hTend m φ ψ L hψ hconv)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open scoped _root_.DifferentialGeometry.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

noncomputable def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps.atTimeSlice
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) X.D} {subseq : ℕ → ℕ}
    (Φ : Compactness.Foundations.PointedCGHMaps (I := I) X (L.atTime (I := I) 0) subseq) (t : ℝ) :
    Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := I) (X.atTime (I := I) t)
      (L.atTime (I := I) t) subseq where
  partialDiffeomorph k := Φ.partialDiffeomorph k
  source_exhausts := Φ.source_exhausts
  base_mem k := Φ.base_mem k
  basepoint_map k := Φ.basepoint_map k

omit [I.Boundaryless] in
@[simp] theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps.atTimeSlice_source
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) X.D} {subseq : ℕ → ℕ}
    (Φ : Compactness.Foundations.PointedCGHMaps (I := I) X (L.atTime (I := I) 0) subseq) (t : ℝ) (k : ℕ) :
    (Φ.atTimeSlice (I := I) t).source k = Φ.source k :=
  rfl

omit [I.Boundaryless] in
theorem metricSourceConvergesOn_atTimeSlice
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) X.D} {subseq : ℕ → ℕ}
    {Φ : Compactness.Foundations.PointedCGHMaps (I := I) X (L.atTime (I := I) 0) subseq}
    {D : ∀ k : ℕ, Compactness.Foundations.SourceDomainMetricData (I := I) Φ k} {K : Set (L.atTime (I := I) 0).M}
    {p : ℕ} {t : ℝ}
    (h : Compactness.Foundations.SourceMetricCPConvergenceOn (I := I) Φ D K p t)
    (D' : ∀ k : ℕ, Compactness.CheegerGromov.Pointed.Convergence.MetricSourceData (I := I) (Φ.atTimeSlice (I := I) t) k)
    (hderiv : ∀ k : ℕ,
      (D' k).derivNormSupOn (I := I) K p = (D k).derivNormSupOn (I := I) K p t) :
    Compactness.CheegerGromov.Pointed.Convergence.metricSourceConvergesOn (I := I) (Φ.atTimeSlice (I := I) t) D' K p := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := h ε hε
  exact ⟨k0, fun k hk => ⟨(hk0 k hk).1, by rw [hderiv k]; exact (hk0 k hk).2⟩⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

end
