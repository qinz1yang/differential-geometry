module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureSequence
public import DifferentialGeometry.Topology.Exhaustion.Constant

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.MaximalPointSlabLimit

open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

noncomputable def _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps.atTimeSlice
    {X : Compactness.Foundations.PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D} {phi : ℕ → ℕ}
    (F : Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := I) (X.atTime (I := I) 0)
      (L.atTime (I := I) 0) phi) (t : ℝ) :
    Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (I := I) (X.atTime (I := I) t)
      (L.atTime (I := I) t) phi :=
  { partialDiffeomorph := F.partialDiffeomorph
    source_exhausts := F.source_exhausts
    base_mem := F.base_mem
    basepoint_map := F.basepoint_map }

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.MaximalPointSlabLimit

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u uE uH

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Manifold.Background
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

noncomputable def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.MaximalPointSlabLimit.pointedRiemannianConvergenceMapsSelf
    (P : PointedRiemannianManifold.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)) :
    Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      (⟨fun _ : ℕ => P⟩ : PointedRiemannianSeq.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)) P id where
  partialDiffeomorph _ := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.M
  source_exhausts := by
    have hfun : (fun _ : ℕ => (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.M).source) =
        (fun _ : ℕ => (Set.univ : Set P.M)) := by
      funext _
      rfl
    rw [hfun]
    exact DifferentialGeometry.Topology.ExhaustsByOpen.univ P.M
  base_mem _ := Set.mem_univ _
  basepoint_map _ := rfl

def MaximalPointSlabLimitSelection {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (o : TangentOrientationSection M) (kappa : ℝ) : Prop :=
  ∀ theta : ℝ, 0 < theta →
    ∀ (x : ℕ → M) (t : ℕ → ℝ) (htpos : ∀ i, 0 < t i)
      (htmem0 : ∀ i, t i ∈ Set.Ico (0 : ℝ) T)
      (hpos : ∀ i, 0 < S.scalar (t i) (x i)),
      (∀ i, theta ≤ t i) →
      Filter.Tendsto (fun i => S.scalar (t i) (x i)) Filter.atTop Filter.atTop →
      (∀ i s, s ∈ Set.Icc 0 (t i) → ∀ y : M,
        S.scalar s y ≤ S.scalar (t i) (x i)) →
      ∃ (L : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (phi : ℕ → ℕ)
        (F : Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
          ((highCurvatureFlowSequence hT S hS x t htmem0 htpos hpos).atTime 0)
          (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 0) phi),
        StrictMono phi ∧ IsAncientKappaSolution (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) kappa L ∧
        (∀ t' : ℝ, t' ≤ 0 →
          ∃ Ft : Convergence.PointedRiemannianConvergenceMaps (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
            ((highCurvatureFlowSequence hT S hS x t htmem0 htpos hpos).atTime t')
            (L.atTime (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) t') phi,
            ∀ K : Set L.M, IsCompact K → Convergence.metricSourceConvergesOn (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) Ft
              (CanonicalMetricCompactness.canonicalSourceData (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) Ft) K 2) ∧
        (∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A →
          ∀ order : ℕ, ∀ eta : ℝ, 0 < eta → ∀ᶠ i in Filter.atTop,
            K ⊆ (F.partialDiffeomorph i).source ∧
            Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun s => L.S.metric s)
              (fun s =>
                ((highCurvatureFlowSequence hT S hS x t htmem0 htpos hpos).term
                  (phi i)).S.metric s)
              (F.partialDiffeomorph i) K (Set.Icc (-A) 0) order eta)) ∧
        (∃ ori : TangentOrientationSection L.M, ∀ i y,
          y ∈ (F.partialDiffeomorph i).source →
          ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph i) y),
            PreservesTangentOrientationAt ori o (F.partialDiffeomorph i) y hf)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
