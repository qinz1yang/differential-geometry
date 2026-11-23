module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureSequence
public import DifferentialGeometry.Topology.Exhaustion.Constant

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Topology

namespace DifferentialGeometry.CheegerGromovCompactness

open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}

noncomputable def PointedRiemannianConvergenceMaps.atTimeSlice
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) D} {phi : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps (I := I) (X.atTime (I := I) 0)
      (L.atTime (I := I) 0) phi) (t : ℝ) :
    PointedRiemannianConvergenceMaps (I := I) (X.atTime (I := I) t)
      (L.atTime (I := I) t) phi :=
  { partialDiffeomorph := F.partialDiffeomorph
    source_exhausts := F.source_exhausts
    base_mem := F.base_mem
    basepoint_map := F.basepoint_map }

end DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u uE uH

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Tensor0SBundle
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

noncomputable def _root_.DifferentialGeometry.CheegerGromovCompactness.pointedRiemannianConvergenceMapsSelf
    (P : PointedRiemannianManifold.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel)) :
    PointedRiemannianConvergenceMaps (I := Topology.Manifold.ThreeSpaceModel)
      (⟨fun _ : ℕ => P⟩ : PointedRiemannianSeq.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel)) P id where
  partialDiffeomorph _ := PartialDiffeomorph.refl (I := Topology.Manifold.ThreeSpaceModel) P.M
  source_exhausts := by
    have hfun : (fun _ : ℕ => (PartialDiffeomorph.refl (I := Topology.Manifold.ThreeSpaceModel) P.M).source) =
        (fun _ : ℕ => (Set.univ : Set P.M)) := by
      funext _
      rfl
    rw [hfun]
    exact ExhaustsByOpen.univ P.M
  base_mem _ := Set.mem_univ _
  basepoint_map _ := rfl

def MaximalPointSlabLimitSelection {T : ℝ} (hT : 0 < T)
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (hS : IsSolutionOn S) (o : TangentOrientationSection M) (kappa : ℝ) : Prop :=
  ∀ theta : ℝ, 0 < theta →
    ∀ (x : ℕ → M) (t : ℕ → ℝ) (htpos : ∀ i, 0 < t i)
      (htmem0 : ∀ i, t i ∈ Set.Ico (0 : ℝ) T)
      (hpos : ∀ i, 0 < S.scalar (t i) (x i)),
      (∀ i, theta ≤ t i) →
      Filter.Tendsto (fun i => S.scalar (t i) (x i)) Filter.atTop Filter.atTop →
      (∀ i s, s ∈ Set.Icc 0 (t i) → ∀ y : M,
        S.scalar s y ≤ S.scalar (t i) (x i)) →
      ∃ (L : PointedFlowData.{u, 0, 0} (I := Topology.Manifold.ThreeSpaceModel) ancientTimeInterval) (phi : ℕ → ℕ)
        (F : PointedRiemannianConvergenceMaps (I := Topology.Manifold.ThreeSpaceModel)
          ((highCurvatureFlowSequence hT S hS x t htmem0 htpos hpos).atTime 0)
          (L.atTime (I := Topology.Manifold.ThreeSpaceModel) 0) phi),
        StrictMono phi ∧ IsAncientKappaSolution (I := Topology.Manifold.ThreeSpaceModel) kappa L ∧
        (∀ t' : ℝ, t' ≤ 0 →
          ∃ Ft : PointedRiemannianConvergenceMaps (I := Topology.Manifold.ThreeSpaceModel)
            ((highCurvatureFlowSequence hT S hS x t htmem0 htpos hpos).atTime t')
            (L.atTime (I := Topology.Manifold.ThreeSpaceModel) t') phi,
            ∀ K : Set L.M, IsCompact K → metricSourceConvergesOn (I := Topology.Manifold.ThreeSpaceModel) Ft
              (CanonicalMetricCompactness.canonicalSourceData (I := Topology.Manifold.ThreeSpaceModel) Ft) K 2) ∧
        (∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A →
          ∀ order : ℕ, ∀ eta : ℝ, 0 < eta → ∀ᶠ i in Filter.atTop,
            K ⊆ (F.partialDiffeomorph i).source ∧
            Nonempty (Geometry.Metric.Comparison.MetricComparisonOn (fun s => L.S.base.metric s)
              (fun s =>
                ((highCurvatureFlowSequence hT S hS x t htmem0 htpos hpos).term
                  (phi i)).S.base.metric s)
              (F.partialDiffeomorph i) K (Set.Icc (-A) 0) order eta)) ∧
        (∃ ori : TangentOrientationSection L.M, ∀ i y,
          y ∈ (F.partialDiffeomorph i).source →
          ∃ hf : Function.Bijective (mfderiv Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel (F.partialDiffeomorph i) y),
            PreservesTangentOrientationAt ori o (F.partialDiffeomorph i) y hf)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
