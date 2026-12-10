module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureModelFrontier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckCapMainFrontier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientKappaReducedVolumeBound

public section

set_option autoImplicit false

noncomputable section

open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open scoped _root_.DifferentialGeometry.Manifold ContDiff ENNReal

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem ancientModelClassificationDichotomy_of_reducedVolumeBound
    (h : AncientKappaReducedVolumeBound.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)) :
    AncientModelClassificationDichotomy.{u} := by
  intro kappa _ P hP
  exact ancientKappaUniversalKappaGap_of_reducedVolumeBound (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    Topology.Manifold.finrank_threeSpace_eq_three h kappa P hP

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem kappaUniformCanonicalClassification_of_reducedVolumeBound_modelBranches
    (hred : AncientKappaReducedVolumeBound.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel))
    (hbranches : ModelCanonicalWitnessBranches.{u})
    (htransfer : ∀ (eps C1 C2 kappa : ℝ)
      (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
      (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
      IsSolutionOn S D → ∀ (x : M) (t : ℝ),
      Set.Ioo (t - ((1 / 2) * S.scalar t x)⁻¹) t ⊆ D.regular →
      ∀ (W : WindowedModelWitness (1 / 2) kappa S D x t),
      Nonempty (CanonicalWitness W.model.S (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (eps / 2) C1 C2 W.model.basepoint 0) →
        Nonempty (CanonicalWitness S D (eps / 2) C1 C2 x t)) :
    kappaUniformCanonicalClassification.{u} :=
  kappaUniformCanonicalClassification_of_modelBranches
    (ancientModelClassificationDichotomy_of_reducedVolumeBound hred) hbranches htransfer

theorem buffered_canonical_pullback_of_reducedVolumeBound_modelBranches
    (hred : AncientKappaReducedVolumeBound.{u, 0, 0} (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel))
    (hbranches : ModelCanonicalWitnessBranches.{u})
    (htransfer : ∀ (eps C1 C2 kappa : ℝ)
      (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
      (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
      IsSolutionOn S D → ∀ (x : M) (t : ℝ),
      Set.Ioo (t - ((1 / 2) * S.scalar t x)⁻¹) t ⊆ D.regular →
      ∀ (W : WindowedModelWitness (1 / 2) kappa S D x t),
      Nonempty (CanonicalWitness W.model.S (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (eps / 2) C1 C2 W.model.basepoint 0) →
        Nonempty (CanonicalWitness S D (eps / 2) C1 C2 x t)) :
    ∃ epsCan : ℝ, 0 < epsCan ∧ ∀ eps : ℝ, 0 < eps → eps ≤ epsCan →
      ∃ C1 C2 : ℝ, 1 ≤ C1 ∧ 1 ≤ C2 ∧ ∀ kappa : ℝ, 0 < kappa →
        ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
          ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
            [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
            (D : Analysis.TimeInterval.RealTimeInterval) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)),
            IsSolutionOn S D → ∀ (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M) (t : ℝ),
            Set.Ioo (t - (delta * S.scalar t x)⁻¹) t ⊆ D.regular →
            OrientedWitness S D o delta kappa x t → Nonempty (CanonicalWitness S D eps C1 C2 x t) :=
  buffered_canonical_pullback_of_classification
    (kappaUniformCanonicalClassification_of_reducedVolumeBound_modelBranches
      hred hbranches htransfer)

theorem arbitrary_high_curvature_blowup_of_maximalPointSlabCompactnessWithoutBaseNormalization
    [CompactSpace M] {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M)
    (h : MaximalPointSlabCompactnessWithoutBaseNormalization.{u} hT S hS o) :
    ∃ kappa : ℝ, 0 < kappa ∧ ∀ (x : ℕ → M) (t : ℕ → ℝ),
      (∀ i, t i ∈ Set.Ico 0 T) →
      Filter.Tendsto (fun i => S.scalar (t i) (x i)) Filter.atTop Filter.atTop →
        Nonempty (BlowupLimit S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT) o kappa x t) :=
  arbitrary_high_curvature_blowup_of_maximalPointSlabCompactness hT S hS o
    (maximalPointSlabCompactness_of_withoutBaseNormalization hT S hS o h)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
