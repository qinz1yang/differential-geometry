module

public import DifferentialGeometry.Geometry.Curvature.SectionalLowerBound
public import DifferentialGeometry.Geometry.Neck.CylinderReference
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
public import DifferentialGeometry.Geometry.Metric.ConeChart.Defs
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs
public import DifferentialGeometry.Geometry.Neck.CollarMetricControl
public import DifferentialGeometry.Geometry.Neck.CylinderReferenceModel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.DiagonalTranslatedNeck
public import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OrdinaryCylinderMass
public import DifferentialGeometry.Analysis.Calculus.SecondDifference
public import DifferentialGeometry.Topology.Homotopy.LoopModel
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.CylinderDiagonal
public import DifferentialGeometry.Geometry.Metric.Cylinder.CylinderAxialNormalization

public section


set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open KappaSolutions

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]

omit [T2Space M] in
theorem pullbackMetric_diagonal_at_zero
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₘ⟮Neck.CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ M)
    (hmetric : ∀ t : ℝ, ∀ ht : t ≤ 0,
      localPullMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) d) DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
        DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph =
          Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric 0) d = cylinderDiagonalQuotientMetric := by
  apply localPullMetric_injective_of_surjective DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
    DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_surjective
  rw [hmetric 0 le_rfl, scalarOneShrinkingCylinderMetric_zero_eq_roundShrinker,
    localPullMetric_cylinderDiagonalQuotientMetric]

theorem scalar_eq_one_of_diagonal_shrinking_model
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (d : DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.CylinderDiagonalQuotient ≃ₘ⟮Neck.CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ M)
    (hmetric : ∀ t : ℝ, ∀ ht : t ≤ 0,
      localPullMetric (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) d) DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap
        DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph =
          Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) (x : M) :
    S.scalar 0 x = 1 := by
  obtain ⟨z, rfl⟩ := d.surjective x
  obtain ⟨p, rfl⟩ := DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_surjective z
  let j : Neck.Cylinder → M := (d ∘ DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap) ∘ Metric.Cylinder.cylinderLineTranslation 0
  let hj := isLocalDiffeomorph_comp
    (isLocalDiffeomorph_comp d.isLocalDiffeomorph DifferentialGeometry.Topology.ProjectiveSpace.cylinderDiagonalQuotientMap_isLocalDiffeomorph)
    (Metric.Cylinder.cylinderLineTranslation 0).isLocalDiffeomorph
  have hlocal : localPullMetric (S.metric 0) j hj = Metric.Cylinder.scalarOneShrinkingCylinderMetric 0 (by norm_num) :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.localPullMetric_diagonal_projection_translate (S.metric 0) d 0 0 _ (hmetric 0 le_rfl)
  have hh := metricScalarAt_localPull (S.metric 0) j hj p
  rw [hlocal, Metric.Cylinder.scalarOneShrinkingCylinderMetric_zero, DifferentialGeometry.Geometry.Metric.Cylinder.doubleSphereCylinderMetric_scalar] at hh
  change metricScalarAt (S.metric 0) (d (DifferentialGeometry.Topology.ProjectiveSpace.CylinderQuotient.cylinderDiagonalQuotientMap p)) = 1
  simpa only [j, Function.comp_apply, Metric.Cylinder.cylinderLineTranslation_apply, add_zero, Prod.mk.eta] using hh.symm

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end
