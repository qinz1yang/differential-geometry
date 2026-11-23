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

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open Surgery.Topology
open KappaSolutions

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M]

omit [T2Space M] in
theorem pullbackMetric_diagonal_at_zero
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) ancientTimeInterval)
    (d : Geometry.CylinderDiagonalQuotient ≃ₘ⟮Neck.CylinderModel, Topology.Manifold.ThreeSpaceModel⟯ M)
    (hmetric : ∀ t : ℝ, ∀ ht : t ≤ 0,
      localPullMetric (Diffeomorph.pullbackMetricCross (S.base.metric t) d) cylinderDiagonalQuotientMap
        cylinderDiagonalQuotientMap_isLocalDiffeomorph =
          Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) :
    Diffeomorph.pullbackMetricCross (S.base.metric 0) d = cylinderDiagonalQuotientMetric := by
  apply localPullMetric_injective_of_surjective cylinderDiagonalQuotientMap
    cylinderDiagonalQuotientMap_isLocalDiffeomorph cylinderDiagonalQuotientMap_surjective
  rw [hmetric 0 le_rfl, scalarOneShrinkingCylinderMetric_zero_eq_roundShrinker,
    localPullMetric_cylinderDiagonalQuotientMetric]

theorem scalar_eq_one_of_diagonal_shrinking_model
    (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) ancientTimeInterval)
    (d : Geometry.CylinderDiagonalQuotient ≃ₘ⟮Neck.CylinderModel, Topology.Manifold.ThreeSpaceModel⟯ M)
    (hmetric : ∀ t : ℝ, ∀ ht : t ≤ 0,
      localPullMetric (Diffeomorph.pullbackMetricCross (S.base.metric t) d) cylinderDiagonalQuotientMap
        cylinderDiagonalQuotientMap_isLocalDiffeomorph =
          Metric.Cylinder.scalarOneShrinkingCylinderMetric t (ht.trans_lt (by norm_num))) (x : M) :
    S.scalar 0 x = 1 := by
  obtain ⟨z, rfl⟩ := d.surjective x
  obtain ⟨p, rfl⟩ := cylinderDiagonalQuotientMap_surjective z
  let j : Neck.Cylinder → M := (d ∘ cylinderDiagonalQuotientMap) ∘ Metric.Cylinder.cylinderLineTranslation 0
  let hj := isLocalDiffeomorph_comp
    (isLocalDiffeomorph_comp d.isLocalDiffeomorph cylinderDiagonalQuotientMap_isLocalDiffeomorph)
    (Metric.Cylinder.cylinderLineTranslation 0).isLocalDiffeomorph
  have hlocal : localPullMetric (S.base.metric 0) j hj = Metric.Cylinder.scalarOneShrinkingCylinderMetric 0 (by norm_num) :=
    Neck.localPullMetric_diagonal_projection_translate (S.base.metric 0) d 0 0 _ (hmetric 0 le_rfl)
  have hh := metricScalarAt_localPull (S.base.metric 0) j hj p
  rw [hlocal, Metric.Cylinder.scalarOneShrinkingCylinderMetric_zero, DifferentialGeometry.Geometry.Metric.Cylinder.doubleSphereCylinderMetric_scalar] at hh
  change metricScalarAt (S.base.metric 0) (d (cylinderDiagonalQuotientMap p)) = 1
  simpa only [j, Function.comp_apply, Metric.Cylinder.cylinderLineTranslation_apply, add_zero, Prod.mk.eta] using hh.symm

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end
