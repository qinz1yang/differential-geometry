module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientCylinderBranch
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.KLimInstance
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ModelCoverCylinderQuotient

public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} I DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

theorem AncientCylinderBranch.not_compactSpace
    (h : AncientCylinderBranch F) : ¬ CompactSpace F.M := by
  intro hcompact
  let _ : CompactSpace F.M := hcompact
  let _ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨ProjectiveSpace.sphereEquator 0⟩
  rcases h with ⟨C, htrivial | hantipodal | hdiagonal⟩
  · obtain ⟨e, _⟩ := htrivial.1
    have hc := e.toHomeomorph.symm.compactSpace
    exact (not_compactSpace_iff.mpr
      (inferInstance : NoncompactSpace ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) × ℝ))) hc
  · obtain ⟨e, _⟩ := hantipodal.1
    let _ : Nonempty DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient :=
      ⟨DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient.proj (ProjectiveSpace.sphereEquator 0)⟩
    have hc := e.toHomeomorph.symm.compactSpace
    exact (not_compactSpace_iff.mpr
      (inferInstance : NoncompactSpace (DifferentialGeometry.Topology.ProjectiveSpace.SphereAntipodalQuotient × ℝ))) hc
  · obtain ⟨e, _⟩ := hdiagonal.1
    have hc := e.toHomeomorph.symm.compactSpace
    exact (not_compactSpace_iff.mpr
      DifferentialGeometry.Geometry.noncompactSpace_cylinderDiagonalQuotient) hc

theorem ancientKappa_curvatureOperatorPositive_of_compact {kappa : ℝ}
    (hF : IsAncientKappaSolution kappa F) (hdim : Module.finrank ℝ E = 3)
    [CompactSpace F.M] : AncientPositiveCurvatureOperator F := by
  rcases (xor_iff_or_and_not_and _ _).mp
    (ancientKappa_three_dimensional_split_branch F hF hdim) with ⟨hpos | hcylinder, _⟩
  · exact hpos
  · exact (AncientCylinderBranch.not_compactSpace F hcylinder inferInstance).elim

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section x_descaf_design_111_22



set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u uE uH

theorem euclideanFlatFlow_scalarBounded :
    PointedFlowScalarBounded (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) euclideanFlatFlow 0 := by
  intro t _ht x
  have h : euclideanFlatFlow.S.scalar t x = 0 := by
    simp only [euclideanFlatFlow, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.const, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar]
    exact DifferentialGeometry.Geometry.euclideanMetric_scalarCurvature x
  rw [h]
  exact ⟨le_rfl, le_rfl⟩

theorem euclideanFlatFlow_scalarBounded_and_nonnegativeCurvatureOperator :
    PointedFlowScalarBounded (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) euclideanFlatFlow 0 ∧
      ∀ t : ℝ, PointedFlowNonnegativeCurvatureOperator (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) euclideanFlatFlow t :=
  ⟨euclideanFlatFlow_scalarBounded, euclideanFlatFlow_nonnegativeCurvatureOperator⟩

theorem exists_scalarBounded_and_nonnegativeCurvatureOperator_of_isAncientKappaSolution
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    {F : PointedFlowData.{u, uE, uH} (I := I) D} {kappa : ℝ}
    (hF : IsAncientKappaSolution (I := I) kappa F) :
    (∃ C : ℝ, PointedFlowScalarBounded (I := I) F C) ∧
      ∀ t ∈ D.carrier, PointedFlowNonnegativeCurvatureOperator (I := I) F t :=
  ⟨hF.globalScalarBound, hF.nonnegativeCurvatureOperator⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end x_descaf_design_111_22
