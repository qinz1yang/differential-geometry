module

public import DifferentialGeometry.Topology.ThreeManifold.SphericalRegionExterior
public import DifferentialGeometry.Topology.Manifold.OpenSubmanifold
public import DifferentialGeometry.Topology.Manifold.InteriorChart
public import DifferentialGeometry.Topology.SphereSeparation.HalfSpaceClosure

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology.SphereSeparation

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem openSubtype_isInteriorPoint {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {s : Set N} (hs : IsOpen s) (p : s) :
    letI := DifferentialGeometry.Topology.Manifold.openSubtypeChartedSpace (n := 3) hs
    (𝓡∂ 3).IsInteriorPoint p := by
  let _ := DifferentialGeometry.Topology.Manifold.openSubtypeChartedSpace (n := 3) hs
  rw [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace]
  change 0 < (extChartAt (𝓡∂ 3) p p) 0
  rw [extChartAt_coe]
  change 0 < ((DifferentialGeometry.Topology.Manifold.openSubtypeChart (n := 3) hs p) p).val 0
  rw [DifferentialGeometry.Topology.Manifold.openSubtypeChart, OpenPartialHomeomorph.trans_apply]
  change 0 < Real.exp (((chartAt (EuclideanSpace ℝ (Fin 3)) p.1) p.1) 0)
  exact Real.exp_pos _

private theorem openSubtype_boundary_eq_empty {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    {s : Set N} (hs : IsOpen s) :
    letI := DifferentialGeometry.Topology.Manifold.openSubtypeChartedSpace (n := 3) hs
    (𝓡∂ 3).boundary s = ∅ := by
  let _ := DifferentialGeometry.Topology.Manifold.openSubtypeChartedSpace (n := 3) hs
  rw [← ModelWithCorners.compl_interior]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  exact hp (openSubtype_isInteriorPoint hs p)

private theorem openSubtype_inclusion_isSmoothEmbedding {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) ∞ N]
    {s : Set N} (hs : IsOpen s) :
    letI := DifferentialGeometry.Topology.Manifold.openSubtypeChartedSpace (n := 3) hs
    letI := DifferentialGeometry.Topology.Manifold.isManifold_openSubtype (n := 3) hs
    IsSmoothEmbedding (𝓡∂ 3) (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3))) ∞
      (Subtype.val : s → N) := by
  let _ := DifferentialGeometry.Topology.Manifold.openSubtypeChartedSpace (n := 3) hs
  let _ := DifferentialGeometry.Topology.Manifold.isManifold_openSubtype (n := 3) hs
  refine ⟨?_, Topology.IsEmbedding.subtypeVal⟩
  apply Manifold.IsImmersionOfComplement.isImmersion (F := PUnit.{1})
  intro p
  let a := chartAt (EuclideanSpace ℝ (Fin 3)) p.1
  let dom := DifferentialGeometry.Topology.Manifold.openSubtypeChart (n := 3) hs p
  let cod := a.trans InteriorHalfSpace.ambientChart
  apply Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    continuous_subtype_val.continuousAt
    (ContinuousLinearEquiv.prodUnique ℝ (EuclideanSpace ℝ (Fin 3)) PUnit.{1})
    dom cod
  · exact DifferentialGeometry.Topology.Manifold.openSubtypeChart_mem_source hs p
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_chart_source (EuclideanSpace ℝ (Fin 3)) p.1, Set.mem_univ _⟩
  · exact IsManifold.chart_mem_maximalAtlas p
  · apply InteriorHalfSpace.trans_mem_maximalAtlas
    · exact IsManifold.chart_mem_maximalAtlas p.1
    · exact InteriorHalfSpace.ambientChart_mem_contDiffGroupoid
  · intro z hz
    rw [dom.extend_target_eq_image_source] at hz
    rcases hz with ⟨y, hy, rfl⟩
    have hy' : (dom.extend (𝓡∂ 3)).symm ((dom.extend (𝓡∂ 3)) y) = y :=
      (dom.extend (𝓡∂ 3)).left_inv (by simpa using hy)
    rw [Function.comp_apply, Function.comp_apply, hy']
    change (a.trans InteriorHalfSpace.ambientChart) y.1 =
      ((𝓡∂ 3)
        (((a.subtypeRestr (s := ⟨s, hs⟩) ⟨p⟩).trans
          DifferentialGeometry.Topology.Manifold.interiorHalfSpaceChart) y))
    rw [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.trans_apply]
    rfl

theorem exists_smoothSphericalRegion_of_isOpen_isCompact_isConnected
    {P : OrientedThreeStage.{u}} {R : Set P.Carrier}
    (hRopen : IsOpen R) (hRcompact : IsCompact R) (hRconn : IsConnected R) :
    ∃ S : SmoothSphericalRegion P,
      S.region = R ∧ IsEmpty S.Boundary ∧ S.interiorImage = R := by
  let _ : ChartedSpace (EuclideanHalfSpace 3) R :=
    DifferentialGeometry.Topology.Manifold.openSubtypeChartedSpace (n := 3) hRopen
  let _ : IsManifold (𝓡∂ 3) ∞ R :=
    DifferentialGeometry.Topology.Manifold.isManifold_openSubtype (n := 3) hRopen
  have hRinduced : IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞
      (Subtype.val : R → P.Carrier) := openSubtype_inclusion_isSmoothEmbedding hRopen
  have hRboundary : (𝓡∂ 3).boundary R = ∅ := openSubtype_boundary_eq_empty hRopen
  have hRinterior : (𝓡∂ 3).interior R = (univ : Set R) := by
    have h := ModelWithCorners.interior_union_boundary_eq_univ (I := 𝓡∂ 3) (M := R)
    simpa only [hRboundary, union_empty] using h
  have hRimage : (Subtype.val : R → P.Carrier) '' (𝓡∂ 3).interior R = R := by
    rw [hRinterior, image_univ, Subtype.range_coe]
  let S : SmoothSphericalRegion P :=
    { region := R
      compact := hRcompact
      connected := hRconn
      induced := hRinduced
      interior_connected := hRimage.symm ▸ hRconn
      Boundary := Empty
      sphere := fun b => isEmptyElim b
      sphere_smooth := fun b => isEmptyElim b
      sphere_disjoint := fun b => isEmptyElim b
      boundary_eq := by simp only [hRboundary, iUnion_of_empty] }
  exact ⟨S, rfl, inferInstance, hRimage⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
