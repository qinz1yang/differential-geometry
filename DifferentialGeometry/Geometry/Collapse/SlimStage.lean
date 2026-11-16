module

public import DifferentialGeometry.Geometry.Collapse.EdgeStageGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStage

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
  (S : ClosedChainOrientedRowsSource K R M δ εr Λz)

abbrev slimDomain : Set M.X :=
  gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 2

def slimParent : TopologicalSpace.Opens W.Carrier :=
  ⟨M.ψ '' S.slimDomain,
    M.ψ.toHomeomorph.isOpenMap _ (isOpen_gafStageDomain5 _ 2)⟩

theorem mem_slimParent {S : ClosedChainOrientedRowsSource K R M δ εr Λz} {x : W.Carrier} :
    x ∈ S.slimParent ↔ M.ψ.symm x ∈ S.slimDomain := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rwa [M.ψ.symm_apply_apply]
  · intro h
    exact ⟨M.ψ.symm x, h, M.ψ.apply_symm_apply x⟩

theorem slimParent_interior : (S.slimParent : Set W.Carrier) ⊆ W.interior := by
  have : BoundarylessManifold W.model W.Carrier :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty M.boundary_empty
  intro x _
  exact BoundarylessManifold.isInteriorPoint

def slimProj (A : SmoothStageBases S) :
    C(S.slimParent, ↥(S.chain.toChain.finalBase 2)) where
  toFun x := ⟨S.stageProjW 2 x.1,
    A.proj.mapsTo_base 2 ((mem_slimParent (S := S)).1 x.2)⟩
  continuous_toFun :=
    ((S.stageProjW_smooth 2).continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem slimProj_val (A : SmoothStageBases S) (x : S.slimParent) :
    ((S.slimProj A x : ↥(S.chain.toChain.finalBase 2)) : S.blockSpace) =
      S.stageProjW 2 x.1 :=
  rfl

theorem slimProj_smooth (A : SmoothStageBases S) :
    letI := A.slimChartedSpace1
    ContMDiff W.model (𝓡 1) ∞ (S.slimProj A) := by
  let _ := A.slimChartedSpace1
  have := A.slim_isManifold1.1
  refine contMDiff_into_linear (W := S.chain.toChain.finalBase 2) ?_
    (S.slimProj A).continuous ?_
  · exact linearChartedSpace_chartAt_eq_continuousLinearMap _ _ _ _ _ _ _ _ _ _
  · exact (S.stageProjW_smooth 2).comp contMDiff_subtype_val

private theorem mfderiv_restrict_ne_zero_OCL
    {EN HN Mf V : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] (I : ModelWithCorners ℝ EN HN)
    [TopologicalSpace Mf] [ChartedSpace HN Mf]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (U : TopologicalSpace.Opens Mf) (f : Mf → V) (g : U → V)
    (hgf : ∀ z : U, g z = f z.1) (x : U)
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f x.1)
    (hne : mfderiv I 𝓘(ℝ, V) f x.1 ≠ 0) :
    mfderiv I 𝓘(ℝ, V) g x ≠ 0 := by
  intro hz
  exact hne ((mfderiv_comp_subtype_val (I := I) U
    (f := f) (g := g) hgf x hf).symm.trans hz)

theorem slimProj_submersion (A : SmoothStageBases S) :
    letI := A.slimChartedSpace1
    ∀ x : S.slimParent, Surjective (mfderiv W.model (𝓡 1) (S.slimProj A) x) := by
  let _ := A.slimChartedSpace1
  have hman := A.slim_isManifold1.1
  rintro ⟨y, hy⟩
  refine surjective_mfderiv_of_val_ne_zero (H := S.blockSpace)
    (W := S.chain.toChain.finalBase 2)
    A.slim_isManifold1.2.1 (by simp) (S.slimProj_smooth A) ⟨y, hy⟩ ?_
  have hπ := ((S.stageProjW_smooth 2) y).mdifferentiableAt (by simp)
  refine mfderiv_restrict_ne_zero_OCL W.model S.slimParent (S.stageProjW 2)
    (fun z : S.slimParent => ((S.slimProj A z : ↥(S.chain.toChain.finalBase 2)) :
      S.blockSpace)) (fun _ => rfl) ⟨y, hy⟩ hπ ?_
  intro hzero
  have hy' := hy
  obtain ⟨p, hp, hpx⟩ := hy'
  obtain ⟨j, hjb, hjc⟩ := hp
  obtain ⟨-, hsub⟩ := A.proj.slim_submersion j hjb hjc
  subst hpx
  have hns := not_surjective_mfderiv_of_zero (ψ := (M.ψ : M.X → W.Carrier))
    (pr := S.stageProjW 2)
    ((S.F.ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector _ _ j)) p
    (f := fun q => ((S.F.ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector _ _ j))
      (S.chain.toStageChainWithPlanes.cutQ 2 q))
    (fun q => congrArg _ (S.stageProjW_apply 2 q).symm) (M.ψ.mdifferentiable (by simp) p)
    hπ hzero
  exact hns hsub

def slimStageProj (A : SmoothStageBases S) : SmoothSubmersion W 1 where
  Base := ↥(S.chain.toChain.finalBase 2)
  baseCharts := A.slimChartedSpace1
  baseSmooth := A.slim_isManifold1.1
  parent := S.slimParent
  parent_interior := S.slimParent_interior
  proj := S.slimProj A
  proj_smooth := S.slimProj_smooth A
  proj_submersion := S.slimProj_submersion A

theorem slimStageProj_ident (A : SmoothStageBases S) :
    StageIdentU M.ψ.toEquiv (S.slimStageProj A) S.chain.slimMap
      (fun b : ↥(S.chain.toChain.finalBase 2) => (b : S.blockSpace)) S.slimDomain where
  emb := Topology.IsEmbedding.subtypeVal
  proj_eq := fun x => by
    change S.stageProjW 2 x.1 = S.chain.slimMap (M.ψ.symm x.1)
    rfl
  parent_eq := rfl

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
