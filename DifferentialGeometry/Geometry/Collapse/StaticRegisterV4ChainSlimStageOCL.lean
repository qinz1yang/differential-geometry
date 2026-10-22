import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainEdgeStage74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39StageRestrictOCL

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace ClosedChainEZRowsSource_RGC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{0}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
  (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz)

abbrev slimDomain_OCL : Set M.X :=
  gafStageDomain5_BAS S.F.family.toLocalChartPacketsC14.toLocalChartPackets 2

def slimParent_OCL : TopologicalSpace.Opens W.Carrier :=
  ⟨M.ψ '' S.slimDomain_OCL,
    M.ψ.toHomeomorph.isOpenMap _ (isOpen_gafStageDomain5_R74 _ 2)⟩

theorem mem_slimParent_OCL {S : ClosedChainEZRowsSource_RGC K R M δ εr Λz} {x : W.Carrier} :
    x ∈ S.slimParent_OCL ↔ M.ψ.symm x ∈ S.slimDomain_OCL := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rwa [M.ψ.symm_apply_apply]
  · intro h
    exact ⟨M.ψ.symm x, h, M.ψ.apply_symm_apply x⟩

theorem slimParent_interior_OCL : (S.slimParent_OCL : Set W.Carrier) ⊆ W.interior := by
  have : BoundarylessManifold W.model W.Carrier :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty M.boundary_empty_R74
  intro x _
  exact BoundarylessManifold.isInteriorPoint

def slimProj_OCL (A : SmoothStageBases74 S) :
    C(S.slimParent_OCL, ↥(S.chain.toChain.finalBase_BAS 2)) where
  toFun x := ⟨S.stageProjW_R74 2 x.1,
    A.proj.mapsTo_final 2 ((mem_slimParent_OCL (S := S)).1 x.2)⟩
  continuous_toFun :=
    ((S.stageProjW_smooth_R74 2).continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem slimProj_val_OCL (A : SmoothStageBases74 S) (x : S.slimParent_OCL) :
    ((S.slimProj_OCL A x : ↥(S.chain.toChain.finalBase_BAS 2)) : S.blockSpace_R74) =
      S.stageProjW_R74 2 x.1 :=
  rfl

theorem slimProj_smooth_OCL (A : SmoothStageBases74 S) :
    letI := A.slimChartedSpace1
    ContMDiff W.model (𝓡 1) ∞ (S.slimProj_OCL A) := by
  let _ := A.slimChartedSpace1
  have := A.slim_isManifold1.1
  refine contMDiff_into_linear_R74 (W := S.chain.toChain.finalBase_BAS 2) ?_
    (S.slimProj_OCL A).continuous ?_
  · exact linearChartedSpace_R74_hlin _ _ _ _ _ _ _ _ _ _
  · exact (S.stageProjW_smooth_R74 2).comp contMDiff_subtype_val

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
  exact hne ((mfderiv_comp_subtype_val_R74 (I := I) U
    (f := f) (g := g) hgf x hf).symm.trans hz)

theorem slimProj_submersion_OCL (A : SmoothStageBases74 S) :
    letI := A.slimChartedSpace1
    ∀ x : S.slimParent_OCL, Surjective (mfderiv W.model (𝓡 1) (S.slimProj_OCL A) x) := by
  let _ := A.slimChartedSpace1
  have hman := A.slim_isManifold1.1
  rintro ⟨y, hy⟩
  refine surjective_mfderiv_of_val_ne_zero_R74 (H := S.blockSpace_R74)
    (W := S.chain.toChain.finalBase_BAS 2)
    A.slim_isManifold1.2.1 (by simp) (S.slimProj_smooth_OCL A) ⟨y, hy⟩ ?_
  have hπ := ((S.stageProjW_smooth_R74 2) y).mdifferentiableAt (by simp)
  refine mfderiv_restrict_ne_zero_OCL W.model S.slimParent_OCL (S.stageProjW_R74 2)
    (fun z : S.slimParent_OCL => ((S.slimProj_OCL A z : ↥(S.chain.toChain.finalBase_BAS 2)) :
      S.blockSpace_R74)) (fun _ => rfl) ⟨y, hy⟩ hπ ?_
  intro hzero
  have hy' := hy
  obtain ⟨p, hp, hpx⟩ := hy'
  obtain ⟨j, hjb, hjc⟩ := hp
  obtain ⟨-, hsub⟩ := A.proj.slim_submersion j hjb hjc
  subst hpx
  have hns := not_surjective_mfderiv_of_zero_R74 (ψ := (M.ψ : M.X → W.Carrier))
    (pr := S.stageProjW_R74 2)
    ((S.F.ρ j.1)⁻¹ • axisCoordCLM_BAS.comp (gafSlimVector _ _ j)) p
    (f := fun q => ((S.F.ρ j.1)⁻¹ • axisCoordCLM_BAS.comp (gafSlimVector _ _ j))
      (S.chain.toGaf02ChainE.cutQ_R74 2 q))
    (fun q => congrArg _ (S.stageProjW_apply_R74 2 q).symm) (M.ψ.mdifferentiable (by simp) p)
    hπ hzero
  exact hns hsub

def slimStageProj_OCL (A : SmoothStageBases74 S) : StageProj74 W 1 where
  Base := ↥(S.chain.toChain.finalBase_BAS 2)
  baseCharts := A.slimChartedSpace1
  baseSmooth := A.slim_isManifold1.1
  parent := S.slimParent_OCL
  parent_interior := S.slimParent_interior_OCL
  proj := S.slimProj_OCL A
  proj_smooth := S.slimProj_smooth_OCL A
  proj_submersion := S.slimProj_submersion_OCL A

theorem slimStageProj_ident_OCL (A : SmoothStageBases74 S) :
    StageIdentU_LND74 M.ψ.toEquiv (S.slimStageProj_OCL A) S.chain.slimMap_ZSP35
      (fun b : ↥(S.chain.toChain.finalBase_BAS 2) => (b : S.blockSpace_R74)) S.slimDomain_OCL where
  emb := Topology.IsEmbedding.subtypeVal
  proj_eq := fun x => by
    change S.stageProjW_R74 2 x.1 = S.chain.slimMap_ZSP35 (M.ψ.symm x.1)
    rfl
  parent_eq := rfl

end ClosedChainEZRowsSource_RGC

end DifferentialGeometry.Geometry.Collapse
