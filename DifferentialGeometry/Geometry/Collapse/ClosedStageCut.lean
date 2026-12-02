module

public import DifferentialGeometry.Geometry.Collapse.CircleStageProjection
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsB
public import DifferentialGeometry.Geometry.Fibration.StageChainCutChoice
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChain.CutCore
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainSmoothBases
public import DifferentialGeometry.Geometry.Fibration.StageChainSmoothBasesEuclid
public import DifferentialGeometry.Geometry.Collapse.ClosedCutChoiceGeometry
public import DifferentialGeometry.Geometry.Collapse.EdgeStageGeometry
public import DifferentialGeometry.Geometry.Collapse.EdgeStageProjection
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainExports
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainGoodCut
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStage
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStageGlobal
public import DifferentialGeometry.Topology.Connectedness.Components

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

section SlimStage

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz)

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

end SlimStage

def slimBsOpens (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    TopologicalSpace.Opens ↥(S.chain.toChain.finalBase 2) :=
  ⟨Subtype.val ⁻¹' slimRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas,
    (isOpen_slimRatio _).preimage continuous_subtype_val⟩

def circleBsOpens (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    TopologicalSpace.Opens ↥(S.chain.toChain.finalBase 0) :=
  ⟨Subtype.val ⁻¹' circleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas,
    (isOpen_circleRatio _).preimage continuous_subtype_val⟩

def slimι (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    S.slimBsOpens → S.blockSpace :=
  fun b => ((b : ↥(S.chain.toChain.finalBase 2)) : S.blockSpace)

def circleι (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    S.circleBsOpens → S.blockSpace :=
  fun b => ((b : ↥(S.chain.toChain.finalBase 0)) : S.blockSpace)

theorem slimι_isEmbedding (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    Topology.IsEmbedding S.slimι :=
  Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal

theorem circleι_isEmbedding (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    Topology.IsEmbedding S.circleι :=
  Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal

theorem range_slimι (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    range S.slimι = S.chain.slimBs := by
  ext w
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b.1.2, b.2⟩
  · rintro ⟨hW, hR⟩
    exact ⟨⟨⟨w, hW⟩, hR⟩, rfl⟩

theorem range_circleι (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    range S.circleι =
      circleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas ∩
      S.chain.toChain.finalBase 0 := by
  ext w
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨b.2, b.1.2⟩
  · rintro ⟨hR, hW⟩
    exact ⟨⟨⟨w, hW⟩, hR⟩, rfl⟩

def slimStage (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (A : SmoothStageBases S) :
    SlimSubmersion W :=
  { (S.slimStageProj A).restrictStage S.slimBsOpens with
    C₃ := S.slimι ⁻¹' S.chain.slimC3
    slabImage := S.slimι ⁻¹' S.chain.toChain.slimSlabImage
    facePoints := S.slimι ⁻¹' S.chain.slimFacePoints }

def circleStage (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (A : SmoothStageBases S) :
    SmoothSubmersion W 2 :=
  (S.circleStageProjection A).restrictStage S.circleBsOpens

theorem slimStage_ident (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (A : SmoothStageBases S) :
    StageIdent M.ψ.toEquiv (S.slimStage A).toSmoothSubmersion S.chain.slimMap
      S.slimι := by
  refine stageIdent_restrict (S.slimStageProj_ident A) S.slimBsOpens ?_
  rintro p ⟨b, hb, hbp⟩
  have hp : S.chain.slimMap p ∈ S.chain.slimBs := by
    rw [← hbp]
    exact ⟨b.2, hb⟩
  obtain ⟨i, hY, -⟩ := S.chain.slim_chart_local hp
  exact ⟨i, hY⟩

theorem edgeStage_ident (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (A : SmoothStageBases S) :
    StageIdentU M.ψ.toEquiv (S.edgeStageProjection A).toSmoothSubmersion
      (S.chain.toStageChainWithPlanes.cutQ 1)
      (fun b : ↥(S.chain.toChain.finalBase 1) => (b : S.blockSpace))
      (gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 1) where
  emb := Topology.IsEmbedding.subtypeVal
  proj_eq := fun _ => rfl
  parent_eq := rfl

theorem circleStage_identU (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (A : SmoothStageBases S) :
    StageIdentU M.ψ.toEquiv (S.circleStageProjection A) (S.chain.toStageChainWithPlanes.cutQ 0)
      (fun b : ↥(S.chain.toChain.finalBase 0) => (b : S.blockSpace))
      (gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 0) where
  emb := Topology.IsEmbedding.subtypeVal
  proj_eq := fun _ => rfl
  parent_eq := rfl

theorem circleStage_ident (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (A : SmoothStageBases S) (B : ClosedStageBases S)
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (hεr : εr < 1 / 2) :
    StageIdent M.ψ.toEquiv (S.circleStage A) (S.chain.toStageChainWithPlanes.cutQ 0)
      S.circleι := by
  refine stageIdent_restrict (S.circleStage_identU A) S.circleBsOpens ?_
  rintro p ⟨b, hb, hbp⟩
  refine (S.goodCut_circleSource B hT hεr).2 ?_
  change S.chain.toStageChainWithPlanes.cutQ 0 p ∈ (S.goodCut B hT hεr).circleBaseOpen
  rw [(S.goodCut_bases B hT hεr).2.2, ← hbp]
  exact ⟨hb, b.2⟩

section Cut

variable (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
  (hεr : εr < 1 / 2)

theorem goodCut_slim_subset :
    (S.goodCut B hT hεr).K₃.carrier ⊆ range S.slimι ∧
      (S.goodCut B hT hεr).D₃.carrier ⊆ range S.slimι ∧
      S.chain.slimC3 ⊆ range S.slimι ∧
      S.chain.toChain.slimSlabImage ∪ S.chain.slimFacePoints ⊆ range S.slimι := by
  rw [S.range_slimι]
  refine ⟨(S.goodCut B hT hεr).K₃.subset_base, (S.goodCut B hT hεr).D₃.subset_base, ?_,
    ?_⟩
  · rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
    exact hx
  · intro w hw
    obtain ⟨y, -, rfl⟩ := (S.goodCut B hT hεr).K₃_req hw
    exact y.2

def slimBsMap : S.slimBsOpens → S.chain.slimBs :=
  fun b => ⟨S.slimι b, by
    rw [← S.range_slimι]
    exact mem_range_self b⟩

theorem continuous_slimBsMap : Continuous S.slimBsMap :=
  ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

theorem slim_mem_interior {Kc : Set S.blockSpace} {x : S.slimBsOpens}
    (hx : S.slimι x ∈ Subtype.val '' interior (Subtype.val ⁻¹' Kc : Set S.chain.slimBs)) :
    x ∈ interior (S.slimι ⁻¹' Kc) := by
  obtain ⟨y, hy, hyx⟩ := hx
  have hex : S.slimBsMap x = y := Subtype.ext hyx.symm
  have h1 : x ∈ S.slimBsMap ⁻¹' interior (Subtype.val ⁻¹' Kc : Set S.chain.slimBs) := by
    rw [mem_preimage, hex]
    exact hy
  exact preimage_interior_subset_interior_preimage S.continuous_slimBsMap h1

theorem cut_K₃_req :
    S.slimι ⁻¹' S.chain.toChain.slimSlabImage ∪
        S.slimι ⁻¹' S.chain.slimFacePoints ⊆
      interior (S.slimι ⁻¹' (S.goodCut B hT hεr).K₃.carrier) := by
  intro x hx
  rw [← preimage_union] at hx
  exact S.slim_mem_interior ((S.goodCut B hT hεr).K₃_req hx)

theorem cut_K₃_faces :
    Disjoint (frontier (S.slimι ⁻¹' (S.goodCut B hT hεr).K₃.carrier))
      (S.slimι ⁻¹' S.chain.slimFacePoints) := by
  rw [Set.disjoint_left]
  intro x hxf hxF
  have hcl : IsClosed (S.slimι ⁻¹' (S.goodCut B hT hεr).K₃.carrier) :=
    (S.goodCut B hT hεr).K₃.isCompact_carrier.isClosed.preimage
      S.slimι_isEmbedding.continuous
  have hxK : x ∈ S.slimι ⁻¹' (S.goodCut B hT hεr).K₃.carrier :=
    hcl.closure_subset (frontier_subset_closure hxf)
  have hint : S.slimι x ∈ Subtype.val '' interior (Subtype.val ⁻¹'
      (S.goodCut B hT hεr).K₃.carrier : Set S.chain.slimBs) := by
    by_contra hn
    exact Set.disjoint_left.mp (S.goodCut B hT hεr).K₃_faces ⟨hxK, hn⟩ hxF
  exact hxf.2 (S.slim_mem_interior hint)

theorem cut_edgeBaseOpen_empty
    (h : (Subtype.val ⁻¹' (S.goodCut B hT hεr).C₂ : Set ↥(S.chain.toChain.finalBase 1)) =
      ∅) : (S.goodCut B hT hεr).edgeBaseOpens = ⊥ := by
  have hC : (S.goodCut B hT hεr).C₂ = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun w hw => ?_
    have hwW : w ∈ S.chain.toChain.finalBase 1 :=
      (S.chain.toStageChainWithPlanes.cutC2_subset _ hw).1
    have hmem : (⟨w, hwW⟩ : ↥(S.chain.toChain.finalBase 1)) ∈
        (Subtype.val ⁻¹' (S.goodCut B hT hεr).C₂ : Set ↥(S.chain.toChain.finalBase 1)) :=
      hw
    rw [h] at hmem
    exact hmem
  have hE := (S.goodCut B hT hεr).edgeBaseOpen_empty hC
  apply TopologicalSpace.Opens.ext
  ext w
  change w.1 ∈ (S.goodCut B hT hεr).edgeBaseOpen ↔ w ∈ (∅ : Set _)
  rw [hE]
  exact ⟨fun hw => absurd hw (notMem_empty _), fun hw => absurd hw (notMem_empty _)⟩

def cutAt (A : SmoothStageBases S) (Zr : ZeroDomains W) :
    CutChoice (assembleStages M Zr (S.slimStage A) (S.edgeStageProjection A)
      (S.circleStage A)) where
  K₃ := S.slimι ⁻¹' (S.goodCut B hT hεr).K₃.carrier
  D₃ := S.slimι ⁻¹' (S.goodCut B hT hεr).D₃.carrier
  C₂ := (Subtype.val ⁻¹' (S.goodCut B hT hεr).C₂ : Set ↥(S.chain.toChain.finalBase 1))
  C₁ := S.circleι ⁻¹' (S.goodCut B hT hεr).C₁
  edgeBaseOpen := (S.goodCut B hT hεr).edgeBaseOpens
  circleBaseOpen := ⊤
  K₃_compact := (S.slimι_isEmbedding.isInducing.isCompact_preimage_iff
    (S.goodCut_slim_subset B hT hεr).1).2 (S.goodCut B hT hεr).K₃.isCompact_carrier
  D₃_compact := (S.slimι_isEmbedding.isInducing.isCompact_preimage_iff
    (S.goodCut_slim_subset B hT hεr).2.1).2 (S.goodCut B hT hεr).D₃.isCompact_carrier
  D₃_eq := by
    change S.slimι ⁻¹' (S.goodCut B hT hεr).D₃.carrier =
      S.slimι ⁻¹' (S.goodCut B hT hεr).K₃.carrier ∩
        S.slimι ⁻¹' S.chain.slimC3
    rw [(S.goodCut B hT hεr).D₃_eq, preimage_inter]
  K₃_req := S.cut_K₃_req B hT hεr
  K₃_faces := S.cut_K₃_faces B hT hεr
  C₂_sub := fun _ hw => (S.goodCut B hT hεr).edgeBaseOpen_sub hw
  C₁_sub := fun _ _ => trivial
  edgeBaseOpen_empty := S.cut_edgeBaseOpen_empty B hT hεr

theorem cut_C₂_image :
    Subtype.val '' (Subtype.val ⁻¹' (S.goodCut B hT hεr).C₂ :
      Set ↥(S.chain.toChain.finalBase 1)) = (S.goodCut B hT hεr).C₂ := by
  rw [Subtype.image_preimage_coe]
  exact inter_eq_right.mpr fun w hw => (S.chain.toStageChainWithPlanes.cutC2_subset _ hw).1

theorem cut_C₁_subset : (S.goodCut B hT hεr).C₁ ⊆ range S.circleι := by
  rw [S.range_circleι, ← (S.goodCut_bases B hT hεr).2.2]
  exact (S.goodCut B hT hεr).circleBaseOpen_sub

theorem cut_circleOpen :
    S.circleι '' ((⊤ : TopologicalSpace.Opens S.circleBsOpens) : Set _) =
      (S.goodCut B hT hεr).circleBaseOpen := by
  rw [TopologicalSpace.Opens.coe_top, image_univ, S.range_circleι,
    (S.goodCut_bases B hT hεr).2.2]

theorem cut_D₃_image :
    S.slimι '' (S.slimι ⁻¹' (S.goodCut B hT hεr).D₃.carrier) =
      (S.goodCut B hT hεr).D₃.carrier :=
  image_preimage_eq_of_subset (S.goodCut_slim_subset B hT hεr).2.1

def closedStagesAt (A : SmoothStageBases S) (zero : ZeroDomainExit S) :
    ClosedStageGeometry (S.goodCut B hT hεr) zero where
  slim := S.slimStage A
  edge := S.edgeStageProjection A
  circle := S.circleStage A
  ιslim := S.slimι
  ιedge := fun b : ↥(S.chain.toChain.finalBase 1) => (b : S.blockSpace)
  ιcircle := S.circleι
  slim_ident := S.slimStage_ident A
  edge_ident := S.edgeStage_ident A
  circle_ident := S.circleStage_ident A B hT hεr
  slim_C₃ := image_preimage_eq_of_subset (S.goodCut_slim_subset B hT hεr).2.2.1
  slim_slab := image_preimage_eq_of_subset
    (subset_union_left.trans (S.goodCut_slim_subset B hT hεr).2.2.2)
  slim_faces := image_preimage_eq_of_subset
    (subset_union_right.trans (S.goodCut_slim_subset B hT hεr).2.2.2)
  edge_height := fun _ => rfl
  edge_level := rfl
  cut := S.cutAt B hT hεr A zero.rows
  cut_K₃ := image_preimage_eq_of_subset (S.goodCut_slim_subset B hT hεr).1
  cut_D₃ := S.cut_D₃_image B hT hεr
  cut_C₂ := S.cut_C₂_image B hT hεr
  cut_C₁ := image_preimage_eq_of_subset (S.cut_C₁_subset B hT hεr)
  cut_edgeOpen := (S.goodCut B hT hεr).edgeBaseOpens_val
  cut_circleOpen := S.cut_circleOpen B hT hεr
  comp := (actualComponentEquiv S.slimι S.slimι_isEmbedding
      (S.slimι ⁻¹' (S.goodCut B hT hεr).D₃.carrier)).trans
    (actualComponentEquivOfEq (S.cut_D₃_image B hT hεr))
  comp_eq := fun c => (actualComponentEquivOfEq_val (S.cut_D₃_image B hT hεr)
    (actualComponentEquiv S.slimι S.slimι_isEmbedding _ c)).symm

theorem closedStagesAt_A (A : SmoothStageBases S) (zero : ZeroDomainExit S) :
    (S.closedStagesAt B hT hεr A zero).A =
      assembleStages M zero.rows (S.slimStage A) (S.edgeStageProjection A) (S.circleStage A) :=
  rfl

end Cut

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
