module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspBaseEquation
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLandingExitsOfBufferedDecomposition
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageRimBase

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

attribute [local instance] DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc
  DifferentialGeometry.Topology.Handle.closedCellIsManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

theorem contMDiffAt_invFun_comp {𝕜 : Type*} [RCLike 𝕜] {EM EY EZ : Type*}
    [NormedAddCommGroup EM] [NormedSpace 𝕜 EM] [NormedAddCommGroup EY] [NormedSpace 𝕜 EY]
    [NormedAddCommGroup EZ] [NormedSpace 𝕜 EZ] {HM HY HZ : Type*} [TopologicalSpace HM]
    [TopologicalSpace HY] [TopologicalSpace HZ] {I : ModelWithCorners 𝕜 EM HM}
    {J : ModelWithCorners 𝕜 EY HY} {J' : ModelWithCorners 𝕜 EZ HZ} {M Y Z : Type*}
    [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace Y] [ChartedSpace HY Y]
    [TopologicalSpace Z] [ChartedSpace HZ Z] [Nonempty Y] {σ : Y → Z}
    (hσ : IsSmoothEmbedding J J' ∞ σ) {f : M → Z} {x₀ : M} (hf : ContMDiffAt I J' ∞ f x₀)
    (hev : ∀ᶠ x in 𝓝 x₀, f x ∈ range σ) :
    ContMDiffAt I J ∞ (fun x => Function.invFun σ (f x)) x₀ := by
  have heq : (σ ∘ fun x => Function.invFun σ (f x)) =ᶠ[𝓝 x₀] f := by
    filter_upwards [hev] with x hx
    exact Function.invFun_eq hx
  have hcont : ContinuousAt (fun x => Function.invFun σ (f x)) x₀ := by
    rw [hσ.isEmbedding.isInducing.continuousAt_iff]
    exact hf.continuousAt.congr_of_eventuallyEq heq
  exact (ContMDiffAt.iff_comp_isImmersionAt (hσ.isImmersion.isImmersionAt _)).2
    ⟨hcont, hf.congr_of_eventuallyEq heq⟩

theorem isSmoothEmbedding_of_fderiv_inj {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {σ : E → F} (hs : ContDiff ℝ ∞ σ) (he : IsEmbedding σ)
    (hi : ∀ x, Injective (fderiv ℝ σ x)) : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ σ :=
  ⟨DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv (by simp)
    hs.contMDiff (fun x => by
      have : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) σ x =
          (NormedSpace.fromTangentSpace (σ x)).symm.toContinuousLinearMap ∘L
            (fderiv ℝ σ x) ∘L (NormedSpace.fromTangentSpace x).toContinuousLinearMap :=
        mfderiv_eq_fderiv
      rw [this]
      exact (NormedSpace.fromTangentSpace (σ x)).symm.injective.comp
        ((hi x).comp (NormedSpace.fromTangentSpace x).injective)), he⟩

section RimSmooth

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
  {dec : BoundaryDecompositionSourceBufferedFive C.toChain} {zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec}
  (P : BoundaryStageGeometryOfBufferedDecomposition zc)

include C in
theorem edge_parent {y : W.Carrier}
    (hy : C.toChain.stageMap 1 y ∈ P.ιedge '' ((P.cut.edgeBaseOpen : Set P.edge.Base)))
    (hT : C.toChain.heightRatio y ≤ 4 * Δ) : y ∈ P.edge.parent := by
  have hS : y ∈ dec.bases.source 1 := by
    rw [dec.bases.edge_source_eq]
    refine ⟨?_, hT⟩
    obtain ⟨c', -, hc'⟩ := hy
    rw [mem_preimage, ← hc']
    exact P.edge_range ⟨c', rfl⟩
  rw [dec.bases.parent.edgeParent_cut] at hS
  rw [← SetLike.mem_coe, P.edge_ident.parent_eq]
  exact hS.1

include C in
theorem circle_parent {y : W.Carrier}
    (hy : C.toChain.stageMap 0 y ∈ range P.ιcircle) : y ∈ P.circle.parent := by
  obtain ⟨b, hb⟩ := hy
  have hS : y ∈ dec.bases.source 0 := by
    rw [dec.bases.circle_source_eq, mem_preimage, ← hb]
    exact P.circle_range ⟨b, rfl⟩
  rw [← SetLike.mem_coe, P.circle_ident.parent_eq]
  exact hS

include C in
theorem base_zero_subset_range : dec.bases.base 0 ⊆ range P.ιcircle := by
  intro z hz
  rw [← dec.bases.image_eq 0] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  have hpar : p ∈ P.circle.parent := by
    rw [← SetLike.mem_coe, P.circle_ident.parent_eq]
    exact hp
  exact ⟨P.circle.proj ⟨p, hpar⟩, P.circle_ident.proj_eq ⟨p, hpar⟩⟩

include C in
theorem edgeRim_set (F : EdgeCutFacts P.stageGeometry P.cut) (c' : P.cut.edgeBaseOpen) :
    (edgeBundleOfCut P.stageGeometry P.cut F).rim c' =
      {y | C.toChain.stageMap 1 y = P.ιedge c'.1 ∧
        C.toChain.heightRatio y = P.stageGeometry.edge.level} := by
  have h := edgeBundle_rim_eq P.cut (Equiv.refl W.Carrier) (C.toChain.stageMap 1)
    P.ιedge C.toChain.heightRatio F (fun x => P.edge_ident.proj_eq x)
    P.edge_ident.emb.injective
    (fun y hy hT => C.edge_parent P hy (by
      have : P.stageGeometry.edge.level = 4 * Δ := P.edge_level
      rw [← this]
      exact hT))
    (fun x => P.edge_height x) c'
  rw [h]
  simp

include C in
theorem circleFibre_set (G : CircleCutFacts P.stageGeometry P.cut)
    (b' : P.cut.circleBaseOpen) :
    (circleBundleOfCut P.stageGeometry P.cut G).fibre b' =
      {y | C.toChain.stageMap 0 y = P.ιcircle b'.1} := by
  have h := circleBundle_fibre_eq P.cut (Equiv.refl W.Carrier) (C.toChain.stageMap 0)
    P.ιcircle G (fun x => P.circle_ident.proj_eq x) P.circle_ident.emb.injective
    (fun y hy => C.circle_parent P hy) b'
  rw [h]
  ext y
  simp

include C in
theorem rimBase_contMDiffOn (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (F : EdgeCutFacts P.stageGeometry P.cut) (G : CircleCutFacts P.stageGeometry P.cut)
    (hιe : ContMDiff (𝓡 1) 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞
      P.ιedge)
    (hιc : IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count)) ∞ P.ιcircle)
    (rimBase : (edgeBundleOfCut P.stageGeometry P.cut F).Base →
      (circleBundleOfCut P.stageGeometry P.cut G).Base)
    (hrim : ∀ c' ∈ (edgeBundleOfCut P.stageGeometry P.cut F).cbase,
      (edgeBundleOfCut P.stageGeometry P.cut F).rim c' =
        (circleBundleOfCut P.stageGeometry P.cut G).fibre (rimBase c')) :
    ContMDiffOn (𝓡 1) (𝓡 2) ∞ rimBase (edgeBundleOfCut P.stageGeometry P.cut F).cbase := by
  let rimSet : Set P.cut.edgeBaseOpen := (edgeBundleOfCut P.stageGeometry P.cut F).cbase
  change ContMDiffOn (𝓡 1) (𝓡 2) ∞
    (rimBase : P.cut.edgeBaseOpen → P.cut.circleBaseOpen) rimSet
  intro c₀ hc₀
  have hlev : P.stageGeometry.edge.level = 4 * Δ := P.edge_level
  have hy₀ : P.ιedge c₀.1 ∈ dec.bases.base 1 := P.edge_range ⟨c₀.1, rfl⟩
  obtain ⟨σ, φ, O, h0, hσs, hσe, hσi, hO, hrσ, hφ, hrange, hf, hT⟩ :=
    dec.fibres.edge_chart _ hy₀
  have hσemb : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count)) ∞ σ := isSmoothEmbedding_of_fderiv_inj hσs hσe hσi
  have : Nonempty P.circle.Base := ⟨(rimBase c₀).1⟩
  let w₁ : ClosedCell 2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hsecS : ∀ x, φ (x, w₁) ∈ dec.bases.source 1 := by
    intro x
    exact (hrange.subset (mem_range_self (x, w₁))).1
  have hsecT : ∀ x, C.toChain.heightRatio (φ (x, w₁)) = 4 * Δ := fun x =>
    (hT x w₁).2 (by simp [w₁])
  have hsec0 : ∀ x, φ (x, w₁) ∈ dec.bases.source 0 := by
    intro x
    have hb : σ x ∈ dec.bases.base 1 :=
      (hrσ.subset (mem_range_self x)).1
    exact (geom.diskRim _ hb (φ (x, w₁)) ⟨hsecS x, hf x w₁⟩ (hsecT x)).1
  let secMap : EuclideanSpace ℝ (Fin 1) →
      BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) :=
    fun x => C.toChain.stageMap 0 (φ (x, w₁))
  have hg : ContMDiff (𝓡 1) 𝓘(ℝ, BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count)) ∞ secMap :=
    (C.contMDiff_stageMap 0).comp
      (hφ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
  let ιV : P.cut.edgeBaseOpen → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) :=
    fun c' => P.ιedge c'.1
  have hιV : ContMDiff (𝓡 1) 𝓘(ℝ, BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count)) ∞ ιV :=
    hιe.comp (contMDiff_subtype_val (I := 𝓡 1) (U := P.cut.edgeBaseOpen))
  have hN : ∀ᶠ c' in 𝓝 c₀, ιV c' ∈ range σ := by
    have h0O : ιV c₀ ∈ O := (hrσ.subset ⟨0, h0⟩).2
    filter_upwards [(hO.preimage hιV.continuous).mem_nhds h0O] with c' hc'
    exact hrσ.symm.subset ⟨P.edge_range ⟨c'.1, rfl⟩, hc'⟩
  let coord : P.cut.edgeBaseOpen → EuclideanSpace ℝ (Fin 1) :=
    fun c' => Function.invFun σ (ιV c')
  have hκ : ContMDiffAt (𝓡 1) (𝓡 1) ∞ coord c₀ :=
    contMDiffAt_invFun_comp hσemb hιV.contMDiffAt hN
  have hĜ : ContMDiffAt (𝓡 1) 𝓘(ℝ, BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count)) ∞
      (fun c' => secMap (coord c')) c₀ :=
    hg.contMDiffAt.comp c₀ hκ
  have hev2 : ∀ᶠ c' in 𝓝 c₀, secMap (coord c') ∈
      range P.ιcircle := by
    filter_upwards with c'
    apply C.base_zero_subset_range P
    exact (dec.bases.image_eq 0).subset ⟨φ (coord c', w₁), hsec0 (coord c'), rfl⟩
  let liftMap : P.cut.edgeBaseOpen → P.circle.Base :=
    fun c' => Function.invFun P.ιcircle (secMap (coord c'))
  have hR : ContMDiffAt (𝓡 1) (𝓡 2) ∞ liftMap c₀ :=
    contMDiffAt_invFun_comp hιc hĜ hev2
  have hagree : ∀ᶠ c' in 𝓝[rimSet] c₀,
      liftMap c' = (rimBase c').1 := by
    filter_upwards [self_mem_nhdsWithin, hN.filter_mono nhdsWithin_le_nhds]
      with c' hc' hr'
    have hs : C.toChain.stageMap 1 (φ (coord c', w₁)) = P.ιedge c'.1 :=
      (hf (coord c') w₁).trans (Function.invFun_eq hr')
    have hsrim : φ (coord c', w₁) ∈
        (edgeBundleOfCut P.stageGeometry P.cut F).rim c' :=
      (C.edgeRim_set P F c').symm.subset ⟨hs, (hsecT _).trans hlev.symm⟩
    have hsfib : φ (coord c', w₁) ∈
        (circleBundleOfCut P.stageGeometry P.cut G).fibre (rimBase c') :=
      (hrim c' hc').subset hsrim
    have hf0 : C.toChain.stageMap 0 (φ (coord c', w₁)) =
        P.ιcircle (rimBase c').1 := (C.circleFibre_set P G (rimBase c')).subset hsfib
    exact (congrArg (Function.invFun P.ιcircle) hf0).trans
      (Function.leftInverse_invFun hιc.isEmbedding.injective _)
  have hR' : ContMDiffWithinAt (𝓡 1) (𝓡 2) ∞ liftMap rimSet c₀ :=
    hR.contMDiffWithinAt
  have hfin : ContMDiffWithinAt (𝓡 1) (𝓡 2) ∞ (fun c' : P.cut.edgeBaseOpen => (rimBase c').1)
      rimSet c₀ :=
    hR'.congr_of_eventuallyEq (hagree.mono fun c' h => h.symm)
      (hagree.self_of_nhdsWithin hc₀).symm
  exact (ContMDiffWithinAt.subtypeVal_comp_iff P.cut.circleBaseOpen rimBase _ c₀).1 hfin

end BoundaryStageChainWithBounds

end RimSmooth

end DifferentialGeometry.Geometry.Collapse
