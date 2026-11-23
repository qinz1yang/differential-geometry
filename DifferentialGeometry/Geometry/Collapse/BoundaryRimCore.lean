module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCutCover
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLandingExitsOfBufferedDecomposition
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageChainWithBounds
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRimBaseSmooth
public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.FacesLabelsLayer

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

attribute [local instance] interiorCharted interiorManifold

attribute [local instance] DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc
  DifferentialGeometry.Topology.Handle.closedCellIsManifold

private theorem edgeSet_inter_level_eq_vertical_OBD {W : CompactCarrier.{0}} {m : ℕ}
    {Et : BoundaryTori W m} (A : SmoothDecompositionGeometry W Et) (cut : CutChoice A)
    (F : EdgeCutFacts A cut) (ratio : W.Carrier → ℝ) (level : ℝ)
    (hheight : ∀ x : A.edge.parent, A.edge.height x = ratio x)
    (hlevel : A.edge.level = level) :
    cut.edgeSet ∩ {y | ratio y = level} = (edgeBundleOfCut A cut F).vertical := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨⟨h, hc, _⟩, hyT⟩
    refine ⟨⟨y, A.edge.mem_restrictParent_of h (cut.C₂_sub hc)⟩, ⟨hc, ?_⟩, rfl⟩
    change A.edge.height ⟨y, h⟩ = A.edge.level
    exact (hheight ⟨y, h⟩).trans (hyT.trans hlevel.symm)
  · rintro ⟨x, ⟨hc, hh⟩, rfl⟩
    have hxpar : (x : W.Carrier) ∈ A.edge.parent := A.edge.restrictParent_le _ x.2
    have hh' : A.edge.height ⟨x, hxpar⟩ = A.edge.level := hh
    exact ⟨⟨hxpar, hc, hh'.le⟩, (hheight ⟨x, hxpar⟩).symm.trans (hh'.trans hlevel)⟩

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

section RimCore

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
  {dec : BoundaryDecompositionSourceBufferedFive C.toChain} {zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec}
  (P : BoundaryStageGeometryOfBufferedDecomposition zc)

include C in
theorem rim_whole_fibre (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (c : P.cut.edgeBaseOpen) (hc : c.1 ∈ P.cut.C₂) :
    ∃ b : P.cut.circleBaseOpen, {y | C.toChain.stageMap 1 y = P.ιedge c.1 ∧
        C.toChain.heightRatio y = P.stageGeometry.edge.level} =
      C.toChain.stageMap 0 ⁻¹' {P.ιcircle b.1} := by
  have hlev : P.stageGeometry.edge.level = 4 * Δ := P.edge_level
  have hy : P.ιedge c.1 ∈ dec.bases.base 1 := P.edge_range ⟨c.1, rfl⟩
  obtain ⟨σ, φ, O, h0, -, -, -, -, -, -, hrange, hf, hT⟩ := dec.fibres.edge_chart _ hy
  let w₁ : ClosedCell 2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let p : W.Carrier := φ (0, w₁)
  have hpS : p ∈ dec.bases.source 1 :=
    ((congrArg (fun s : Set W.Carrier => p ∈ s) hrange).mp
      (mem_range_self (0, w₁))).1
  have hpf : C.toChain.stageMap 1 p = P.ιedge c.1 := (hf 0 w₁).trans h0
  have hpT : C.toChain.heightRatio p = 4 * Δ :=
    (hT 0 w₁).2 (by simp [w₁])
  have hdr := geom.diskRim _ hy p ⟨hpS, hpf⟩ hpT
  have hp0 : p ∈ dec.bases.source 0 := hdr.1
  have hpar : p ∈ P.circle.parent :=
    (congrArg (fun s : Set W.Carrier => p ∈ s) P.circle_ident.parent_eq).mpr hp0
  let b₀ : P.circle.Base := P.circle.proj ⟨p, hpar⟩
  have hb₀ : P.ιcircle b₀ = C.toChain.stageMap 0 p :=
    P.circle_ident.proj_eq ⟨p, hpar⟩
  have h1 : P.ιedge c.1 ∈ C.toChain.stageMap 1 '' dec.slim.edgePiece :=
    (congrArg (fun s => P.ιedge c.1 ∈ s) P.cut_C₂).mp ⟨c.1, hc, rfl⟩
  have hpe : p ∈ dec.slim.edgePiece :=
    (congrArg (fun s : Set W.Carrier => p ∈ s) dec.edge.saturated).mpr
      ⟨hpS, (show C.toChain.stageMap 1 p ∈ C.toChain.stageMap 1 '' dec.slim.edgePiece from
        hpf.symm ▸ h1)⟩
  have hve : p ∈ dec.slim.verticalFace := ⟨hpe, hpT⟩
  have hrem : p ∈ dec.slim.remainder :=
    ((congrArg (fun s : Set W.Carrier => p ∈ s) geom.pieces.2.2.2.2.1).mpr hve).2
  have hb₀C : b₀ ∈ P.cut.C₁ := by
    have : C.toChain.stageMap 0 p ∈ P.ιcircle '' P.cut.C₁ :=
      (congrArg (fun s => C.toChain.stageMap 0 p ∈ s) P.cut_C₁).mpr ⟨p, hrem, rfl⟩
    obtain ⟨b', hb', hbb'⟩ := this
    have : b' = b₀ := P.circle_ident.emb.injective (hbb'.trans hb₀.symm)
    exact this ▸ hb'
  have hbase0 : C.toChain.stageMap 0 p ∈ dec.bases.base 0 :=
    (congrArg (fun s => C.toChain.stageMap 0 p ∈ s) (dec.bases.image_eq 0)).mp
      ⟨p, hp0, rfl⟩
  refine ⟨⟨b₀, P.cut.C₁_sub hb₀C⟩, ?_⟩
  apply Set.ext
  intro y
  change (C.toChain.stageMap 1 y = P.ιedge c.1 ∧
    C.toChain.heightRatio y = P.stageGeometry.edge.level) ↔
      C.toChain.stageMap 0 y = P.ιcircle b₀
  constructor
  · rintro ⟨hy2, hyT⟩
    have hyT' : C.toChain.heightRatio y = 4 * Δ := hyT.trans hlev
    have hyS : y ∈ dec.bases.source 1 :=
      (congrArg (fun s : Set W.Carrier => y ∈ s) dec.bases.edge_source_eq).mpr
        ⟨(show C.toChain.stageMap 1 y ∈ dec.bases.base 1 from hy2.symm ▸ hy), hyT'.le⟩
    have hyF : y ∈ dec.bases.fibre 0 (C.toChain.stageMap 0 p) :=
      (congrArg (fun s : Set W.Carrier => y ∈ s) hdr.2).mp ⟨⟨hyS, hy2⟩, hyT'⟩
    exact hyF.2.trans hb₀.symm
  · intro hy0
    have hy0' : C.toChain.stageMap 0 y = C.toChain.stageMap 0 p := hy0.trans hb₀
    have hyS : y ∈ dec.bases.source 0 :=
      (congrArg (fun s : Set W.Carrier => y ∈ s) dec.bases.circle_source_eq).mpr
        (show C.toChain.stageMap 0 y ∈ dec.bases.base 0 from hy0'.symm ▸ hbase0)
    have hyR : y ∈ dec.bases.fibre 1 (P.ιedge c.1) ∩
        {q | C.toChain.heightRatio q = 4 * Δ} :=
      (congrArg (fun s : Set W.Carrier => y ∈ s) hdr.2).mpr ⟨hyS, hy0'⟩
    exact ⟨hyR.1.2, hyR.2.trans hlev.symm⟩

include C in
theorem exists_rimBase (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (F : EdgeCutFacts P.stageGeometry P.cut) (G : CircleCutFacts P.stageGeometry P.cut) :
    ∃ rimBase : (edgeBundleOfCut P.stageGeometry P.cut F).Base →
        (circleBundleOfCut P.stageGeometry P.cut G).Base,
      ∀ c ∈ (edgeBundleOfCut P.stageGeometry P.cut F).cbase,
        (edgeBundleOfCut P.stageGeometry P.cut F).rim c =
          (circleBundleOfCut P.stageGeometry P.cut G).fibre (rimBase c) := by
  refine Decomposition.exists_rimBase P.cut (Equiv.refl W.Carrier) (C.toChain.stageMap 1)
    (C.toChain.stageMap 0) P.ιedge P.ιcircle C.toChain.heightRatio F G
    (fun x => P.edge_ident.proj_eq x) P.edge_ident.emb.injective ?_ (fun x => P.edge_height x)
    (fun x => P.circle_ident.proj_eq x) P.circle_ident.emb.injective ?_ ?_
  · intro y hy hT
    have hS : y ∈ dec.bases.source 1 := by
      rw [dec.bases.edge_source_eq]
      refine ⟨?_, ?_⟩
      · obtain ⟨c', -, hc'⟩ := hy
        rw [mem_preimage, ← hc']
        exact P.edge_range ⟨c', rfl⟩
      · change C.toChain.heightRatio y ≤ 4 * Δ
        have : P.stageGeometry.edge.level = 4 * Δ := P.edge_level
        rw [← this]
        exact hT
    rw [dec.bases.parent.edgeParent_cut] at hS
    change y ∈ P.edge.parent
    rw [← SetLike.mem_coe, P.edge_ident.parent_eq]
    exact hS.1
  · intro y hy
    obtain ⟨b, hb⟩ := hy
    have hS : y ∈ dec.bases.source 0 := by
      rw [dec.bases.circle_source_eq, mem_preimage, ← hb]
      exact P.circle_range ⟨b, rfl⟩
    change y ∈ P.circle.parent
    rw [← SetLike.mem_coe, P.circle_ident.parent_eq]
    exact hS
  · intro c hc
    exact C.rim_whole_fibre P geom c hc

include C in
theorem edgeSet_inter_M₃_eq_vertical (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (F : EdgeCutFacts P.stageGeometry P.cut) :
    P.cut.edgeSet ∩ P.cut.M₃ = (edgeBundleOfCut P.stageGeometry P.cut F).vertical := by
  have h1 : P.cut.edgeSet ∩ P.cut.M₃ = dec.slim.verticalFace := by
    exact (congrArg₂ (fun s t : Set W.Carrier => s ∩ t)
      (C.cut_edgeSet_eq P) (C.cut_M₂_M₃_eq P).2).trans geom.pieces.2.2.2.2.1
  have h2 : dec.slim.verticalFace =
      P.cut.edgeSet ∩ {y | C.toChain.heightRatio y = 4 * Δ} :=
    congrArg (fun E : Set W.Carrier => E ∩ {y | C.toChain.heightRatio y = 4 * Δ})
      (C.cut_edgeSet_eq P).symm
  exact h1.trans (h2.trans (edgeSet_inter_level_eq_vertical_OBD P.stageGeometry P.cut F
    C.toChain.heightRatio (4 * Δ) P.edge_height P.edge_level))

include C in
theorem exists_rimCore (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (F : EdgeCutFacts P.stageGeometry P.cut) (G : CircleCutFacts P.stageGeometry P.cut)
    (hιe : ContMDiff (𝓡 1) 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞
      P.ιedge)
    (hιc : IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count)) ∞ P.ιcircle) :
    ∃ rimBase : (edgeBundleOfCut P.stageGeometry P.cut F).Base →
        (circleBundleOfCut P.stageGeometry P.cut G).Base,
      ContMDiffOn (𝓡 1) (𝓡 2) ∞ rimBase (edgeBundleOfCut P.stageGeometry P.cut F).cbase ∧
      (∀ c' ∈ (edgeBundleOfCut P.stageGeometry P.cut F).cbase,
        (edgeBundleOfCut P.stageGeometry P.cut F).rim c' =
          (circleBundleOfCut P.stageGeometry P.cut G).fibre (rimBase c')) ∧
      P.cut.edgeSet ∩ P.cut.M₃ = (edgeBundleOfCut P.stageGeometry P.cut F).vertical := by
  obtain ⟨rimBase, hrim⟩ := C.exists_rimBase P geom F G
  exact ⟨rimBase, C.rimBase_contMDiffOn P geom F G hιe hιc rimBase hrim, hrim,
    C.edgeSet_inter_M₃_eq_vertical P geom F⟩

end BoundaryStageChainWithBounds

end RimCore

end DifferentialGeometry.Geometry.Collapse
namespace DifferentialGeometry.Geometry.Collapse

namespace BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g}
  {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : Slots P M F} {D : AugmentedData P M Bscale F Φ}
  {Γ Sg eg : Fin 3 → ℝ} {DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

local notation "BI" => BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)
local notation "BA" => BoundaryAmbient BI (Fin P.cusp.count)

namespace BoundaryRimCore

theorem edgeSet_inter_M₃_eq_vertical
    (C : WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    {dec : BoundaryDecompositionSourceBufferedFive C.toChain}
    {zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec}
    (G : BoundaryStageGeometryOfBufferedDecomposition zc)
    (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (F : EdgeCutFacts G.stageGeometry G.cut) :
    G.cut.edgeSet ∩ G.cut.M₃ = (edgeBundleOfCut G.stageGeometry G.cut F).vertical := by
  have h1 : G.cut.edgeSet ∩ G.cut.M₃ = dec.slim.verticalFace := by
    exact (congrArg₂ (fun s t : Set W.Carrier => s ∩ t)
      (BoundaryStageChainWithBounds.cut_edgeSet_eq (C := C.toChain) G) (BoundaryStageChainWithBounds.cut_M₂_M₃_eq (C := C.toChain) G).2).trans geom.pieces.2.2.2.2.1
  have h2 : dec.slim.verticalFace =
      G.cut.edgeSet ∩ {y | C.toChain.heightRatio y = 4 * Δ} :=
    congrArg (fun E : Set W.Carrier => E ∩ {y | C.toChain.heightRatio y = 4 * Δ})
      (BoundaryStageChainWithBounds.cut_edgeSet_eq (C := C.toChain) G).symm
  exact h1.trans (h2.trans (edgeSet_inter_level_eq_vertical_OBD G.stageGeometry G.cut F
    C.toChain.heightRatio (4 * Δ) G.edge_height G.edge_level))

end BoundaryRimCore

end BoundaryStage

end DifferentialGeometry.Geometry.Collapse
