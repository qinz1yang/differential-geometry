module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageChainWithBounds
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

section RimBase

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

end BoundaryStageChainWithBounds

end RimBase

end DifferentialGeometry.Geometry.Collapse
