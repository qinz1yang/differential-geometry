module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageCircleTrivialization
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCutCover
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CuspFaceModels
public import DifferentialGeometry.Geometry.Collapse.BoundaryRemoval
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.NewEndFrontier
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeFaces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageFaceDisjoint
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ResidualFaceDisjointness
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLandingExitsFromFaces
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimGlobalCutPieces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageEdgeComponentModels
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageGeometryEmbedded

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

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

section NeighbourFrontier

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
  {dec : BoundaryDecompositionSourceBufferedFive C.toChain} (zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec)

include C in
theorem neighbourSet_subset_frontier (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (F : NeighbourFace zc.zero zc.cusp) :
    neighbourSet F ⊆ frontier (zeroCuspComplement zc.zero zc.cusp) := by
  rw [C.zeroCuspComplement_eq zc, geom.frontierM₁]
  intro x hxF
  rcases F with ⟨i, Fm⟩ | ⟨b, Fb⟩
  · obtain ⟨σ, hσ⟩ := zc.zero_link
    obtain ⟨p, hp, rfl⟩ := hxF
    have hb : (zc.zero.piece i).map p ∈ pieceBoundary (zc.zero.piece i) := by
      refine ⟨p, ?_, rfl⟩
      obtain ⟨y, -, hm⟩ := Fm.2
      rw [hm] at hp
      exact connectedComponentIn_subset _ _ hp
    rw [zc.zero.boundary_eq i, mem_ofPred_eq] at hb
    refine Or.inl (mem_iUnion.2 ⟨σ i, ?_⟩)
    rw [dec.zero.face_eq (σ i), mem_ofPred_eq, ← (hσ i).2]
    exact hb
  · refine Or.inr (mem_iUnion.2 ⟨b, ?_⟩)
    have hfr : neighbourSet (cuspFrontFace zc.zero zc.cusp b) = cuspFront zc.cusp b :=
      neighbourSet_cuspFrontFace zc.zero zc.cusp b
    obtain ⟨Fm, hFm⟩ := Fb
    subst hFm
    have hx' : x ∈ neighbourSet (cuspFrontFace zc.zero zc.cusp b) := hxF
    rw [hfr] at hx'
    exact ((zc.cusp_link b).2.1) ▸ hx'

include C in
theorem frontier_subset_neighbours (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec) :
    frontier (zeroCuspComplement zc.zero zc.cusp) ⊆ ⋃ F : NeighbourFace zc.zero zc.cusp, neighbourSet F := by
  rw [C.zeroCuspComplement_eq zc, geom.frontierM₁]
  rintro x (hx | hx)
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    obtain ⟨σ, hσ⟩ := zc.zero_link
    obtain ⟨i, rfl⟩ := σ.surjective k
    have h0 : zc.zero.ratio i x = 0 := by
      rw [(hσ i).2]
      have := hk
      rw [dec.zero.face_eq (σ i), mem_ofPred_eq] at this
      exact this
    have hb : x ∈ pieceBoundary (zc.zero.piece i) := by
      rw [zc.zero.boundary_eq i, mem_ofPred_eq]
      exact h0
    obtain ⟨Fm, hFm⟩ := exists_zeroFace_of_pieceBoundary zc.zero i hb
    exact mem_iUnion.2 ⟨.inl ⟨i, Fm⟩, hFm⟩
  · obtain ⟨b, hb⟩ := mem_iUnion.1 hx
    refine mem_iUnion.2 ⟨cuspFrontFace zc.zero zc.cusp b, ?_⟩
    rw [neighbourSet_cuspFrontFace]
    change x ∈ range fun t => (zc.cusp.piece b).map (zc.cusp.product b (t, iccEnd true))
    exact ((zc.cusp_link b).2.1).symm ▸ hb

end BoundaryStageChainWithBounds

end NeighbourFrontier

section FrontierM2

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
  {dec : BoundaryDecompositionSourceBufferedFive C.toChain} {zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec}
  (P : BoundaryStageGeometryOfBufferedDecomposition zc) (R : CutRows P.stageGeometry P.cut)

include C in
theorem hfree_of_fibre
    (hexp : ∀ e : R.slimPieces.NewEnd, ∃ y : BoundaryAmbient S.IntTag
        (Fin S.boundaryCollar.cusp.count),
      y ∉ C.toChain.stageMap 2 '' (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2) ∧
        R.slimPieces.endSet e.1 ⊆ dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' {y}) :
    ∀ e : R.slimPieces.NewEnd, ∀ x ∈ R.slimPieces.endSet e.1,
      x ∉ frontier (zeroCuspComplement P.stageGeometry.zero P.stageGeometry.cusp) := by
  intro e x hx hxf
  obtain ⟨y, hy, hsub⟩ := hexp e
  obtain ⟨hxX, hxy⟩ := hsub hx
  have hxf' : x ∈ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := by
    have h := C.zeroCuspComplement_eq zc
    rw [← h]
    exact hxf
  exact hy ⟨x, ⟨hxf', hxX⟩, hxy⟩

include C in
theorem slimSet_inter_regionAfterSlim_eq_iUnion_endSet (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (cov : CutCoverFacts P.stageGeometry P.cut)
    (hfree : ∀ e : R.slimPieces.NewEnd, ∀ x ∈ R.slimPieces.endSet e.1,
      x ∉ frontier (zeroCuspComplement P.stageGeometry.zero P.stageGeometry.cusp)) :
    P.cut.slimSet ∩ P.cut.M₂ = ⋃ e : R.slimPieces.NewEnd, R.slimPieces.endSet e.1 :=
  slim R cov (C.neighbourSet_inter_slimSet_subset_relInt geom P) hfree

include C in
theorem frontier_M₂_rows (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (cov : CutCoverFacts P.stageGeometry P.cut)
    (hfree : ∀ e : R.slimPieces.NewEnd, ∀ x ∈ R.slimPieces.endSet e.1,
      x ∉ frontier (zeroCuspComplement P.stageGeometry.zero P.stageGeometry.cusp))
    (hend : ∀ x ∈ P.cut.slimSet ∩ frontier (zeroCuspComplement P.stageGeometry.zero P.stageGeometry.cusp),
      ∃ e F', R.slimPieces.endKind e = some F' ∧ x ∈ R.slimPieces.endSet e) :
    frontier P.cut.M₂ = R.slimPieces.residualBoundary :=
  frontier_M₂ R cov (C.neighbourSet_inter_slimSet_subset_relInt geom P) hfree
    (hshare_of_ends R cov (C.neighbourSet_subset_frontier zc geom) hend)
    (C.neighbourSet_subset_frontier zc geom) (C.frontier_subset_neighbours zc geom)

end BoundaryStageChainWithBounds

end FrontierM2

section RemovalConsumer

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
  {dec : BoundaryDecompositionSourceBufferedFive C.toChain} {zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec}
  (P : BoundaryStageGeometryOfBufferedDecomposition zc) (R : CutRows P.stageGeometry P.cut)

include C in
theorem shared_removed_rows (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec) :
    ∀ σ : SharedFace R.slimPieces, R.slimPieces.endSet σ.1 ⊆
      Topology.relInterior (zeroCuspComplement P.stageGeometry.zero P.stageGeometry.cusp) P.cut.slimSet :=
  sharedFace_endSet_subset_relInt R (C.neighbourSet_inter_slimSet_subset_relInt geom P)

include C in
theorem residualSet_disjoint_rows (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (cov : CutCoverFacts P.stageGeometry P.cut)
    (hNew : ∀ e : R.slimPieces.NewEnd, R.slimPieces.endSet e.1 ⊆ P.cut.M₂)
    {Fl Fl' : R.slimPieces.ResidualFace} (hne : Fl ≠ Fl') :
    Disjoint (R.slimPieces.residualSet Fl) (R.slimPieces.residualSet Fl') :=
  residualSet_disjoint_of_neighbourSet R cov (C.neighbourSet_inter_slimSet_subset_relInt geom P) hNew hne

end BoundaryStageChainWithBounds

end RemovalConsumer

section EdgeFaces

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
  {dec : BoundaryDecompositionSourceBufferedFive C.toChain} {zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec}
  (P : BoundaryStageGeometryOfBufferedDecomposition zc) (R : CutRows P.stageGeometry P.cut)

include C in
theorem edge_faces_rows {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (cov : CutCoverFacts P.stageGeometry P.cut)
    (horizontal : R.edge.EdgeEnd → R.slimPieces.ResidualFace)
    (horizontal_disk : ∀ e, R.edge.disk e.1 ⊆ R.slimPieces.residualSet (horizontal e))
    (hfr : frontier P.cut.M₂ = R.slimPieces.residualBoundary)
    (hdisj : ∀ {Fl Fl' : R.slimPieces.ResidualFace}, Fl ≠ Fl' →
      Disjoint (R.slimPieces.residualSet Fl) (R.slimPieces.residualSet Fl'))
    (Fl : R.slimPieces.ResidualFace) :
    P.cut.edgeSet ∩ R.slimPieces.residualSet Fl =
      ⋃ (e : R.edge.EdgeEnd) (_ : horizontal e = Fl), R.edge.disk e.1 :=
  R.edge_inter_residualSet horizontal horizontal_disk hfr
    (C.edgeSet_frontier_subset_disks P R hrd hrd4 hrdc hprem hθ cov) hdisj Fl

include C in
theorem horizontalDisks_eq {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (cov : CutCoverFacts P.stageGeometry P.cut) :
    R.edge.horizontalDisks = dec.slim.horizontalFace := by
  have hM2 : P.cut.M₂ = dec.slim.M₂ := (C.cut_M₂_M₃_eq P).1
  ext x
  constructor
  · intro hx
    obtain ⟨e, hxe⟩ := mem_iUnion.1 hx
    have hfrx := C.disk_subset_frontier_M₂ P R hrd hrd4 hrdc hprem hθ cov e hxe
    obtain ⟨z, ⟨-, hz2⟩, rfl⟩ := hxe
    exact ⟨hM2 ▸ hfrx, C.mem_source_one_of_edge P R z hz2⟩
  · rintro ⟨hxfr, hx1⟩
    have hxM : x ∈ dec.slim.M₂ := (isClosed_sdiff_relInterior C.toChain.isClosed_M₁
      dec.slim.piece).frontier_subset hxfr
    have hxE : x ∈ P.cut.edgeSet := by
      rw [C.cut_edgeSet_eq P]
      exact ⟨hxM, hx1⟩
    exact mem_iUnion.2 (C.edgeSet_frontier_subset_disks P R hrd hrd4 hrdc hprem hθ cov x
      ⟨hxE, hM2 ▸ hxfr⟩)

include C in
theorem region_boundary_rows (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (cov : CutCoverFacts P.stageGeometry P.cut)
    (hfr : frontier P.cut.M₂ = R.slimPieces.residualBoundary) :
    P.cut.M₃ ∩ R.slimPieces.residualBoundary =
      R.slimPieces.residualBoundary \ Topology.relInterior R.slimPieces.residualBoundary R.edge.horizontalDisks := by
  rw [← hfr, C.horizontalDisks_eq P R hrd hrd4 hrdc hprem hθ cov,
    (C.cut_M₂_M₃_eq P).2, (C.cut_M₂_M₃_eq P).1]
  exact geom.pieces.2.2.2.2.2.1

include C in
theorem exists_faces (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (cov : CutCoverFacts P.stageGeometry P.cut)
    (hfree : ∀ e : R.slimPieces.NewEnd, ∀ x ∈ R.slimPieces.endSet e.1,
      x ∉ frontier (zeroCuspComplement P.stageGeometry.zero P.stageGeometry.cusp))
    (hend : ∀ x ∈ P.cut.slimSet ∩ frontier (zeroCuspComplement P.stageGeometry.zero P.stageGeometry.cusp),
      ∃ e F', R.slimPieces.endKind e = some F' ∧ x ∈ R.slimPieces.endSet e) :
    Nonempty (JunctionFaceFacts P.stageGeometry P.cut R) := by
  have hfr := C.frontier_M₂_rows P R geom cov hfree hend
  have hslim := C.slimSet_inter_regionAfterSlim_eq_iUnion_endSet P R geom cov hfree
  have hNew : ∀ e : R.slimPieces.NewEnd, R.slimPieces.endSet e.1 ⊆ P.cut.M₂ := by
    intro e x hx
    have : x ∈ P.cut.slimSet ∩ P.cut.M₂ := hslim ▸ mem_iUnion.2 ⟨e, hx⟩
    exact this.2
  have hdisj : ∀ {Fl Fl' : R.slimPieces.ResidualFace}, Fl ≠ Fl' →
      Disjoint (R.slimPieces.residualSet Fl) (R.slimPieces.residualSet Fl') :=
    fun hne => C.residualSet_disjoint_rows P R geom cov hNew hne
  obtain ⟨horizontal, hh⟩ := C.exists_horizontal P R hrd hrd4 hrdc hprem hθ cov hfr hdisj
  exact ⟨{ horizontal := horizontal
           horizontal_disk := hh
           edge_faces := C.edge_faces_rows P R hrd hrd4 hrdc hprem hθ cov horizontal hh hfr
             hdisj
           frontier_M₂_eq_residualBoundary := hfr
           region_boundary := C.region_boundary_rows P R geom hrd hrd4 hrdc hprem hθ cov hfr
           slimSet_inter_M₂_eq_iUnion_endSet := hslim
           shared_removed := C.shared_removed_rows P R geom }⟩

end BoundaryStageChainWithBounds

end EdgeFaces

section EdgeFaces

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem exists_slim_edgeModels_glob (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec) (P : BoundaryStageGeometryOfBufferedDecomposition zc)
    (hεr : εr < 1 / 2) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (F : EdgeCutFacts P.stageGeometry P.cut) :
    ∃ (Sl : SlimCutPieces P.stageGeometry P.cut)
      (_ : EdgeComponentModels (edgeBundleOfCut P.stageGeometry P.cut F)),
      (∀ en : Sl.pieces.NewEnd,
        ∃ a : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ,
          ContDiff ℝ ∞ a ∧ ∀ y, Sl.pieces.endFn en y = a (C.toChain.stageMap 2 y)) ∧
      (∀ e : Sl.pieces.NewEnd, ∀ x ∈ Sl.pieces.endSet e.1,
        x ∉ frontier (zeroCuspComplement P.stageGeometry.zero P.stageGeometry.cusp)) ∧
      (∀ x ∈ P.cut.slimSet ∩ frontier (zeroCuspComplement P.stageGeometry.zero P.stageGeometry.cusp),
        ∃ (e : Sl.pieces.End) (F' : NeighbourFace P.stageGeometry.zero P.stageGeometry.cusp),
          Sl.pieces.endKind e = some F' ∧ x ∈ Sl.pieces.endSet e) := by
  obtain ⟨M⟩ := stageEdgeBundle_models P.stageGeometry P.cut F
  obtain ⟨N, γ', Xe, -, -, -, -, -, h1, h2, -, -, h3⟩ :=
    C.exists_slimCutPieces_glob dec zc P hεr hrd hrd4 hrdc hprem hθ
  refine ⟨slimCutPiecesOfExit Xe, M, h2, fun e x hx hxf => ?_, h3⟩
  obtain ⟨i, -, hs, hk⟩ := h1 e.1
  have hx' := hs ▸ hx
  have hxf' : x ∈ frontier C.toChain.zeroDomainCuspCoreInteriorComplement := (C.zeroCuspComplement_eq zc) ▸ hxf
  exact (hk.1 e.2) (hx'.2 ▸ ⟨x, ⟨hxf', hx'.1⟩, rfl⟩)

include C in
theorem exists_landingExits (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (hint : dec.bases.edgeParent ⊆ (W.interior : Set W.Carrier))
    (zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec) (hεr : εr < 1 / 2)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∃ X : BoundaryLandingExitsOfBufferedDecomposition C.toChain dec, X.zc = zc := by
  obtain ⟨P, -, hιe, hιc⟩ := C.exists_stageGeometry_with_embeddings dec geom hint zc
  have cov := C.cutCover P hrd hrd4 hrdc hprem hθ
  obtain ⟨G⟩ := C.exists_circleCutFacts P geom
  obtain ⟨Sl, -, hnew, hfree, hend⟩ := C.exists_slim_edgeModels_glob dec zc P hεr hrd hrd4
    hrdc hprem hθ (C.edgeCutFacts P hιe.contMDiff geom)
  obtain ⟨faces⟩ := C.exists_faces P (C.stageRows P geom hιe.contMDiff Sl G) geom hrd
    hrd4 hrdc hprem hθ cov hfree hend
  exact C.exists_landingExits_of_faces P geom cov hιe hιc Sl G hnew faces

end BoundaryStageChainWithBounds

end EdgeFaces

end DifferentialGeometry.Geometry.Collapse
