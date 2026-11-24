module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryResidualFaceDefiningFunction
public import DifferentialGeometry.Topology.Attachment.ClosedCell
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.HorizontalDiskResidualFaces

@[expose] public section

section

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

omit [ConnectedSpace W.Carrier] in
theorem isPreconnected_disk (P : EdgeBundle W) (c : P.Base) : IsPreconnected (P.disk c) := by
  obtain ⟨φ, hφ, hr⟩ := P.fibre_disk c
  have := DifferentialGeometry.Topology.ClosedCell.preconnectedSpace 2
  have h : IsPreconnected (range φ) := isPreconnected_range hφ.isEmbedding.continuous
  rw [hr] at h
  exact h

section Horizontal

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
  {dec : BoundaryDecompositionSourceBufferedFive C.toChain} {zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec}
  (P : BoundaryStageGeometryOfBufferedDecomposition zc) (R : CutRows P.stageGeometry P.cut)

include C in
theorem mem_source_one_of_edge (x : R.edge.source) (hx2 : R.edge.height x ≤ R.edge.level) :
    (x : W.Carrier) ∈ dec.bases.source 1 := by
  have hxe : (x : W.Carrier) ∈ P.edge.parent := P.edge.restrictParent_le _ x.2
  have hh : P.edge.height ⟨x, hxe⟩ = C.toChain.heightRatio (x : W.Carrier) := P.edge_height _
  have hlev : P.edge.level = 4 * Δ := P.edge_level
  have hT : C.toChain.heightRatio (x : W.Carrier) ≤ 4 * Δ := by
    have : P.edge.height ⟨x, hxe⟩ ≤ P.edge.level := hx2
    rwa [hh, hlev] at this
  rw [dec.bases.edge_source_eq]
  refine ⟨?_, hT⟩
  rw [mem_preimage, ← P.edge_ident.proj_eq ⟨x, hxe⟩]
  exact P.edge_range ⟨_, rfl⟩

include C in
theorem disk_subset_frontier_M₂ {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (cov : CutCoverFacts P.stageGeometry P.cut) (e : R.edge.EdgeEnd) :
    R.edge.disk e.1 ⊆ frontier P.cut.M₂ := by
  obtain ⟨y, hyd, hycl⟩ := exists_disk_point_mem_closure R
    (C.edge_M₂_subset_edgeSet P R) e
  have hedge : R.edge.edgePiece = P.cut.edgeSet := P.cut.edgePiece_edgeBundleOfCut R.edgeFacts
  have hdiskM : R.edge.disk e.1 ⊆ P.cut.M₂ := by
    intro x hx
    obtain ⟨z, ⟨hz1, hz2⟩, rfl⟩ := hx
    apply cov.edgeSet_subset_M₂
    rw [← hedge]
    exact ⟨z, ⟨hz1 ▸ R.edge.frontier_cbase_subset e.2, hz2⟩, rfl⟩
  have hyfr : y ∈ frontier P.cut.M₂ := by
    refine ⟨subset_closure (hdiskM hyd), fun hint => ?_⟩
    rw [closure_compl] at hycl
    exact hycl hint
  obtain ⟨zy, ⟨hzy1, hzy2⟩, rfl⟩ := hyd
  have hy1 : (zy : W.Carrier) ∈ dec.bases.source 1 := C.mem_source_one_of_edge P R zy hzy2
  have hM2 : P.cut.M₂ = dec.slim.M₂ := (C.cut_M₂_M₃_eq P).1
  have hH : (zy : W.Carrier) ∈ dec.slim.horizontalFace := by
    rw [hM2] at hyfr
    exact ⟨hyfr, hy1⟩
  intro x hx
  obtain ⟨z, ⟨hz1, hz2⟩, rfl⟩ := hx
  have hx1 : (z : W.Carrier) ∈ dec.bases.source 1 := C.mem_source_one_of_edge P R z hz2
  have hf : C.toChain.stageMap 1 (z : W.Carrier) = C.toChain.stageMap 1 (zy : W.Carrier) := by
    have hze : (z : W.Carrier) ∈ P.edge.parent := P.edge.restrictParent_le _ z.2
    have hzye : (zy : W.Carrier) ∈ P.edge.parent := P.edge.restrictParent_le _ zy.2
    rw [← P.edge_ident.proj_eq ⟨z, hze⟩, ← P.edge_ident.proj_eq ⟨zy, hzye⟩]
    have : (R.edge.proj z).1 = (R.edge.proj zy).1 := by rw [hz1, hzy1]
    exact congrArg P.ιedge this
  have hfib : (z : W.Carrier) ∈ dec.bases.fibre 1 (C.toChain.stageMap 1 (zy : W.Carrier)) :=
    ⟨hx1, hf⟩
  have hHz := C.horizontalFace_saturated_of_wholeFiberSpec dec.fibres dec.zero hrd hrd4 hrdc hprem hθ dec.slim
    (zy : W.Carrier) hH (z : W.Carrier) hfib
  rw [hM2]
  exact hHz.1

include C in
theorem exists_horizontal {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (cov : CutCoverFacts P.stageGeometry P.cut)
    (hfr : frontier P.cut.M₂ = R.slimPieces.residualBoundary)
    (hdisj : ∀ {Fl Fl' : R.slimPieces.ResidualFace}, Fl ≠ Fl' →
      Disjoint (R.slimPieces.residualSet Fl) (R.slimPieces.residualSet Fl')) :
    ∃ horizontal : R.edge.EdgeEnd → R.slimPieces.ResidualFace,
      ∀ e, R.edge.disk e.1 ⊆ R.slimPieces.residualSet (horizontal e) := by
  classical
  have h : ∀ e : R.edge.EdgeEnd, ∃ Fl : R.slimPieces.ResidualFace,
      R.edge.disk e.1 ⊆ R.slimPieces.residualSet Fl := by
    intro e
    obtain ⟨φ, -, hφ⟩ := R.edge.fibre_disk e.1
    have hne : (R.edge.disk e.1).Nonempty := by
      have hmem : φ (closedCellCenter 2) ∈ range φ := ⟨_, rfl⟩
      rw [hφ] at hmem
      exact ⟨_, hmem⟩
    exact exists_face_of_preconnected R.slimPieces (isPreconnected_disk R.edge e.1) hne
      (by rw [← hfr]; exact C.disk_subset_frontier_M₂ P R hrd hrd4 hrdc hprem hθ cov e) hdisj
  choose horizontal hh using h
  exact ⟨horizontal, hh⟩

end BoundaryStageChainWithBounds

end Horizontal

end DifferentialGeometry.Geometry.Collapse

end

end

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
theorem exists_disk_below (c' : R.edge.Base) :
    ∃ z : R.edge.source, R.edge.proj z = c' ∧ R.edge.height z < R.edge.level := by
  have hy : P.ιedge c'.1 ∈ dec.bases.base 1 := P.edge_range ⟨c'.1, rfl⟩
  obtain ⟨ed, hed⟩ := dec.fibres.edge_fibre _ hy
  obtain ⟨q, hq⟩ : ∃ q : dec.bases.fibre 1 (P.ιedge c'.1), ed q = closedCellCenter 2 :=
    ⟨ed.symm (closedCellCenter 2), ed.apply_symm_apply _⟩
  have hqf : (q : W.Carrier) ∈ dec.bases.source 1 ∩
      C.toChain.stageMap 1 ⁻¹' {P.ιedge c'.1} := q.2
  have hT1 : C.toChain.heightRatio (q : W.Carrier) ≠ 4 * Δ := by
    intro hT
    have hmem : (q : W.Carrier) ∈ dec.bases.fibre 1 (P.ιedge c'.1) ∩
        {p | C.toChain.heightRatio p = 4 * Δ} := ⟨q.2, hT⟩
    rw [← hed] at hmem
    obtain ⟨q', hq', hq'q⟩ := hmem
    have hqq : q' = q := Subtype.ext hq'q
    rw [hqq] at hq'
    have h1 : ‖((ed q).1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := hq'
    rw [hq] at h1
    simp [closedCellCenter] at h1
  have hq1 := hqf.1
  rw [dec.bases.parent.edgeParent_cut] at hq1
  have hp : (q : W.Carrier) ∈ P.edge.parent := by
    rw [← SetLike.mem_coe, P.edge_ident.parent_eq]
    exact hq1.1
  have hproj : P.edge.proj ⟨q, hp⟩ = c'.1 := by
    apply P.edge_ident.emb.injective
    rw [P.edge_ident.proj_eq ⟨q, hp⟩]
    exact hqf.2
  have hsrc : (q : W.Carrier) ∈ P.cut.edgeSource :=
    P.stageGeometry.edge.mem_restrictParent_of hp (by rw [hproj]; exact c'.2)
  refine ⟨⟨q, hsrc⟩, Subtype.ext hproj, ?_⟩
  change P.edge.height ⟨q, hp⟩ < P.edge.level
  rw [P.edge_height, P.edge_level]
  exact lt_of_le_of_ne hq1.2 hT1

include C in
theorem frontier_of_proj_eq {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) {x z : R.edge.source} (hxT : R.edge.height x ≤ R.edge.level)
    (hzT : R.edge.height z ≤ R.edge.level) (hproj : R.edge.proj z = R.edge.proj x)
    (hx : (x : W.Carrier) ∈ frontier P.cut.M₂) : (z : W.Carrier) ∈ frontier P.cut.M₂ := by
  have hx1 : (x : W.Carrier) ∈ dec.bases.source 1 := C.mem_source_one_of_edge P R x hxT
  have hz1 : (z : W.Carrier) ∈ dec.bases.source 1 := C.mem_source_one_of_edge P R z hzT
  have hM2 : P.cut.M₂ = dec.slim.M₂ := (C.cut_M₂_M₃_eq P).1
  have hH : (x : W.Carrier) ∈ dec.slim.horizontalFace := by
    rw [hM2] at hx
    exact ⟨hx, hx1⟩
  have hf : C.toChain.stageMap 1 (z : W.Carrier) = C.toChain.stageMap 1 (x : W.Carrier) := by
    have hze : (z : W.Carrier) ∈ P.edge.parent := P.edge.restrictParent_le _ z.2
    have hxe : (x : W.Carrier) ∈ P.edge.parent := P.edge.restrictParent_le _ x.2
    rw [← P.edge_ident.proj_eq ⟨z, hze⟩, ← P.edge_ident.proj_eq ⟨x, hxe⟩]
    have : (R.edge.proj z).1 = (R.edge.proj x).1 := by rw [hproj]
    exact congrArg P.ιedge this
  have hfib : (z : W.Carrier) ∈ dec.bases.fibre 1 (C.toChain.stageMap 1 (x : W.Carrier)) :=
    ⟨hz1, hf⟩
  have hHz := C.horizontalFace_saturated_of_wholeFiberSpec dec.fibres dec.zero hrd hrd4 hrdc hprem hθ dec.slim
    (x : W.Carrier) hH (z : W.Carrier) hfib
  rw [hM2]
  exact hHz.1

include C in
theorem edgeSet_frontier_subset_disks {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (cov : CutCoverFacts P.stageGeometry P.cut) :
    ∀ x ∈ P.cut.edgeSet ∩ frontier P.cut.M₂, ∃ e : R.edge.EdgeEnd, x ∈ R.edge.disk e.1 := by
  rintro x ⟨hxE, hxfr⟩
  have hedge : R.edge.edgePiece = P.cut.edgeSet := P.cut.edgePiece_edgeBundleOfCut R.edgeFacts
  rw [← hedge] at hxE
  obtain ⟨z0, ⟨hz0c, hz0T⟩, rfl⟩ := hxE
  by_cases hfr : R.edge.proj z0 ∈ frontier R.edge.cbase
  · exact ⟨⟨_, hfr⟩, z0, ⟨rfl, hz0T⟩, rfl⟩
  · exfalso
    have hint : R.edge.proj z0 ∈ interior R.edge.cbase := by
      by_contra hni
      exact hfr ⟨subset_closure hz0c, hni⟩
    obtain ⟨z1, hz1p, hz1h⟩ := C.exists_disk_below P R (R.edge.proj z0)
    have hO : IsOpen {u : R.edge.source | R.edge.proj u ∈ interior R.edge.cbase ∧
        R.edge.height u < R.edge.level} :=
      (isOpen_interior.preimage R.edge.proj.continuous).inter
        (isOpen_lt R.edge.height_smooth.continuous continuous_const)
    have hOpen : IsOpen (Subtype.val '' {u : R.edge.source | R.edge.proj u ∈ interior R.edge.cbase ∧
        R.edge.height u < R.edge.level}) :=
      R.edge.source.isOpen.isOpenMap_subtype_val _ hO
    have hsub : Subtype.val '' {u : R.edge.source | R.edge.proj u ∈ interior R.edge.cbase ∧
        R.edge.height u < R.edge.level} ⊆ P.cut.M₂ := by
      rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
      apply cov.edgeSet_subset_M₂
      rw [← hedge]
      exact ⟨u, ⟨interior_subset hu1, hu2.le⟩, rfl⟩
    have hz1int : (z1 : W.Carrier) ∈ interior P.cut.M₂ :=
      interior_maximal hsub hOpen ⟨z1, ⟨hz1p ▸ hint, hz1h⟩, rfl⟩
    have hz1fr := C.frontier_of_proj_eq P R hrd hrd4 hrdc hprem hθ hz0T hz1h.le hz1p hxfr
    exact hz1fr.2 hz1int

end BoundaryStageChainWithBounds

end EdgeFaces

end DifferentialGeometry.Geometry.Collapse
