module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageGeometryExistence
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryDecompositionSourceBufferedFive
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageChainWithBounds
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStageSource
public import DifferentialGeometry.Geometry.Manifold.SubmersionOfCharts
public import DifferentialGeometry.Geometry.Metric.Gluing

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Manifold Topology TopologicalSpace
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

theorem exists_stageProj_of_charts_smooth {W : CompactCarrier.{0}} {k : ℕ}
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (f : W.Carrier → H) {X : Set W.Carrier} (hX : IsOpen X) (hXi : X ⊆ (W.interior : Set W.Carrier))
    (B : Set H) (hf : ∀ p ∈ X, ContMDiffAt W.model 𝓘(ℝ, H) ∞ f p) (hmaps : ∀ p ∈ X, f p ∈ B)
    (hchart : ∀ y ∈ B, ∃ (σ : EuclideanSpace ℝ (Fin k) → H) (O : Set H), σ 0 = y ∧
      ContDiff ℝ ∞ σ ∧ IsEmbedding σ ∧ (∀ x, Injective (fderiv ℝ σ x)) ∧ IsOpen O ∧
      range σ = B ∩ O)
    (hrank : ∀ p ∈ X, Module.finrank ℝ (LinearMap.range
      ((mvfderiv W.model f p : TangentSpace W.model p →L[ℝ] H) :
        TangentSpace W.model p →ₗ[ℝ] H)) = k) :
    ∃ (Q : SmoothSubmersion W k) (ι : Q.Base → H), StageIdentSrc Q f ι X ∧ range ι = B ∧
      ContMDiff (𝓡 k) 𝓘(ℝ, H) ∞ ι := by
  let Xo : Opens W.Carrier := ⟨X, hX⟩
  obtain ⟨N, instTop, instCharts, instManifold, ι, hemb, hιsm, hrange, π, hπsm, hsubm, hcomm⟩ :=
    DifferentialGeometry.Geometry.Manifold.exists_smooth_submersion_of_charts
      (f := f) (k := k) (X := Xo) (B := B) (I := W.model) hf hmaps hchart hrank
  let Q : SmoothSubmersion W k :=
    { Base := N
      baseTop := instTop
      baseCharts := instCharts
      baseSmooth := instManifold
      baseT2 := hemb.t2Space
      parent := Xo
      parent_interior := hXi
      proj := ⟨π, hπsm.continuous⟩
      proj_smooth := hπsm
      proj_submersion := hsubm }
  refine ⟨Q, ι, ?_, hrange, hιsm⟩
  refine ⟨hemb, fun z => hcomm z, ?_⟩
  change (Xo : Set W.Carrier) = X
  rfl

end DifferentialGeometry.Geometry.Collapse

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

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem exists_edgeStage_smooth (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (hint : dec.bases.edgeParent ⊆ (W.interior : Set W.Carrier)) :
    ∃ (E : EdgeHeightSubmersion W)
      (ι : E.Base → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
      StageIdentSrc E.toSmoothSubmersion (C.toChain.stageMap 1) ι dec.bases.edgeParent ∧
        range ι = dec.bases.base 1 ∧ (∀ x : E.parent, E.height x = C.toChain.heightRatio x) ∧
        E.level = 4 * Δ ∧
        ContMDiff (𝓡 1) 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞ ι := by
  obtain ⟨Q, ι, hid, hr, hιs⟩ := exists_stageProj_of_charts_smooth (C.toChain.stageMap 1)
    dec.bases.parent.isOpen_edgeParent hint (dec.bases.base 1)
    (fun p hp => (dec.bases.parent.edgeParent_smooth p hp).1)
    (fun p hp => dec.bases.parent.edgeParent_subset hp)
    (fun y hy => by
      obtain ⟨σ, φ, O, h0, hs, he, hi, hO, hr, -⟩ := dec.fibres.edge_chart y hy
      exact ⟨σ, O, h0, hs, he, hi, hO, hr⟩)
    (fun p hp => dec.bases.parent.edgeParent_rank p hp)
  have hpar : (Q.parent : Set W.Carrier) = dec.bases.parent.edgeParent := hid.parent_eq
  have hsm : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (fun x : Q.parent => C.toChain.heightRatio
      (x : W.Carrier)) :=
    fun x => ((dec.bases.parent.edgeParent_smooth x (by rw [← hpar]; exact x.2)).2).comp x
      ((contMDiff_subtype_val (I := W.model) (U := Q.parent)) x)
  let E : EdgeHeightSubmersion W :=
    { toSmoothSubmersion := Q
      height := fun x => C.toChain.heightRatio (x : W.Carrier)
      height_smooth := hsm
      level := 4 * Δ }
  exact ⟨E, ι, hid, hr, fun _ => rfl, rfl, hιs⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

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

open Set Function Metric Topology

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem exists_stageGeometry_with_smooth_edgeMap (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (hint : dec.bases.edgeParent ⊆ (W.interior : Set W.Carrier))
    (zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec) : ∃ P : BoundaryStageGeometryOfBufferedDecomposition zc,
      ContMDiff (𝓡 1) 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞
        P.ιedge := by
  classical
  obtain ⟨Qc, ιc, hc, hrc⟩ := C.exists_circleStage dec
  obtain ⟨Qs, ιs, hs, hrs⟩ := C.exists_slimStage dec
  obtain ⟨E, ιe, he, hre, hh, hl, hιe⟩ := C.exists_edgeStage_smooth dec hint
  have hK₃sub : dec.slim.K₃ ⊆ range ιs := by
    intro y hy
    obtain ⟨k, hk⟩ := mem_iUnion.1 hy
    rw [hrs]
    exact dec.slim.arc_subset_base k hk
  have hpe : dec.slim.edgePiece ⊆ dec.bases.source 1 := inter_subset_right
  have hP₂ : C.toChain.stageMap 1 '' dec.slim.edgePiece ⊆ range ιe := by
    rw [hre, ← dec.bases.image_eq 1]
    exact image_mono hpe
  have hP₀ : C.toChain.stageMap 0 '' dec.slim.remainder ⊆ range ιc := by
    rw [hrc, ← dec.bases.image_eq 0]
    exact image_mono geom.pieces.2.2.2.1
  have hD₃ : IsCompact (dec.slim.K₃ ∩ dec.bases.slimBaseDomain) := by
    have hKc : IsCompact dec.slim.K₃ := dec.slim.isCompact_K₃
    have hcl : IsClosed C.toChain.zeroDomainCuspCoreInteriorComplement := isOpen_interior.isClosed_compl
    have hKb : dec.slim.K₃ ⊆ dec.bases.base 2 := hrs ▸ hK₃sub
    have h1 : IsCompact (dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' dec.slim.K₃) :=
      dec.bases.proper 2 _ hKb hKc
    have h2 : IsCompact (C.toChain.zeroDomainCuspCoreInteriorComplement ∩ (dec.bases.source 2 ∩
        C.toChain.stageMap 2 ⁻¹' dec.slim.K₃)) := h1.inter_left hcl
    have h3 := h2.image (C.contMDiff_stageMap 2).continuous
    have h4 : C.toChain.stageMap 2 '' (C.toChain.zeroDomainCuspCoreInteriorComplement ∩ (dec.bases.source 2 ∩
        C.toChain.stageMap 2 ⁻¹' dec.slim.K₃)) =
        dec.slim.K₃ ∩ dec.bases.slimBaseDomain := by
      rw [← inter_assoc, image_inter_preimage, inter_comm]
      rfl
    rwa [h4] at h3
  let slim : SlimSubmersion W :=
    { toSmoothSubmersion := Qs
      C₃ := ιs ⁻¹' dec.bases.slimBaseDomain
      slabImage := ιs ⁻¹' (C.toChain.stageMap 2 '' (Subtype.val '' S.slimSlabs))
      facePoints := ιs ⁻¹' (C.toChain.stageMap 2 ''
        (frontier C.toChain.zeroDomainCuspCoreInteriorComplement ∩ dec.bases.source 2)) }
  have hreq : slim.slabImage ∪ slim.facePoints ⊆ interior (ιs ⁻¹' dec.slim.K₃) :=
    union_subset
      (preimage_subset_interior_of_relInterior hs.emb hrs dec.slim.slabs_subset)
      (preimage_subset_interior_of_relInterior hs.emb hrs dec.slim.faces_subset)
  let cut : CutChoice (assembleBoundaryStages zc.zero zc.cusp slim E Qc) :=
    { K₃ := ιs ⁻¹' dec.slim.K₃
      D₃ := ιs ⁻¹' (dec.slim.K₃ ∩ dec.bases.slimBaseDomain)
      C₂ := ιe ⁻¹' (C.toChain.stageMap 1 '' dec.slim.edgePiece)
      C₁ := ιc ⁻¹' (C.toChain.stageMap 0 '' dec.slim.remainder)
      edgeBaseOpen := if ιe ⁻¹' (C.toChain.stageMap 1 '' dec.slim.edgePiece) = ∅ then ⊥ else ⊤
      circleBaseOpen := ⊤
      K₃_compact := hs.emb.isInducing.isCompact_preimage' dec.slim.isCompact_K₃ hK₃sub
      D₃_compact := hs.emb.isInducing.isCompact_preimage' hD₃
        (inter_subset_left.trans hK₃sub)
      D₃_eq := rfl
      K₃_req := hreq
      K₃_faces := disjoint_left.2 fun x hx hf => hx.2 (hreq (Or.inr hf))
      C₂_sub := by
        intro x hx
        by_cases h : ιe ⁻¹' (C.toChain.stageMap 1 '' dec.slim.edgePiece) = ∅
        · exact absurd (h ▸ hx) (notMem_empty x)
        · simp only [h, ite_false]
          exact trivial
      C₁_sub := fun _ _ => trivial
      edgeBaseOpen_empty := fun h => by simp only [h, ite_true] }
  have hDimg : ιs '' cut.D₃ = dec.slim.K₃ ∩ dec.bases.slimBaseDomain :=
    image_preimage_eq_of_subset (inter_subset_left.trans hK₃sub)
  have hC₂img : ιe '' cut.C₂ = C.toChain.stageMap 1 '' dec.slim.edgePiece :=
    image_preimage_eq_of_subset hP₂
  have hC₁img : ιc '' cut.C₁ = C.toChain.stageMap 0 '' dec.slim.remainder :=
    image_preimage_eq_of_subset hP₀
  have hep : dec.slim.edgePiece = dec.bases.edgeParent ∩
      C.toChain.stageMap 1 ⁻¹' (ιe '' cut.C₂) ∩ {p | C.toChain.heightRatio p ≤ 4 * Δ} := by
    have h1 : dec.slim.edgePiece = dec.bases.source 1 ∩
        C.toChain.stageMap 1 ⁻¹' (C.toChain.stageMap 1 '' dec.slim.edgePiece) :=
      dec.edge.saturated
    have h2 : dec.bases.source 1 =
        dec.bases.parent.edgeParent ∩ {p | C.toChain.heightRatio p ≤ 4 * Δ} :=
      dec.bases.parent.edgeParent_cut
    rw [hC₂img]
    ext x
    have hx2 : x ∈ dec.bases.source 1 ↔
        x ∈ dec.bases.parent.edgeParent ∧ C.toChain.heightRatio x ≤ 4 * Δ := by
      rw [h2]
      rfl
    have hx1 := Set.ext_iff.1 h1 x
    simp only [mem_inter_iff, mem_preimage, Set.mem_ofPred_eq] at hx1 ⊢
    tauto
  let G : BoundaryStageGeometryOfBufferedDecomposition zc :=
    { slim := slim
      edge := E
      circle := Qc
      ιslim := ιs
      ιedge := ιe
      ιcircle := ιc
      slim_ident := hs
      edge_ident := he
      circle_ident := hc
      edge_range := hre.subset
      circle_range := hrc.subset
      edge_height := hh
      edge_level := hl
      cut := cut
      cut_D₃ := hDimg
      cut_C₂ := hC₂img
      cut_C₁ := hC₁img
      comp := (actualComponentEquiv ιs hs.emb cut.D₃).trans
        (actualComponentEquivOfEq hDimg)
      comp_eq := fun c => by simp
      edgePiece_eq := hep }
  exact ⟨G, hιe⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
