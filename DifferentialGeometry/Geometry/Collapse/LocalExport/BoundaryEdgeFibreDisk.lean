module

public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingSlice
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLandingExitsOfBufferedDecomposition
public import DifferentialGeometry.Topology.Fibration.Slice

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

section FibreDisk

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ}
  {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}
  {dec : BoundaryDecompositionSourceBufferedFive C} {zc : BoundaryZeroCuspExitOfBufferedDecomposition C dec}
  (P : BoundaryStageGeometryOfBufferedDecomposition zc)

theorem BoundaryStageGeometryOfBufferedDecomposition.edge_fibre_eq (c : P.cut.edgeBaseOpen) :
    dec.bases.source 1 ∩ C.stageMap 1 ⁻¹' {P.ιedge c.1} =
      Subtype.val '' {x : P.cut.edgeSource |
        P.stageGeometry.edge.restrictProj P.cut.edgeBaseOpen x = c ∧
          P.cut.edgeHeight x ≤ P.stageGeometry.edge.level} := by
  have hcut : dec.bases.source 1 = dec.bases.parent.edgeParent ∩
      {p | C.heightRatio p ≤ 4 * Δ} := dec.bases.parent.edgeParent_cut
  have hlev : P.stageGeometry.edge.level = 4 * Δ := P.edge_level
  ext z
  constructor
  · rintro ⟨hz, hzf⟩
    rw [hcut] at hz
    have hzp : z ∈ P.edge.parent := by
      rw [← SetLike.mem_coe, P.edge_ident.parent_eq]
      exact hz.1
    have hproj : P.edge.proj ⟨z, hzp⟩ = c.1 := by
      refine P.edge_ident.emb.injective ?_
      rw [P.edge_ident.proj_eq ⟨z, hzp⟩]
      exact hzf
    have hzV : z ∈ P.edge.restrictParent P.cut.edgeBaseOpen :=
      P.edge.mem_restrictParent_of hzp (by rw [hproj]; exact c.2)
    refine ⟨⟨z, hzV⟩, ⟨Subtype.ext hproj, ?_⟩, rfl⟩
    have h1 : P.cut.edgeHeight ⟨z, hzV⟩ = C.heightRatio z := P.edge_height _
    change P.cut.edgeHeight ⟨z, hzV⟩ ≤ P.stageGeometry.edge.level
    rw [h1, hlev]
    exact hz.2
  · rintro ⟨x, ⟨hxc, hxh⟩, rfl⟩
    have hxpar : (x : W.Carrier) ∈ P.edge.parent := P.edge.restrictParent_le _ x.2
    have hxp : (x : W.Carrier) ∈ dec.bases.edgeParent := by
      rw [← P.edge_ident.parent_eq]
      exact hxpar
    have h1 : P.cut.edgeHeight x = C.heightRatio (x : W.Carrier) := P.edge_height _
    refine ⟨?_, ?_⟩
    · rw [hcut]
      refine ⟨hxp, ?_⟩
      have : P.cut.edgeHeight x ≤ 4 * Δ := hlev ▸ hxh
      rwa [h1] at this
    · change C.stageMap 1 (x : W.Carrier) = P.ιedge c.1
      have h2 : P.ιedge (P.edge.proj ⟨x, hxpar⟩) = C.stageMap 1 (x : W.Carrier) :=
        P.edge_ident.proj_eq ⟨x, hxpar⟩
      rw [← h2]
      have h3 : (P.stageGeometry.edge.restrictProj P.cut.edgeBaseOpen x : P.edge.Base) =
          c.1 := congrArg Subtype.val hxc
      exact congrArg P.ιedge h3

theorem BoundaryStageGeometryOfBufferedDecomposition.edge_fibre_disk :
    ∀ c : P.cut.edgeBaseOpen, ∃ φ : ClosedCell 2 → W.Carrier,
      IsSmoothEmbedding (𝓡∂ 2) W.model ∞ φ ∧
        range φ = Subtype.val '' {x : P.cut.edgeSource |
          P.stageGeometry.edge.restrictProj P.cut.edgeBaseOpen x = c ∧
            P.cut.edgeHeight x ≤ P.stageGeometry.edge.level} := by
  intro c
  have hy : P.ιedge c.1 ∈ dec.bases.base 1 := P.edge_range ⟨c.1, rfl⟩
  obtain ⟨σ, φ, O, h0, -, hσe, -, -, -, hφ, hrange, hf, -⟩ := dec.fibres.edge_chart _ hy
  refine ⟨fun z => φ (0, z), ?_, ?_⟩
  · have hr : range φ ⊆ (W.interior : Set W.Carrier) := by
      rintro _ ⟨p, rfl⟩
      have hp : φ p ∈ dec.bases.source 1 := by
        have : φ p ∈ range φ := mem_range_self p
        rw [hrange] at this
        exact this.1
      rw [dec.bases.parent.edgeParent_cut] at hp
      have : φ p ∈ P.edge.parent := by
        rw [← SetLike.mem_coe, P.edge_ident.parent_eq]
        exact hp.1
      exact P.edge.parent_interior this
    cases W with
    | mk k C o =>
      cases k
      · exact isSmoothEmbedding_slice_of_isSmoothEmbedding_prod hφ
      · exact isSmoothEmbedding_slice_of_isSmoothEmbedding_prod_halfSpace hφ hr
  · rw [← P.edge_fibre_eq c]
    exact range_slice_eq_fibre h0 hσe.injective hrange hf

end FibreDisk

end DifferentialGeometry.Geometry.Collapse
