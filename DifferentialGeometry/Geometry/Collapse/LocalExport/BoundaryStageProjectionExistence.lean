module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspBaseEquation
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryDecompositionSourceBufferedFive
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageProjectionFromCharts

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
theorem source_subset_interior (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (st : Fin 3) : dec.bases.source st ⊆ (W.interior : Set W.Carrier) := fun p hp =>
  mem_interior_of_distanceToBoundary_pos W g
    (lt_trans (ENNReal.ofReal_pos.2 (by norm_num)) (dec.fibres.source_buffered st hp))

include C in
theorem exists_circleStage (dec : BoundaryDecompositionSourceBufferedFive C.toChain) :
    ∃ (Q : SmoothSubmersion W 2)
      (ι : Q.Base → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
      StageIdentSrc Q (C.toChain.stageMap 0) ι (dec.bases.source 0) ∧
        range ι = dec.bases.base 0 := by
  refine exists_stageProj_of_charts (C.toChain.stageMap 0)
    (dec.bases.isOpen_source 0 (by decide)) (C.source_subset_interior dec 0)
    (dec.bases.base 0) (fun p _ => C.contMDiff_stageMap 0 p)
    (fun p hp => (dec.bases.image_eq 0) ▸ mem_image_of_mem _ hp) ?_ ?_
  · intro y hy
    obtain ⟨σ, φ, O, h0, hs, he, hi, hO, hr, -⟩ := dec.fibres.circle_chart y hy
    exact ⟨σ, O, h0, hs, he, hi, hO, hr⟩
  · intro p hp
    exact dec.bases.rank_eq 0 p hp

include C in
theorem exists_slimStage (dec : BoundaryDecompositionSourceBufferedFive C.toChain) :
    ∃ (Q : SmoothSubmersion W 1)
      (ι : Q.Base → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
      StageIdentSrc Q (C.toChain.stageMap 2) ι (dec.bases.source 2) ∧
        range ι = dec.bases.base 2 := by
  refine exists_stageProj_of_charts (C.toChain.stageMap 2)
    (dec.bases.isOpen_source 2 (by decide)) (C.source_subset_interior dec 2)
    (dec.bases.base 2) (fun p _ => C.contMDiff_stageMap 2 p)
    (fun p hp => (dec.bases.image_eq 2) ▸ mem_image_of_mem _ hp) ?_ ?_
  · intro y hy
    rcases dec.fibres.slim_chart y hy with h | h
    · obtain ⟨σ, φ, O, h0, hs, he, hi, hO, hr, -⟩ := h
      exact ⟨σ, O, h0, hs, he, hi, hO, hr⟩
    · obtain ⟨σ, φ, O, h0, hs, he, hi, hO, hr, -⟩ := h
      exact ⟨σ, O, h0, hs, he, hi, hO, hr⟩
  · intro p hp
    exact dec.bases.rank_eq 2 p hp

include C in
theorem exists_edgeStage (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (hint : dec.bases.edgeParent ⊆ (W.interior : Set W.Carrier)) :
    ∃ (E : EdgeHeightSubmersion W)
      (ι : E.Base → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)),
      StageIdentSrc E.toSmoothSubmersion (C.toChain.stageMap 1) ι dec.bases.edgeParent ∧
        range ι = dec.bases.base 1 ∧ (∀ x : E.parent, E.height x = C.toChain.heightRatio x) ∧
        E.level = 4 * Δ := by
  obtain ⟨Q, ι, hid, hr⟩ := exists_stageProj_of_charts (C.toChain.stageMap 1)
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
  exact ⟨E, ι, hid, hr, fun _ => rfl, rfl⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
