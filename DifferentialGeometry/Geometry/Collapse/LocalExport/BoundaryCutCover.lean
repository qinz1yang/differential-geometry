module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroCuspFrontier
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLandingExitsOfBufferedDecomposition
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCornerPatch
public import DifferentialGeometry.Topology.RelativeInterior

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
  {dec : BoundaryDecompositionSourceBufferedFive C.toChain} {zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec}

theorem zeroCuspComplement_eq (zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec) :
    zeroCuspComplement zc.zero zc.cusp = C.toChain.zeroDomainCuspCoreInteriorComplement := by
  obtain ⟨σ, hσ⟩ := zc.zero_link
  have h1 : (⋃ i, range (zc.zero.piece i).map) = ⋃ k, C.toChain.actualZeroDomain k := by
    rw [← σ.surjective.iUnion_comp (fun k => C.toChain.actualZeroDomain k)]
    exact iUnion_congr fun i => (hσ i).1
  have h2 : (⋃ b, range (zc.cusp.piece b).map) = C.toChain.cuspCores :=
    iUnion_congr fun b => (zc.cusp_link b).1
  unfold zeroCuspComplement BoundaryStageChain.zeroDomainCuspCoreInteriorComplement
  rw [h1, h2]

include C in
theorem cutCover (P : BoundaryStageGeometryOfBufferedDecomposition zc) {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) : CutCoverFacts P.stageGeometry P.cut := by
  have hM1 := C.zeroCuspComplement_eq zc
  have hS : P.cut.slimSet = dec.slim.piece :=
    (stageSetSrc P.slim_ident P.cut.D₃).trans (by rw [P.cut_D₃]; rfl)
  have hE : P.cut.edgeSet = dec.slim.edgePiece :=
    (edgeSetSrc_of_stage P.edge_ident P.edge_height P.edge_level).trans
      P.edgePiece_eq.symm
  have hM2 : P.cut.M₂ = dec.slim.M₂ := by
    unfold CutChoice.M₂
    rw [hM1, hS]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext p
    simp only [mem_univ, iff_true]
    by_cases h1 : p ∈ interior ((⋃ i, range (zc.zero.piece i).map) ∪
        ⋃ b, range (zc.cusp.piece b).map)
    · exact Or.inl (Or.inl (interior_subset h1))
    · have hp1 : p ∈ zeroCuspComplement zc.zero zc.cusp := h1
      by_cases h2 : p ∈ P.cut.slimSet
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨hp1, fun hr => h2 ((relInterior_subset _ _ hr).2)⟩
  · rw [hS, hM1]
    rintro x ⟨hxX, -, hxD⟩
    have hq : x ∈ dec.bases.source 2 ∩ C.toChain.stageMap 2 ⁻¹' dec.bases.slimBaseDomain :=
      ⟨hxX, hxD⟩
    rw [dec.zero.slimSource_inter_preimage] at hq
    exact hq.1
  · rw [hE, hM2]
    exact inter_subset_left
  · intro i b
    obtain ⟨σ, hσ⟩ := zc.zero_link
    have h1 := (hσ i).1
    have h2 := (zc.cusp_link b).1
    change Disjoint (range (zc.zero.piece i).map) (range (zc.cusp.piece b).map)
    rw [h1, h2]
    exact (C.cuspCore_disjoint_actualZeroDomain hrd hrd4 hrdc hprem hθ b (σ i)).symm

include C in
theorem cut_slimSet_eq (P : BoundaryStageGeometryOfBufferedDecomposition zc) :
    P.cut.slimSet = dec.slim.piece :=
  (stageSetSrc P.slim_ident P.cut.D₃).trans (by rw [P.cut_D₃]; rfl)

include C in
theorem cut_edgeSet_eq (P : BoundaryStageGeometryOfBufferedDecomposition zc) :
    P.cut.edgeSet = dec.slim.edgePiece :=
  (edgeSetSrc_of_stage P.edge_ident P.edge_height P.edge_level).trans
    P.edgePiece_eq.symm

include C in
theorem cut_M₂_M₃_eq (P : BoundaryStageGeometryOfBufferedDecomposition zc) :
    P.cut.M₂ = dec.slim.M₂ ∧ P.cut.M₃ = dec.slim.remainder := by
  have hM2 : P.cut.M₂ = dec.slim.M₂ := by
    unfold CutChoice.M₂
    rw [C.zeroCuspComplement_eq zc, C.cut_slimSet_eq P]
    rfl
  refine ⟨hM2, ?_⟩
  unfold CutChoice.M₃
  rw [hM2, C.cut_edgeSet_eq P]
  rfl

include C in
theorem cut_saturation (P : BoundaryStageGeometryOfBufferedDecomposition zc)
    (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec) : P.cut.M₃ = P.cut.circleRegion := by
  rw [(C.cut_M₂_M₃_eq P).2]
  have hsat : dec.slim.remainder = dec.bases.source 0 ∩
      C.toChain.stageMap 0 ⁻¹' (C.toChain.stageMap 0 '' dec.slim.remainder) :=
    geom.pieces.2.2.2.2.2.2.1
  have h1 : P.cut.circleRegion = dec.bases.source 0 ∩
      C.toChain.stageMap 0 ⁻¹' (P.ιcircle '' P.cut.C₁) :=
    stageSetSrc P.circle_ident P.cut.C₁
  rw [h1, P.cut_C₁]
  exact hsat

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
