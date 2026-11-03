module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceInhabitants

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

theorem relInterior_subset_right {X : Type*} [TopologicalSpace X] (Y Z : Set X) :
    relInterior Y Z ⊆ Z := by
  rintro _ ⟨y, hy, rfl⟩
  exact (interior_subset hy : y ∈ Subtype.val ⁻¹' Z)

theorem relInterior_subset_left {X : Type*} [TopologicalSpace X] (Y Z : Set X) :
    relInterior Y Z ⊆ Y := by
  rintro _ ⟨y, -, rfl⟩
  exact y.2

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ
    W g δn n B oM} {Φ : BoundaryInteriorSlots S}

theorem BoundaryInteriorSlots.boundaryCoord_stageProj (Φ : BoundaryInteriorSlots S)
    (st : Fin 3) (i : Fin S.boundaryCollar.cusp.count)
    (x : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    augmentedBoundaryCoord i (Φ.stageProj st x) = augmentedBoundaryCoord i x := by
  have hmem : (Sum.inr i : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count) ∈ Φ.stageTagsAug st := by
    simp [BoundaryInteriorSlots.stageTagsAug]
  have h : Φ.stageProj st x (Sum.inr i) = x (Sum.inr i) := by
    simp [BoundaryInteriorSlots.stageProj, blockRestrict_apply, hmem]
  simp only [augmentedBoundaryCoord, h]

namespace BoundaryStageChain

variable {D : BoundaryAugmentedData S Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)

theorem Ψ_sub_mem_stageQ (st : Fin 3)
    (z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    C.Ψ st z - z ∈ Φ.stageQ st := by
  simp only [BoundaryStageChain.Ψ, BoundaryInteriorSlots.adjust, adjustmentMap_apply,
    add_sub_cancel_left]
  exact (Φ.stageQ st).smul_mem _ ((Φ.stageQ st).sub_mem
    ((Φ.stageQ st).starProjection_apply_mem _) ((Φ.stageQ st).starProjection_apply_mem _))

theorem cuspFront_saturated (st : Fin 3) (i : Fin S.boundaryCollar.cusp.count) {p q : W.Carrier}
    (hp : p ∈ C.cuspFront i) (hpq : C.stageMap st q = C.stageMap st p) :
    q ∈ C.cuspFront i := by
  have hJ : C.markerPair i q = C.markerPair i p := by
    have h := congrArg (augmentedBoundaryCoord i) hpq
    simp only [BoundaryStageChain.stageMap, Φ.boundaryCoord_stageProj] at h
    exact h
  change (9 / 10 : ℝ) ≤ (C.markerPair i q).2 ∧ (C.markerPair i q).1 = 40 * (C.markerPair i q).2
  rw [hJ]
  exact hp

end BoundaryStageChain

variable {D : BoundaryAugmentedData S Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}

theorem BoundaryInitialCoresSpec.isCompact_M₁ (ZC : BoundaryInitialCoresSpec C) :
    IsCompact ZC.M₁ :=
  isOpen_interior.isClosed_compl.isCompact

namespace BoundaryCompactSlimChoice

variable {Bs : BoundaryStageBases C} {ZC : BoundaryInitialCoresSpec C}
  (Kc : BoundaryCompactSlimChoice Bs ZC)

theorem cover : ZC.union ∪ C.cuspCores ∪ Kc.piece ∪ Kc.M₂ = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases h1 : x ∈ interior (ZC.union ∪ C.cuspCores)
  · exact Or.inl (Or.inl (interior_subset h1))
  · have hM₁ : x ∈ ZC.M₁ := h1
    by_cases h2 : x ∈ relInterior ZC.M₁ Kc.piece
    · exact Or.inl (Or.inr (relInterior_subset_right _ _ h2))
    · exact Or.inr ⟨hM₁, h2⟩

theorem M₂_eq_edgePiece_union_remainder : Kc.M₂ = Kc.edgePiece ∪ Kc.remainder := by
  refine Subset.antisymm (fun x hx => ?_) (union_subset (fun x hx => hx.1) fun x hx => hx.1)
  by_cases h : x ∈ relInterior Kc.M₂ Kc.edgePiece
  · exact Or.inl (relInterior_subset_right _ _ h)
  · exact Or.inr ⟨hx, h⟩

end BoundaryCompactSlimChoice

theorem emptyDecomposition_corollaries {D : BoundaryAugmentedData S S.emptySlots}
    (C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ)
    (hc : ∀ st, S.stageCentres st = ∅) (hF : Continuous S.boundaryOriginalMap)
    (hz0 : letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      letI := S.family.instMetricN
      letI := S.family.instChartedN
      letI := S.family.instMetricC
      S.family.zero.centres = ∅) :
    (C.emptyBoundaryDecomposition hc hF hz0).zero.union ∪ C.cuspCores ∪
        (C.emptyBoundaryDecomposition hc hF hz0).slim.piece ∪
        (C.emptyBoundaryDecomposition hc hF hz0).slim.M₂ = univ ∧
      IsCompact (C.emptyBoundaryDecomposition hc hF hz0).zero.M₁ ∧
      (C.emptyBoundaryDecomposition hc hF hz0).slim.M₂ =
        (C.emptyBoundaryDecomposition hc hF hz0).slim.edgePiece ∪
          (C.emptyBoundaryDecomposition hc hF hz0).slim.remainder :=
  ⟨(C.emptyBoundaryDecomposition hc hF hz0).slim.cover,
    (C.emptyBoundaryDecomposition hc hF hz0).zero.isCompact_M₁,
    (C.emptyBoundaryDecomposition hc hF hz0).slim.M₂_eq_edgePiece_union_remainder⟩

end DifferentialGeometry.Geometry.Collapse
