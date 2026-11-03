module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceDecomposition
public import DifferentialGeometry.Topology.Maps.RelativeInteriorRemoval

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

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

theorem mem_relInterior_iff {X : Type*} [TopologicalSpace X] {Y Z : Set X} {x : X} :
    x ∈ relInterior Y Z ↔ x ∈ Y ∧ ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ O ∩ Y ⊆ Z :=
  mem_image_interior_preimage_val_iff

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Φ : BoundaryInteriorSlots S} {D : BoundaryAugmentedData S Φ} {Kj : ℕ}
  {Ξ Sg eg c cw : Fin 3 → ℝ} {bcut bder κ : ℝ}
  {C : BoundaryStageChain D Kj Ξ Sg eg c cw bcut bder κ}

theorem gafStageDim_ne_zero (st : Fin 3) : gafStageDim st ≠ 0 := by
  fin_cases st <;> simp [gafStageDim]

theorem ne_zero_of_finrank_range {E F : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] [TopologicalSpace F] [AddCommMonoid F] [Module ℝ F] (f : E →L[ℝ] F) {k : ℕ}
    (hk : k ≠ 0) (h : Module.finrank ℝ (LinearMap.range (f : E →ₗ[ℝ] F)) = k) : f ≠ 0 := by
  rintro rfl
  have hb : LinearMap.range ((0 : E →L[ℝ] F) : E →ₗ[ℝ] F) = ⊥ := by
    rw [LinearMap.range_eq_bot]
    rfl
  rw [hb, finrank_bot] at h
  exact hk h.symm

theorem BoundaryStageBases.continuousAt_stageMap (Bs : BoundaryStageBases C) {st : Fin 3}
    {p : W.Carrier} (hp : p ∈ Bs.source st) : ContinuousAt (C.stageMap st) p := by
  have hne : mvfderiv W.model (C.stageMap st) p ≠ 0 :=
    ne_zero_of_finrank_range _ (gafStageDim_ne_zero st) (Bs.rank_eq st p hp)
  by_contra hc
  have hnd : ¬ MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) (C.stageMap st) p :=
    fun h => hc h.continuousAt
  apply hne
  simp [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hnd]

theorem BoundaryStageBases.continuousOn_stageMap (Bs : BoundaryStageBases C) (st : Fin 3) :
    ContinuousOn (C.stageMap st) (Bs.source st) :=
  fun _ hp => (Bs.continuousAt_stageMap hp).continuousWithinAt

theorem BoundaryInitialCoresSpec.isClosed_M₁ (ZC : BoundaryInitialCoresSpec C) :
    IsClosed ZC.M₁ :=
  isOpen_interior.isClosed_compl

namespace BoundaryCompactSlimChoice

variable {Bs : BoundaryStageBases C} {ZC : BoundaryInitialCoresSpec C}
  (Kc : BoundaryCompactSlimChoice Bs ZC)

theorem K₃_subset_base : Kc.K₃ ⊆ Bs.base 2 :=
  iUnion_subset fun k => Kc.arc_subset_base k

theorem inter_slimBaseDomain_eq_image :
    Kc.K₃ ∩ Bs.slimBaseDomain ZC =
      C.stageMap 2 '' (ZC.M₁ ∩ (Bs.source 2 ∩ C.stageMap 2 ⁻¹' Kc.K₃)) := by
  ext y
  constructor
  · rintro ⟨hyK, p, ⟨hpM, hpX⟩, rfl⟩
    exact ⟨p, ⟨hpM, hpX, hyK⟩, rfl⟩
  · rintro ⟨p, ⟨hpM, hpX, hpK⟩, rfl⟩
    exact ⟨hpK, p, ⟨hpM, hpX⟩, rfl⟩

theorem isCompact_inter_slimBaseDomain : IsCompact (Kc.K₃ ∩ Bs.slimBaseDomain ZC) := by
  rw [Kc.inter_slimBaseDomain_eq_image]
  have hK : IsCompact (Bs.source 2 ∩ C.stageMap 2 ⁻¹' Kc.K₃) :=
    Bs.proper 2 Kc.K₃ Kc.K₃_subset_base Kc.isCompact_K₃
  exact (hK.inter_left ZC.isClosed_M₁).image_of_continuousOn
    ((Bs.continuousOn_stageMap 2).mono fun _ hp => hp.2.1)

theorem isCompact_piece : IsCompact Kc.piece :=
  Bs.proper 2 _ (inter_subset_left.trans Kc.K₃_subset_base)
    Kc.isCompact_inter_slimBaseDomain

theorem isClosed_piece : IsClosed Kc.piece :=
  Kc.isCompact_piece.isClosed

theorem isClosed_M₂ : IsClosed Kc.M₂ :=
  (isCompact_relative_interior_removal (ZC.union ∪ C.cuspCores) Kc.piece).isClosed

theorem isCompact_M₂ : IsCompact Kc.M₂ :=
  isCompact_relative_interior_removal (ZC.union ∪ C.cuspCores) Kc.piece

theorem relInterior_subset_piece : relInterior ZC.M₁ Kc.piece ⊆ Kc.piece := by
  intro x hx
  obtain ⟨hxM, O, -, hxO, hOS⟩ := mem_relInterior_iff.mp hx
  exact hOS ⟨hxO, hxM⟩

theorem M₂_subset_M₁ : Kc.M₂ ⊆ ZC.M₁ :=
  sdiff_subset

theorem piece_inter_frontier_subset :
    Kc.piece ∩ frontier ZC.M₁ ⊆ relInterior ZC.M₁ Kc.piece := by
  rintro x ⟨hxS, hxf⟩
  have hxX : x ∈ Bs.source 2 := hxS.1
  have hy : C.stageMap 2 x ∈ relInterior (Bs.base 2) Kc.K₃ :=
    Kc.faces_subset ⟨x, ⟨hxf, hxX⟩, rfl⟩
  obtain ⟨-, O, hO, hyO, hOK⟩ := mem_relInterior_iff.mp hy
  have hnhds : Bs.source 2 ∩ C.stageMap 2 ⁻¹' O ∈ 𝓝 x :=
    inter_mem ((Bs.isOpen_source 2 (by decide)).mem_nhds hxX)
      ((Bs.continuousAt_stageMap hxX).preimage_mem_nhds (hO.mem_nhds hyO))
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp hnhds
  have hxM : x ∈ ZC.M₁ := ZC.isClosed_M₁.frontier_subset hxf
  refine mem_relInterior_iff.mpr ⟨hxM, U, hU, hxU, ?_⟩
  rintro z ⟨hzU, hzM⟩
  have hzX : z ∈ Bs.source 2 := (hUsub hzU).1
  have hzB : C.stageMap 2 z ∈ Bs.base 2 := Bs.image_eq 2 ▸ mem_image_of_mem _ hzX
  exact ⟨hzX, hOK ⟨(hUsub hzU).2, hzB⟩, z, ⟨hzM, hzX⟩, rfl⟩

theorem piece_inter_M₂_subset :
    Kc.piece ∩ Kc.M₂ ⊆ frontier Kc.piece \ frontier ZC.M₁ := by
  rintro x ⟨hxS, hxM, hxrel⟩
  refine ⟨?_, fun hxf => hxrel (Kc.piece_inter_frontier_subset ⟨hxS, hxf⟩)⟩
  rw [Kc.isClosed_piece.frontier_eq]
  exact ⟨hxS, fun hint => hxrel (mem_relInterior_iff.mpr
    ⟨hxM, interior Kc.piece, isOpen_interior, hint, fun _ hy => interior_subset hy.1⟩)⟩

theorem frontier_M₁_diff_subset : frontier ZC.M₁ \ Kc.piece ⊆ frontier Kc.M₂ := by
  rintro x ⟨hxf, hxS⟩
  rw [ZC.isClosed_M₁.frontier_eq] at hxf
  rw [Kc.isClosed_M₂.frontier_eq]
  exact ⟨⟨hxf.1, fun hrel => hxS (Kc.relInterior_subset_piece hrel)⟩,
    fun hint => hxf.2 (interior_mono Kc.M₂_subset_M₁ hint)⟩

theorem frontier_M₂_subset :
    frontier Kc.M₂ ⊆ (frontier ZC.M₁ \ Kc.piece) ∪ (frontier Kc.piece \ frontier ZC.M₁) := by
  intro x hx
  rw [Kc.isClosed_M₂.frontier_eq] at hx
  obtain ⟨hxM₂, hxint⟩ := hx
  by_cases hxf₁ : x ∈ frontier ZC.M₁
  · exact Or.inl ⟨hxf₁, fun hxS => hxM₂.2 (Kc.piece_inter_frontier_subset ⟨hxS, hxf₁⟩)⟩
  · have hxint₁ : x ∈ interior ZC.M₁ := by
      by_contra h
      rw [ZC.isClosed_M₁.frontier_eq] at hxf₁
      exact hxf₁ ⟨hxM₂.1, h⟩
    by_cases hxS : x ∈ Kc.piece
    · exact Or.inr (Kc.piece_inter_M₂_subset ⟨hxS, hxM₂⟩)
    · exfalso
      apply hxint
      rw [mem_interior]
      refine ⟨interior ZC.M₁ ∩ Kc.pieceᶜ, fun y hy => ⟨interior_subset hy.1, fun hyrel =>
        hy.2 (Kc.relInterior_subset_piece hyrel)⟩,
        isOpen_interior.inter Kc.isClosed_piece.isOpen_compl, hxint₁, hxS⟩

theorem disjoint_faces :
    Disjoint (frontier ZC.M₁ \ Kc.piece) (frontier Kc.piece \ frontier ZC.M₁) :=
  Set.disjoint_left.mpr fun _ hx hx' => hx'.2 hx.1

end BoundaryCompactSlimChoice

end DifferentialGeometry.Geometry.Collapse
