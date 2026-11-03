module

public import DifferentialGeometry.Geometry.Fibration.StageChainSlimBaseDomain

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithAdjustmentBound

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem closed_slim_component [ConnectedSpace X]
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (D : DifferentialGeometry.Topology.SmoothCompactOneDomain C.slimBs)
    (hDC : D.carrier ⊆ C.slimC3) (j : Fin D.l) :
    C.slimMap ⁻¹' range (D.loop j) = univ := by
  have hfc := C.continuous_slimMap
  obtain ⟨G, hG, hGB⟩ := D.loop_relOpen j
  have hsub : range (D.loop j) ⊆ D.carrier := by
    rw [D.carrier_eq]
    exact subset_union_of_subset_right (subset_iUnion (fun j => range (D.loop j)) j) _
  have hopen : IsOpen (C.slimMap ⁻¹' range (D.loop j)) := by
    have heq : C.slimMap ⁻¹' range (D.loop j) =
        C.slimMap ⁻¹' C.slimBs ∩ C.slimMap ⁻¹' G := by
      rw [← preimage_inter, inter_comm, hGB]
    rw [heq]
    exact C.isOpen_slimSource.inter (hG.preimage hfc)
  have hcpt : IsCompact (range (D.loop j)) := by
    rw [← (D.loop_periodic j).image_Icc one_pos 0]
    exact isCompact_Icc.image (D.loop_smooth j).continuous
  have hclosed : IsClosed (C.slimMap ⁻¹' range (D.loop j)) :=
    hcpt.isClosed.preimage hfc
  have hne : (C.slimMap ⁻¹' range (D.loop j)).Nonempty := by
    obtain ⟨p, -, hp⟩ := hDC (hsub ⟨0, rfl⟩)
    exact ⟨p, ⟨0, hp.symm⟩⟩
  rcases isClopen_iff.mp ⟨hclosed, hopen⟩ with h | h
  · exact absurd h hne.ne_empty
  · exact h

theorem exists_slim_piece_decomposition
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    ∃ K₃ D₃ : DifferentialGeometry.Topology.SmoothCompactOneDomain C.slimBs,
      D₃.carrier = K₃.carrier ∩ C.slimC3 ∧
      C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∧
      Disjoint (K₃.carrier \
          Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
        C.slimFacePoints ∧
      C.slimPiece K₃.carrier = C.slimMap ⁻¹' D₃.carrier ∧
      C.slimPiece K₃.carrier =
        (interior C.zeroUnion)ᶜ ∩ C.slimMap ⁻¹' K₃.carrier ∧
      IsCompact (C.slimPiece K₃.carrier) ∧
      closure (interior (C.slimPiece K₃.carrier)) = C.slimPiece K₃.carrier ∧
      C.slimMap '' C.slimPiece K₃.carrier = D₃.carrier ∧
      C.slimPiece K₃.carrier ∩ frontier (interior C.zeroUnion)ᶜ ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' C.slimPiece K₃.carrier :
          Set ↥(interior C.zeroUnion)ᶜ) ∧
      C.slimPiece K₃.carrier ∩ frontier C.zeroUnion =
        C.slimMap ⁻¹' (K₃.carrier ∩ C.slimFacePoints) ∧
      frontier (C.slimPiece K₃.carrier) = C.slimMap ⁻¹' (D₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)) ∧
      IsCompact ((interior C.zeroUnion)ᶜ \ Subtype.val '' interior
        (Subtype.val ⁻¹' C.slimPiece K₃.carrier : Set ↥(interior C.zeroUnion)ᶜ)) ∧
      C.zeroUnion ∪ C.slimPiece K₃.carrier ∪
        ((interior C.zeroUnion)ᶜ \ Subtype.val '' interior
          (Subtype.val ⁻¹' C.slimPiece K₃.carrier : Set ↥(interior C.zeroUnion)ᶜ)) =
        univ := by
  obtain ⟨K₃, D₃, hD, hKs, hKF, hDreg, -⟩ := C.exists_compact_slim_base_and_interior_domain hεr
  obtain ⟨-, hbd⟩ := C.slim_boundary_eq hεr
  have hreg' : K₃.carrier ∩ C.slimC3 ⊆ closure (Subtype.val '' interior
      (Subtype.val ⁻¹' (K₃.carrier ∩ C.slimC3) : Set C.slimBs)) := hD ▸ hDreg
  obtain ⟨hSeq, hSc, hreg, himg, hcollar, -, hM₂, hcov, -⟩ :=
    C.slimPiece_spec hεr K₃.isCompact_carrier K₃.subset_base
      (subset_union_right.trans hKs) hreg'
  obtain ⟨-, -, h3, h4⟩ := C.slim_piece_frontier_eq hεr K₃.isCompact_carrier K₃.subset_base hKF
  rw [hbd] at h4
  refine ⟨K₃, D₃, hD, hKs, hKF, by rw [hD]; rfl, hSeq, hSc, hreg, hD ▸ himg, hcollar, h4, ?_,
    hM₂, hcov⟩
  rw [h3, hD]

end StageChainWithAdjustmentBound

theorem exists_slim_piece_cover_of_connected [ConnectedSpace X] {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
    {cadj : ℝ}
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    ∃ K₃ D₃ : DifferentialGeometry.Topology.SmoothCompactOneDomain C.slimBs,
      D₃.carrier = K₃.carrier ∩ C.slimC3 ∧
      C.zeroUnion ∪ C.slimPiece K₃.carrier ∪
        ((interior C.zeroUnion)ᶜ \ Subtype.val '' interior
          (Subtype.val ⁻¹' C.slimPiece K₃.carrier : Set ↥(interior C.zeroUnion)ᶜ)) =
        univ ∧
      (0 < D₃.l → C.slimPiece K₃.carrier = univ) := by
  obtain ⟨K₃, D₃, hD, -, -, hSD, -, -, -, -, -, -, -, -, hcov⟩ := C.exists_slim_piece_decomposition hεr
  refine ⟨K₃, D₃, hD, hcov, fun hl => ?_⟩
  have hDC : D₃.carrier ⊆ C.slimC3 := by
    rw [hD]
    exact inter_subset_right
  have h := C.closed_slim_component D₃ hDC ⟨0, hl⟩
  rw [hSD]
  refine eq_univ_of_univ_subset fun x _ => ?_
  have hx : x ∈ C.slimMap ⁻¹' range (D₃.loop ⟨0, hl⟩) := by
    rw [h]
    exact mem_univ x
  refine (show range (D₃.loop ⟨0, hl⟩) ⊆ D₃.carrier from ?_) hx
  rw [D₃.carrier_eq]
  exact subset_union_of_subset_right (subset_iUnion (fun j => range (D₃.loop j)) _) _

end DifferentialGeometry.Geometry.Collapse
