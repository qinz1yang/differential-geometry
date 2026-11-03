module

public import DifferentialGeometry.Geometry.Fibration.StageChainSlimPieceFaces

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Ehresmann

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

section Final

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem slim_arc_end_kinds
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hKF : Disjoint (K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
      C.slimFacePoints)
    (hSD : C.slimPiece K₃.carrier = C.slimMap ⁻¹' D₃.carrier)
    (hdD : D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) =
      ((K₃.carrier \
            Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
        (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
          C.slimFacePoints))
    (hfz : C.slimPiece K₃.carrier ∩ frontier C.zeroUnion =
      C.slimMap ⁻¹' (K₃.carrier ∩ C.slimFacePoints))
    (hfp : frontier (C.slimPiece K₃.carrier) = C.slimMap ⁻¹' (D₃.carrier \
      Subtype.val '' interior (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)))
    (k : Fin D₃.m) {y : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hy : y ∈ ({D₃.arc k 0, D₃.arc k 1} :
      Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))) :
    (y ∈ C.slimFacePoints ∧
        y ∈ Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∧
        C.slimMap ⁻¹' {y} ⊆ C.slimPiece K₃.carrier ∩ frontier C.zeroUnion) ∨
      (y ∈ K₃.carrier \
          Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∧
        y ∈ Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs) ∧
        C.slimMap ⁻¹' {y} ⊆ frontier (C.slimPiece K₃.carrier) ∧
        Disjoint (C.slimMap ⁻¹' {y}) (frontier C.zeroUnion)) := by
  have hyb : y ∈ D₃.carrier \ Subtype.val '' interior
      (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) := by
    rw [D₃.relFrontier_eq]
    exact mem_iUnion.mpr ⟨k, hy⟩
  have hyD : y ∈ D₃.carrier := hyb.1
  have hpiece : C.slimMap ⁻¹' {y} ⊆ C.slimPiece K₃.carrier := fun x hx => by
    rw [hSD]
    have hxy : C.slimMap x = y := hx
    simp only [mem_preimage, hxy]
    exact hyD
  have hyb' := hyb
  rw [hdD] at hyb'
  rcases hyb' with hfree | hzero
  · refine Or.inr ⟨hfree.1, hfree.2, ?_, ?_⟩
    · intro x hx
      rw [hfp]
      have hxy : C.slimMap x = y := hx
      simp only [mem_preimage, hxy]
      exact hyb
    · refine disjoint_left.mpr fun x hx hxz => ?_
      have hxm : x ∈ C.slimPiece K₃.carrier ∩ frontier C.zeroUnion :=
        ⟨hpiece hx, hxz⟩
      rw [hfz] at hxm
      have hxy : C.slimMap x = y := hx
      have h2 : y ∈ K₃.carrier ∩ C.slimFacePoints := hxy ▸ hxm
      exact disjoint_left.mp hKF hfree.1 h2.2
  · refine Or.inl ⟨hzero.2, hzero.1, ?_⟩
    intro x hx
    refine ⟨hpiece hx, ?_⟩
    have hxy : C.slimMap x = y := hx
    have hyK : y ∈ K₃.carrier := by
      obtain ⟨hxB, O, -, hxO, hOK⟩ :=
        DifferentialGeometry.Topology.mem_image_interior_preimage_val_iff.mp hzero.1
      exact hOK ⟨hxO, hxB⟩
    have hxm : x ∈ C.slimMap ⁻¹' (K₃.carrier ∩ C.slimFacePoints) :=
      ⟨hxy ▸ hyK, hxy ▸ hzero.2⟩
    rw [← hfz] at hxm
    exact hxm.2

theorem slim_piece_facts
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hD : D₃.carrier = K₃.carrier ∩ C.slimC3)
    (hKs : C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
    (hKF : Disjoint (K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
      C.slimFacePoints)
    (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs))) :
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
      C.slimPiece K₃.carrier ∩ frontier C.zeroUnion =
        ⋃ k ∈ {k : P.zero.finite_centres.toFinset |
            (frontier (zspDomain P.toLocalChartFamily P.zero k C.E) ∩
              C.slimPiece K₃.carrier).Nonempty},
          frontier (zspDomain P.toLocalChartFamily P.zero k C.E) ∧
      frontier (C.slimPiece K₃.carrier) = C.slimMap ⁻¹' (D₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)) := by
  obtain ⟨-, hbd⟩ := C.slim_boundary_eq hεr
  have hreg' : K₃.carrier ∩ C.slimC3 ⊆ closure (Subtype.val '' interior
      (Subtype.val ⁻¹' (K₃.carrier ∩ C.slimC3) : Set C.slimBs)) := hD ▸ hDreg
  obtain ⟨hSeq, hSc, hreg, himg, hcollar, hfaces, -⟩ :=
    C.slimPiece_spec hεr K₃.isCompact_carrier K₃.subset_base
      (subset_union_right.trans hKs) hreg'
  obtain ⟨-, -, h3, h4⟩ := C.slim_piece_frontier_eq hεr K₃.isCompact_carrier K₃.subset_base hKF
  rw [hbd] at h4
  have hSD : C.slimPiece K₃.carrier = C.slimMap ⁻¹' D₃.carrier := by
    rw [hD]
    rfl
  have hfp : frontier (C.slimPiece K₃.carrier) = C.slimMap ⁻¹' (D₃.carrier \
      Subtype.val '' interior (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)) := by
    rw [h3, hD]
  exact ⟨hSD, hSeq, hSc, hreg, hD ▸ himg, hcollar, h4, hfaces, hfp⟩

theorem slim_piece_slab
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (K₃ : SmoothCompactOneDomain C.slimBs)
    (hKs : C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
    (hSeq : C.slimPiece K₃.carrier =
      (interior C.zeroUnion)ᶜ ∩ C.slimMap ⁻¹' K₃.carrier) :
    slimSlabCover P.toLocalChartAtlas ∩ (interior C.zeroUnion)ᶜ ⊆
      C.slimPiece K₃.carrier := by
  rintro p ⟨hp, hpM⟩
  rw [hSeq]
  refine ⟨hpM, ?_⟩
  have hw : C.slimMap p ∈ C.toChain.slimSlabImage := ⟨p, hp, rfl⟩
  obtain ⟨hwB, O, -, hwO, hOK⟩ :=
    DifferentialGeometry.Topology.mem_image_interior_preimage_val_iff.mp (hKs (Or.inl hw))
  exact hOK ⟨hwO, hwB⟩

theorem slim_piece_empty
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (Kb : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (h0 : P.slim.centres = ∅) : C.slimPiece Kb = ∅ := by
  obtain ⟨-, hC3B, -, -, -⟩ := C.slim_saturated hεr
  refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
  obtain ⟨i, -⟩ := mem_iUnion.mp (hC3B hp.2).2
  have hi := (Set.Finite.mem_toFinset _).mp i.2
  exact (Set.eq_empty_iff_forall_notMem.mp h0) _ hi

end Final

end StageChainWithAdjustmentBound

section Consumer

end Consumer

end DifferentialGeometry.Geometry.Collapse
