import DifferentialGeometry.Geometry.Fibration.StageChainEZeroFacesStandard
import DifferentialGeometry.Geometry.Fibration.StageChainSlimFullRow
import DifferentialGeometry.Geometry.Fibration.StageChainPieces
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.SlimBundle
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.StageChainSlimFullRow
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.StageChainSlimLoopCircle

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
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

namespace StageChainWithAdjustmentBound

section Slim

variable {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem slim_pieces
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hK : 5 ≤ K) (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hD : D₃.carrier = K₃.carrier ∩ C.slimC3)
    (hKs : C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
    (hKF : Disjoint (K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
      C.slimFacePoints)
    (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)))
    (hdD : D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) =
      ((K₃.carrier \ Subtype.val '' interior
            (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
        (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
          C.slimFacePoints)) :
    C.slimPiece K₃.carrier = C.slimMap ⁻¹' D₃.carrier ∧
      C.slimPiece K₃.carrier =
        (interior C.zeroUnion)ᶜ ∩ C.slimMap ⁻¹' K₃.carrier ∧
      IsCompact (C.slimPiece K₃.carrier) ∧
      closure (interior (C.slimPiece K₃.carrier)) = C.slimPiece K₃.carrier ∧
      C.slimMap '' C.slimPiece K₃.carrier = D₃.carrier ∧
      slimSlabCover P.toLocalChartAtlas ∩ (interior C.zeroUnion)ᶜ ⊆
        C.slimPiece K₃.carrier ∧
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
        Subtype.val '' interior (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)) ∧
      (P.slim.centres = ∅ → C.slimPiece K₃.carrier = ∅) ∧
      (∀ k : Fin D₃.m,
        (∃ F₀ : StandardWholeSurfaceFibre C.slimSubmersion (𝓡 2) ClosureSphere.{0}
            (D₃.arc k 0),
          Nonempty (WholeSurfaceIntervalProduct C.slimSubmersion (D₃.toRegularEmbeddedArc k) F₀)) ∨
        (∃ F₀ : StandardWholeSurfaceFibre C.slimSubmersion torusModel Torus
            (D₃.arc k 0),
          Nonempty (WholeSurfaceIntervalProduct C.slimSubmersion (D₃.toRegularEmbeddedArc k) F₀))) ∧
      (∀ k : Fin D₃.m, ∀ y ∈ ({D₃.arc k 0, D₃.arc k 1} :
          Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))),
        (y ∈ C.slimFacePoints ∧
            y ∈ Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∧
            C.slimMap ⁻¹' {y} ⊆ C.slimPiece K₃.carrier ∩ frontier C.zeroUnion) ∨
          (y ∈ K₃.carrier \
              Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∧
            y ∈ Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs) ∧
            C.slimMap ⁻¹' {y} ⊆ frontier (C.slimPiece K₃.carrier) ∧
            Disjoint (C.slimMap ⁻¹' {y}) (frontier C.zeroUnion))) ∧
      (∀ j : Fin D₃.l,
        C.slimMap ⁻¹' range (D₃.loop j) ⊆ interior (C.slimPiece K₃.carrier) ∧
        IsOpen (C.slimMap ⁻¹' range (D₃.loop j)) ∧
        IsCompact (C.slimMap ⁻¹' range (D₃.loop j)) ∧
        ∃ p : X → Circle,
          ContMDiffOn 𝓘(ℝ, E3) (𝓡 1) ∞ p (C.slimMap ⁻¹' range (D₃.loop j)) ∧
          (∀ x ∈ C.slimMap ⁻¹' range (D₃.loop j),
            Surjective (mfderiv 𝓘(ℝ, E3) (𝓡 1) p x)) ∧
          (∀ x ∈ C.slimMap ⁻¹' range (D₃.loop j), ∀ t : ℝ,
            p x = Circle.exp (2 * Real.pi * t) ↔ C.slimMap x = D₃.loop j t) ∧
          ((∃ F₀ : StandardWholeSurfaceFibre C.slimSubmersion (𝓡 2) ClosureSphere.{0}
              (D₃.loop j 0),
            range F₀.emb = {x | x ∈ C.slimMap ⁻¹' range (D₃.loop j) ∧ p x = 1}) ∨
          (∃ F₀ : StandardWholeSurfaceFibre C.slimSubmersion torusModel Torus
              (D₃.loop j 0),
            range F₀.emb = {x | x ∈ C.slimMap ⁻¹' range (D₃.loop j) ∧ p x = 1}))) ∧
    C.slimPiece K₃.carrier =
      (⋃ k : Fin D₃.m, C.slimMap ⁻¹' (D₃.arc k '' Icc 0 1)) ∪
        ⋃ j : Fin D₃.l, C.slimMap ⁻¹' range (D₃.loop j) ∧
    (∀ k : Fin D₃.m, IsCompact (C.slimMap ⁻¹' (D₃.arc k '' Icc 0 1))) ∧
    (∀ j : Fin D₃.l, IsCompact (C.slimMap ⁻¹' range (D₃.loop j))) ∧
    Pairwise (Disjoint on fun k : Fin D₃.m => C.slimMap ⁻¹' (D₃.arc k '' Icc 0 1)) ∧
    Pairwise (Disjoint on fun j : Fin D₃.l => C.slimMap ⁻¹' range (D₃.loop j)) ∧
    (∀ (k : Fin D₃.m) (j : Fin D₃.l), Disjoint (C.slimMap ⁻¹' (D₃.arc k '' Icc 0 1))
      (C.slimMap ⁻¹' range (D₃.loop j))) := by
  obtain ⟨hSD, hSeq, hSc, hreg, himg, hcollar, h4, hfaces, hfp⟩ :=
    C.slim_piece_facts hεr K₃ D₃ hD hKs hKF hDreg
  have hcont := C.continuous_slimMap
  have harcc : ∀ k : Fin D₃.m, IsCompact (C.slimMap ⁻¹' (D₃.arc k '' Icc 0 1)) := fun k =>
    ((isCompact_Icc.image_of_continuousOn (D₃.arc_smooth k).continuousOn).isClosed.preimage
      hcont).isCompact
  have hloopc : ∀ j : Fin D₃.l, IsCompact (C.slimMap ⁻¹' range (D₃.loop j)) := fun j => by
    refine (IsCompact.isClosed ?_ |>.preimage hcont).isCompact
    rw [← (D₃.loop_periodic j).image_Icc one_pos 0]
    exact isCompact_Icc.image (D₃.loop_smooth j).continuous
  refine ⟨hSD, hSeq, hSc, hreg, himg, C.slim_piece_slab K₃ hKs hSeq, hcollar, h4, hfaces,
    hfp, C.slim_piece_empty hεr K₃.carrier,
    fun k => C.slim_arc_product hK (D₃.toRegularEmbeddedArc k),
    fun k y hy => C.slim_arc_end_kinds K₃ D₃ hKF hSD hdD h4 hfp k hy,
    fun j => ⟨C.slim_loop_preimage_interior hK K₃ D₃ hSD j,
      C.slim_loop_circle hK D₃ j⟩, ?_, harcc, hloopc, ?_, ?_, ?_⟩
  · rw [hSD, D₃.carrier_eq, preimage_union, preimage_iUnion, preimage_iUnion]
  · intro k k' hkk
    exact (D₃.arc_disjoint hkk).preimage _
  · intro j j' hjj
    exact (D₃.loop_disjoint hjj).preimage _
  · intro k j
    exact (D₃.arc_loop_disjoint k j).preimage _

end Slim

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
