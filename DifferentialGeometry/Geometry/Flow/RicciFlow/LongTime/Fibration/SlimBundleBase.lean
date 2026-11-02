import DifferentialGeometry.Geometry.Fibration.CircleSlimFibreProperties
import DifferentialGeometry.Geometry.Fibration.SlimSubmersion
import DifferentialGeometry.Geometry.Fibration.SlimPieceBundle
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.SlimBundle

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

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem slim_bundle_row
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hK : 5 ≤ K) :
    type_of% (C.slim_row hK oM) ∧
    ∃ K₃ D₃ : SmoothCompactOneDomain C.slimBs,
      D₃.carrier = K₃.carrier ∩ C.slimC3 ∧
      C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∧
      Disjoint (K₃.carrier \
          Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
        C.slimFacePoints ∧
      D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)) ∧
      D₃.carrier \ Subtype.val '' interior (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) =
        ((K₃.carrier \
              Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
            Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
          (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
            C.slimFacePoints) ∧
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
        ⋃ k ∈ {k : P.zero.finite_centres.toFinset |
            (frontier (zspDomain P.toLocalChartFamily P.zero k C.E) ∩
              C.slimPiece K₃.carrier).Nonempty},
          frontier (zspDomain P.toLocalChartFamily P.zero k C.E) ∧
      (P.slim.centres = ∅ → C.slimPiece K₃.carrier = ∅) ∧
      (∀ k : Fin D₃.m,
        (∃ F₀ : StandardWholeSurfaceFibre C.slimSubmersion (𝓡 2) ClosureSphere.{0}
            (D₃.arc k 0),
          Nonempty (WholeSurfaceIntervalProduct C.slimSubmersion (D₃.toRegularEmbeddedArc k) F₀)) ∨
        (∃ F₀ : StandardWholeSurfaceFibre C.slimSubmersion torusModel Torus (D₃.arc k 0),
          Nonempty (WholeSurfaceIntervalProduct C.slimSubmersion (D₃.toRegularEmbeddedArc k) F₀))) ∧
      ∀ j : Fin D₃.l, ∀ t₀ ℓ : ℝ, ∀ hℓ : ℓ ∈ Ioo (0 : ℝ) 1,
        (∃ F₀ : StandardWholeSurfaceFibre C.slimSubmersion (𝓡 2) ClosureSphere.{0}
            ((D₃.loopArc j t₀ ℓ hℓ).toFun 0),
          Nonempty (WholeSurfaceIntervalProduct C.slimSubmersion
            (D₃.loopArc j t₀ ℓ hℓ) F₀)) ∨
        (∃ F₀ : StandardWholeSurfaceFibre C.slimSubmersion torusModel Torus
            ((D₃.loopArc j t₀ ℓ hℓ).toFun 0),
          Nonempty (WholeSurfaceIntervalProduct C.slimSubmersion
            (D₃.loopArc j t₀ ℓ hℓ) F₀)) := by
  refine ⟨C.slim_row hK oM, ?_⟩
  obtain ⟨K₃, D₃, hD, hKs, hdisj, hreg, hbd⟩ := C.exists_compact_slim_base_and_interior_domain hεr
  obtain ⟨-, hC3B, -, -, -⟩ := C.slim_saturated hεr
  obtain ⟨-, hI, -⟩ := C.toChain.slab_image
  have hKc := K₃.isCompact_carrier
  have hKB := K₃.subset_base
  have hKreg : K₃.carrier ∩ C.slimC3 ⊆ closure (Subtype.val '' interior
      (Subtype.val ⁻¹' (K₃.carrier ∩ C.slimC3) : Set C.slimBs)) := by
    rw [← hD]
    exact hreg
  obtain ⟨hSeq, hSc, hSreg, himg, hcollar, hfaces, -⟩ := C.slimPiece_spec hεr hKc hKB
    (subset_union_right.trans hKs) hKreg
  refine ⟨K₃, D₃, hD, hKs, hdisj, hreg, hbd, hSeq, hSc, hSreg, ?_, ?_, hcollar, hfaces,
    fun h0 => ?_, fun k => C.slim_arc_product hK (D₃.toRegularEmbeddedArc k),
    fun j t₀ ℓ hℓ => C.slim_arc_product hK (D₃.loopArc j t₀ ℓ hℓ)⟩
  · rw [himg, hD]
  · rintro p ⟨hp, hpM⟩
    rw [hSeq]
    refine ⟨hpM, ?_⟩
    have hw : C.slimMap p ∈ C.toChain.slimSlabImage := ⟨p, hp, rfl⟩
    obtain ⟨hwB, O, -, hwO, hOK⟩ :=
      DifferentialGeometry.Topology.mem_image_interior_preimage_val_iff.mp (hKs (Or.inl hw))
    exact hOK ⟨hwO, hwB⟩
  · refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨i, -⟩ := mem_iUnion.mp (hC3B hp.2).2
    have hi := (Set.Finite.mem_toFinset _).mp i.2
    exact (Set.eq_empty_iff_forall_notMem.mp h0) _ hi

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
