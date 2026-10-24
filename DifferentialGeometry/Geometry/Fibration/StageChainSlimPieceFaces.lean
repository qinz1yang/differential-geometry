import DifferentialGeometry.Geometry.Fibration.StageChainSlimPiece
import DifferentialGeometry.Topology.Maps.RelativeInteriorRemoval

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

attribute [local instance] LocalChartPackets.instMetricN LocalChartPackets.instChartedN
  LocalChartPackets.instMetricC

theorem relInterior_inter {Y : Type*} [TopologicalSpace Y] {Bs A B : Set Y} :
    Subtype.val '' interior (Subtype.val ⁻¹' (A ∩ B) : Set Bs) =
      Subtype.val '' interior (Subtype.val ⁻¹' A : Set Bs) ∩
        Subtype.val '' interior (Subtype.val ⁻¹' B : Set Bs) := by
  ext x
  simp only [DifferentialGeometry.Topology.mem_image_interior_preimage_val_iff, mem_inter_iff]
  constructor
  · rintro ⟨hx, O, hO, hxO, hOAB⟩
    exact ⟨⟨hx, O, hO, hxO, fun y hy => (hOAB hy).1⟩, ⟨hx, O, hO, hxO, fun y hy => (hOAB hy).2⟩⟩
  · rintro ⟨⟨hx, O, hO, hxO, hOA⟩, ⟨-, O', hO', hxO', hOB⟩⟩
    exact ⟨hx, O ∩ O', hO.inter hO', ⟨hxO, hxO'⟩,
      fun y hy => ⟨hOA ⟨hy.1.1, hy.2⟩, hOB ⟨hy.1.2, hy.2⟩⟩⟩

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace Gaf02ChainEJA

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : ChartPacketsWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem slim_boundary_eq
    (C : Gaf02ChainEJA P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    C.slimFacePoints ⊆ C.slimC3 ∧
      C.slimC3 \
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs) =
        C.slimFacePoints := by
  obtain ⟨hsatEq, -, -, -, hfront⟩ := C.slim_saturated hεr
  have hclk : ∀ k : P.zero.finite_centres.toFinset,
      IsClosed (zspDomain P.toLocalChartFamily P.zero k C.E) := fun k =>
    (C.toGaf02ChainE.zeroDomain_isCompact_and_defined hεr k).1.isClosed
  obtain ⟨hfrk, -⟩ := frontier_disjoint_iUnion
    (fun k : P.zero.finite_centres.toFinset => zspDomain P.toLocalChartFamily P.zero k C.E)
    hclk (fun k k' hkk => C.toGaf02ChainE.disjoint hεr hkk)
  have hFC : C.slimFacePoints ⊆ C.slimC3 := by
    intro w hw
    obtain ⟨k, q, ⟨hqF, hqU⟩, rfl⟩ := mem_iUnion.mp hw
    exact ⟨q, ⟨hfrk k hqF, hqU⟩, rfl⟩
  refine ⟨hFC, Subset.antisymm hfront fun w hw => ⟨hFC hw, fun hwi => ?_⟩⟩
  obtain ⟨k, q, ⟨hqF, hqU⟩, rfl⟩ := mem_iUnion.mp hw
  have hfr := (C.toGaf02ChainE.zeroDomain_isCompact_and_defined hεr k).2.2.1
  have hqF' : q ∈ zspFace P.toLocalChartFamily P.zero k C.E := hfr ▸ hqF
  obtain ⟨i, hY, hloc, hh, hne, h0⟩ := C.slim_face_chart hεr k hqF' hqU
  obtain ⟨-, -, -, -, -, -, O, hO, hFO, hOprop, -⟩ := C.toGaf02ChainE.zeroDomain_isCompact_and_defined hεr k
  obtain ⟨-, Or, hOr, hwOr, hOrC⟩ :=
    DifferentialGeometry.Topology.mem_image_interior_preimage_val_iff.mp hwi
  have hfib : C.slimMap ⁻¹' {C.slimMap q} ⊆ O := by
    rw [C.slim_face_fibre hεr k hqF hqU, hfr]
    exact hFO
  have hGc : IsClosed (C.slimMap '' Oᶜ) :=
    (hO.isClosed_compl.isCompact.image C.continuous_slimMap).isClosed
  have hqG : C.slimMap q ∉ C.slimMap '' Oᶜ := by
    rintro ⟨y, hy, hyq⟩
    exact hy (hfib hyq)
  have hdom : C.toChain.gaf07SlimCoord i q ∈ C.slimAtlas.dom i := by
    refine ⟨(hloc q hY).1, ?_⟩
    change C.slimParam i (C.toChain.gaf07SlimCoord i q) ∈
      gaf07SlimRatio P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartPackets
    rw [(hloc q hY).2]
    exact hqU.2
  have hψc : ContinuousAt (C.slimParam i) (C.toChain.gaf07SlimCoord i q) :=
    (C.slimAtlas.continuousOn_param i).continuousAt
      ((C.slimAtlas.isOpen_dom i).mem_nhds hdom)
  have hT : C.slimAtlas.dom i ∩ C.slimParam i ⁻¹' (Or ∩ (C.slimMap '' Oᶜ)ᶜ) ∈
      𝓝 (C.toChain.gaf07SlimCoord i q) := by
    refine Filter.inter_mem ((C.slimAtlas.isOpen_dom i).mem_nhds hdom)
      (hψc.preimage_mem_nhds ?_)
    rw [(hloc q hY).2]
    exact (hOr.inter hGc.isOpen_compl).mem_nhds ⟨hwOr, hqG⟩
  have hneg : ∃ t ∈ C.slimAtlas.dom i ∩
      C.slimParam i ⁻¹' (Or ∩ (C.slimMap '' Oᶜ)ᶜ),
      zspBaseFun P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k
        (C.slimParam i t) < 0 := by
    have hh' : DifferentiableAt ℝ (fun t => -zspBaseFun
        P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k (C.slimParam i t))
        (C.toChain.gaf07SlimCoord i q) := hh.neg
    have hne' : deriv (fun t => -zspBaseFun
        P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k (C.slimParam i t))
        (C.toChain.gaf07SlimCoord i q) ≠ 0 := by
      rw [deriv.fun_neg]
      exact neg_ne_zero.mpr hne
    obtain ⟨t, ht, hpos⟩ := exists_pos_near hh' hne' (by simp only [h0, neg_zero]) hT
    exact ⟨t, ht, by linarith⟩
  obtain ⟨t, ⟨htd, htO, htG⟩, htneg⟩ := hneg
  have htB : C.slimParam i t ∈ C.slimBs := C.slimAtlas.param_mem htd
  obtain ⟨y, ⟨hyM, hyU⟩, hyt⟩ := hOrC ⟨htO, htB⟩
  have hyO : y ∈ O := by
    by_contra hyO
    exact htG ⟨y, hyO, hyt⟩
  have hrc : ContinuousOn (fun z => ((C.E z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
      (C.E z (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) O := fun z hz =>
    ((hOprop z hz).2.1.continuousAt).continuousWithinAt
  have hry : ((C.E y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
      (C.E y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5 < 0 := by
    rw [← C.baseFun_slimMap k y, hyt]
    exact htneg
  have hopen := hrc.isOpen_inter_preimage hO (isOpen_Iio (a := (0 : ℝ)))
  have hyint : y ∈ interior (zspDomain P.toLocalChartFamily P.zero k C.E) := by
    rw [mem_interior]
    exact ⟨_, fun z hz => ((hOprop z hz.1).2.2).mpr (le_of_lt hz.2), hopen, hyO, hry⟩
  exact hyM (interior_mono (subset_iUnion (fun k : P.zero.finite_centres.toFinset =>
    zspDomain P.toLocalChartFamily P.zero k C.E) k) hyint)

theorem slim_piece_frontier_eq
    (C : Gaf02ChainEJA P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) {Kb : Set (BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²))}
    (hKc : IsCompact Kb) (hKB : Kb ⊆ C.slimBs)
    (hKF : Disjoint (Kb \ Subtype.val '' interior (Subtype.val ⁻¹' Kb : Set C.slimBs))
      C.slimFacePoints) :
    (Kb ∩ C.slimC3) \ Subtype.val '' interior
        (Subtype.val ⁻¹' (Kb ∩ C.slimC3) : Set C.slimBs) =
      ((Kb \ Subtype.val '' interior (Subtype.val ⁻¹' Kb : Set C.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
        (Subtype.val '' interior (Subtype.val ⁻¹' Kb : Set C.slimBs) ∩
          (C.slimC3 \
            Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs))) ∧
    Disjoint ((Kb \ Subtype.val '' interior (Subtype.val ⁻¹' Kb : Set C.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs))
      (Subtype.val '' interior (Subtype.val ⁻¹' Kb : Set C.slimBs) ∩
          (C.slimC3 \
            Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs))) ∧
    frontier (C.slimPiece Kb) = C.slimMap ⁻¹' ((Kb ∩ C.slimC3) \
      Subtype.val '' interior (Subtype.val ⁻¹' (Kb ∩ C.slimC3) : Set C.slimBs)) ∧
    C.slimPiece Kb ∩ frontier C.zeroUnion = C.slimMap ⁻¹' (Kb ∩
      (C.slimC3 \
        Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs))) := by
  obtain ⟨hsatEq, hC3B, -, -, -⟩ := C.slim_saturated hεr
  obtain ⟨hFC, hbd⟩ := C.slim_boundary_eq hεr
  have hfc : Continuous C.slimMap := C.continuous_slimMap
  have hUo : IsOpen (C.slimMap ⁻¹' C.slimBs) := C.isOpen_slimSource
  have hrel {W : Set X} (hWB : W ⊆ C.slimMap ⁻¹' C.slimBs)
      (hWo : IsOpen W) :
      ∃ O : Set (BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)),
        IsOpen O ∧ O ∩ C.slimBs = C.slimMap '' W :=
    C.slim_relOpen hWB hWo
  have hclk : ∀ k : P.zero.finite_centres.toFinset,
      IsClosed (zspDomain P.toLocalChartFamily P.zero k C.E) := fun k =>
    (C.toGaf02ChainE.zeroDomain_isCompact_and_defined hεr k).1.isClosed
  obtain ⟨-, hfrU⟩ := frontier_disjoint_iUnion
    (fun k : P.zero.finite_centres.toFinset => zspDomain P.toLocalChartFamily P.zero k C.E)
    hclk (fun k k' hkk => C.toGaf02ChainE.disjoint hεr hkk)
  set rK := Subtype.val '' interior (Subtype.val ⁻¹' Kb : Set C.slimBs) with hrK
  set rC := Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs) with hrC
  have hrKK : rK ⊆ Kb := fun x hx => by
    obtain ⟨hxB, O, -, hxO, hOK⟩ :=
      DifferentialGeometry.Topology.mem_image_interior_preimage_val_iff.mp hx
    exact hOK ⟨hxO, hxB⟩
  have hrCC : rC ⊆ C.slimC3 := fun x hx => by
    obtain ⟨hxB, O, -, hxO, hOK⟩ :=
      DifferentialGeometry.Topology.mem_image_interior_preimage_val_iff.mp hx
    exact hOK ⟨hxO, hxB⟩
  have hint : Subtype.val '' interior
      (Subtype.val ⁻¹' (Kb ∩ C.slimC3) : Set C.slimBs) = rK ∩ rC :=
    relInterior_inter
  have h1 : (Kb ∩ C.slimC3) \ Subtype.val '' interior
      (Subtype.val ⁻¹' (Kb ∩ C.slimC3) : Set C.slimBs) =
      ((Kb \ rK) ∩ rC) ∪ (rK ∩ (C.slimC3 \ rC)) := by
    rw [hint]
    ext x
    constructor
    · rintro ⟨⟨hxK, hxC⟩, hxn⟩
      by_cases hxr : x ∈ rK
      · exact Or.inr ⟨hxr, hxC, fun h => hxn ⟨hxr, h⟩⟩
      · refine Or.inl ⟨⟨hxK, hxr⟩, ?_⟩
        by_contra hxc
        exact Set.disjoint_left.mp hKF ⟨hxK, hxr⟩ (hbd ▸ ⟨hxC, hxc⟩ : x ∈ C.slimFacePoints)
    · rintro (⟨⟨hxK, hxr⟩, hxc⟩ | ⟨hxr, hxC, hxc⟩)
      · exact ⟨⟨hxK, hrCC hxc⟩, fun h => hxr h.1⟩
      · exact ⟨⟨hrKK hxr, hxC⟩, fun h => hxc h.2⟩
  have h2 : Disjoint ((Kb \ rK) ∩ rC) (rK ∩ (C.slimC3 \ rC)) :=
    Set.disjoint_left.mpr fun x hx hx' => hx.1.2 hx'.1
  have h3 : frontier (C.slimPiece Kb) = C.slimMap ⁻¹' ((Kb ∩ C.slimC3) \
      Subtype.val '' interior (Subtype.val ⁻¹' (Kb ∩ C.slimC3) : Set C.slimBs)) :=
    DifferentialGeometry.Topology.frontier_preimage_eq_preimage_relative_frontier (M := X)
      (Y := BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²))
      C.slimMap C.slimBs C.slimC3 Kb C.zeroUnion
      hfc hUo hKB hC3B hKc hsatEq (fun hW hWo => hrel hW hWo)
  have h4 : C.slimPiece Kb ∩ frontier C.zeroUnion =
      C.slimMap ⁻¹' (Kb ∩ (C.slimC3 \ rC)) := by
    rw [hbd]
    ext x
    constructor
    · rintro ⟨hxS, hxZ⟩
      rw [Gaf02ChainE.zeroUnion, hfrU] at hxZ
      obtain ⟨k, hk⟩ := mem_iUnion.mp hxZ
      exact ⟨hxS.1, mem_iUnion.mpr ⟨k, x, ⟨hk, hC3B hxS.2⟩, rfl⟩⟩
    · rintro ⟨hxK, hxF⟩
      obtain ⟨k, q, ⟨hqF, hqU⟩, hqx⟩ := mem_iUnion.mp hxF
      have hfib := C.slim_face_fibre hεr k hqF hqU
      have hxk : x ∈ frontier (zspDomain P.toLocalChartFamily P.zero k C.E) := by
        rw [← hfib]
        exact hqx.symm
      refine ⟨⟨hxK, hFC hxF⟩, ?_⟩
      rw [Gaf02ChainE.zeroUnion, hfrU]
      exact mem_iUnion.mpr ⟨k, hxk⟩
  exact ⟨h1, h2, h3, h4⟩

theorem slim_piece_frontier_eq_of_last_chart_family
    (C : Gaf02ChainEJA P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    ∃ K₃ : DifferentialGeometry.Topology.SmoothCompactOneDomain C.slimBs,
      C.toChain.slimSlabImage ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∧
      C.slimC3 \
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs) =
        C.slimFacePoints ∧
      C.slimFacePoints.Finite ∧
      (K₃.carrier ∩ C.slimC3) \ Subtype.val '' interior
          (Subtype.val ⁻¹' (K₃.carrier ∩ C.slimC3) : Set C.slimBs) =
        ((K₃.carrier \
              Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
            Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
          (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
            C.slimFacePoints) ∧
      frontier (C.slimPiece K₃.carrier) = C.slimMap ⁻¹'
        ((K₃.carrier ∩ C.slimC3) \ Subtype.val '' interior
          (Subtype.val ⁻¹' (K₃.carrier ∩ C.slimC3) : Set C.slimBs)) ∧
      C.slimPiece K₃.carrier ∩ frontier C.zeroUnion =
        C.slimMap ⁻¹' (K₃.carrier ∩ C.slimFacePoints) := by
  obtain ⟨K₃, hKs, hKF, -⟩ := C.exists_slim_piece hεr
  obtain ⟨-, hbd⟩ := C.slim_boundary_eq hεr
  obtain ⟨h1, -, h3, h4⟩ := C.slim_piece_frontier_eq hεr K₃.isCompact_carrier K₃.subset_base hKF
  rw [hbd] at h1 h4
  exact ⟨K₃, subset_union_left.trans hKs, hbd, (C.slim_face_points hεr).2, h1, h3,
    h4⟩

end Gaf02ChainEJA

end DifferentialGeometry.Geometry.Collapse
