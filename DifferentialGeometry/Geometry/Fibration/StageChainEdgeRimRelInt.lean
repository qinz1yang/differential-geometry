import DifferentialGeometry.Geometry.Fibration.StageChainEdgeRimEFE

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Ehresmann

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

attribute [local instance] LocalChartPackets.instMetricN LocalChartPackets.instChartedN
  LocalChartPackets.instMetricC

theorem not_mem_relInt_of_exists {Y : Type*} [TopologicalSpace Y] {M₂ Ed : Set Y} {x : Y}
    (h : ∀ O : Set Y, IsOpen O → x ∈ O → ∃ p ∈ O, p ∈ M₂ ∧ p ∉ Ed) :
    x ∉ Subtype.val '' interior (Subtype.val ⁻¹' Ed : Set M₂) := by
  intro hx
  obtain ⟨-, O, hO, hxO, hOE⟩ := (mem_image_interior_preimage_val_iff).mp hx
  obtain ⟨p, hpO, hpM, hpE⟩ := h O hO hxO
  exact hpE (hOE ⟨hpO, hpM⟩)

private theorem not_mem_relInt_of_pair_nhds_JN74 {Y : Type*} [TopologicalSpace Y]
    {M₂ Ed N : Set Y} {x : Y} {T F : Y → ℝ} {a : ℝ}
    (hmap : Filter.map (fun y => (T y - a, F y)) (𝓝 x) = 𝓝 (T x - a, F x))
    (hTx : T x = a) (hFx : F x = 0) (hN : N ∈ 𝓝 x)
    (hdef : ∀ p ∈ N, F p = 0 → p ∈ M₂) (hsub : ∀ p ∈ Ed, T p ≤ a) :
    x ∉ Subtype.val '' interior (Subtype.val ⁻¹' Ed : Set M₂) := by
  refine not_mem_relInt_of_exists fun O hO hxO => ?_
  have himg : (fun y => (T y - a, F y)) '' (O ∩ N) ∈ 𝓝 (T x - a, F x) := by
    rw [← hmap]
    exact Filter.image_mem_map (inter_mem (hO.mem_nhds hxO) hN)
  have hx0 : (T x - a, F x) = (0, 0) := by
    rw [hTx, hFx, sub_self]
  rw [hx0] at himg
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp himg
  have hv : ((r / 2, 0) : ℝ × ℝ) ∈ Metric.ball ((0, 0) : ℝ × ℝ) r := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_pos (half_pos hr), abs_zero]
    exact max_lt (half_lt_self hr) hr
  obtain ⟨p, ⟨hpO, hpN⟩, hpΨ⟩ := hball hv
  have hp1 : T p - a = r / 2 := congrArg Prod.fst hpΨ
  have hp2 : F p = 0 := congrArg Prod.snd hpΨ
  refine ⟨p, hpO, hdef p hpN hp2, fun hpE => ?_⟩
  exact (not_lt_of_ge (hsub p hpE)) (sub_pos.mp (hp1.symm ▸ half_pos hr))

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace Gaf02ChainEJA

section RimRelInt

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : ChartPacketsWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem edgeRegion_eq
    (C : Gaf02ChainEJA P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj) :
    C.toGaf02ChainE.edgeRegion = C.toGaf02ChainE.cutQ 1 ⁻¹'
      (C.toChain.finalBase 1 ∩ edgeRatio P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections) ∩
      {p | C.edgeHeightGlobal p ≤ 4 * Δ} :=
  C.toGaf02ChainE.edgeBase_eq_heightSublevel

theorem cutEdgeSet_height_le
    (C : Gaf02ChainEJA P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hΔ2 : 2 ≤ Δ) (K₃ : SmoothCompactOneDomain C.slimBs) {p : X}
    (hp : p ∈ C.toGaf02ChainE.cutEdgeSet K₃.carrier) :
    C.edgeHeightGlobal p ≤ 4 * Δ ∧ p ∈ C.edgeSource := by
  have h2 : p ∈ C.toGaf02ChainE.edgeRegion := hp.2
  rw [C.edgeRegion_eq] at h2
  exact ⟨h2.2, C.toGaf02ChainE.mem_edgeSource hΔ2 h2.1.2 h2.2⟩

theorem mem_edgeRegion_of_source
    (C : Gaf02ChainEJA P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    {z : X} (hz : z ∈ C.edgeSource) (hT : C.edgeHeightGlobal z ≤ 4 * Δ) :
    z ∈ C.toGaf02ChainE.edgeRegion := by
  rw [C.edgeRegion_eq]
  exact ⟨⟨(C.edgeSource_mem hz).1, (C.edgeSource_mem hz).2⟩, hT⟩

theorem mem_edgeRegion_congr
    {C : Gaf02ChainEJA P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj}
    {x y : X} (h : C.toChain.E x = C.toChain.E y) :
    x ∈ C.toGaf02ChainE.edgeRegion ↔ y ∈ C.toGaf02ChainE.edgeRegion := by
  rw [C.edgeRegion_eq]
  obtain ⟨h1, h2⟩ := C.toChain.edgeRim_data_eq_of_E_eq h
  have hq : C.toGaf02ChainE.cutQ 1 x = C.toGaf02ChainE.cutQ 1 y := h1
  have hT : C.edgeHeightGlobal x = C.edgeHeightGlobal y := h2
  refine and_congr ?_ ?_
  · change C.toGaf02ChainE.cutQ 1 x ∈ (C.toChain.finalBase 1 ∩
        edgeRatio P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections) ↔
      C.toGaf02ChainE.cutQ 1 y ∈ (C.toChain.finalBase 1 ∩
        edgeRatio P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections)
    rw [hq]
  · change C.edgeHeightGlobal x ≤ 4 * Δ ↔ C.edgeHeightGlobal y ≤ 4 * Δ
    rw [hT]

theorem edge_rim_not_relInt
    (C : Gaf02ChainEJA P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasesOn74 C.toChain)
    (hεr : εr < 1 / 2) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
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
          C.slimFacePoints))
    {x : X} (hxE : x ∈ C.toGaf02ChainE.cutEdgeSet K₃.carrier)
    (hxT : C.edgeHeightGlobal x = 4 * Δ) :
    x ∉ Subtype.val '' interior (Subtype.val ⁻¹' (C.toGaf02ChainE.cutEdgeSet K₃.carrier) :
      Set (C.toGaf02ChainE.cutM2 K₃.carrier)) := by
  have hxM2 : x ∈ edgeM2 C K₃ := hxE.1
  obtain ⟨-, hxsrc⟩ := C.cutEdgeSet_height_le hΔ2 K₃ hxE
  have hsub : ∀ p ∈ C.toGaf02ChainE.cutEdgeSet K₃.carrier,
      C.edgeHeightGlobal p ≤ 4 * Δ := fun p hp => (C.cutEdgeSet_height_le hΔ2 K₃ hp).1
  by_cases hint : x ∈ interior (edgeM2 C K₃)
  · obtain ⟨k, hk⟩ := C.toGaf02ChainE.edge_coord_height_surj hΔ2 hc hϑ hε0 hε hγc hγc1 hβc1
      ⟨x, hxsrc⟩ hxT
    obtain ⟨v, -, hv⟩ := hk 0 1
    have hne : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) C.edgeHeightGlobal x ≠ 0 := by
      intro h0
      have h2 : mvfderiv 𝓘(ℝ, E3) C.edgeHeightGlobal x v =
          mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) C.edgeHeightGlobal x v := rfl
      rw [h2, h0] at hv
      exact zero_ne_one (α := ℝ) hv
    have hcl := mem_closure_pos_of_mfderiv_ne_zero (I := 𝓘(ℝ, E3)) hne
    refine not_mem_relInt_of_exists fun O hO hxO => ?_
    obtain ⟨p, ⟨hpO, hpI⟩, hpT⟩ := mem_closure_iff.mp hcl (O ∩ interior (edgeM2 C K₃))
      (hO.inter isOpen_interior) ⟨hxO, hint⟩
    refine ⟨p, hpO, interior_subset hpI, fun hpE => ?_⟩
    have h1 := hsub p hpE
    have h2 : 4 * Δ < C.edgeHeightGlobal p := hxT ▸ hpT
    exact (not_lt_of_ge h1) h2
  · have hfr : x ∈ frontier (edgeM2 C K₃) := ⟨subset_closure hxM2, hint⟩
    let _ := A.edgeChartedSpace1
    obtain ⟨N, hN, hxN, hh, hhN, hzero, hdef, hdb⟩ :=
      C.edge_regular_data A hεr K₃ D₃ hD hKs hKF hDreg hdD ⟨x, hxsrc⟩ hfr
    have hT' : C.edgeHeight ⟨x, hxsrc⟩ = 4 * Δ := hxT
    have hrank := C.toGaf02ChainE.edge_corner_rank_raw A hΔ2 hc hϑ hε0 hε hγc hγc1 hβc1 hN hhN
      ⟨x, hxsrc⟩ hxN hT' hdb
    have hTg := C.contMDiff_edgeHeightGlobal
    have hF : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun y => hh (C.edgeBlockProj y)) x :=
      ((hhN.contDiffAt (hN.mem_nhds hxN)).contMDiffAt).comp x
        ((C.contMDiff_edgeBlockProj A) x)
    have hΨ : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ × ℝ) 1
        (fun y : X => (C.edgeHeightGlobal y - 4 * Δ, hh (C.edgeBlockProj y))) x :=
      (((hTg.contMDiffAt.sub contMDiffAt_const).prodMk_space hF)).of_le (by simp)
    have hmap := map_nhds_eq_of_mfderiv_surjective_at hΨ hrank
    exact not_mem_relInt_of_pair_nhds_JN74 hmap hxT hzero
      ((hN.preimage C.toGaf02ChainE.continuous_edgeBlockProj).mem_nhds hxN)
      (fun p hpN hp0 => (hdef p hpN).mpr hp0.ge) hsub

theorem rim_mem_cutM3
    (C : Gaf02ChainEJA P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasesOn74 C.toChain)
    (hεr : εr < 1 / 2) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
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
          C.slimFacePoints))
    {x : X} (hxE : x ∈ C.toGaf02ChainE.cutEdgeSet K₃.carrier)
    (hxT : C.edgeHeightGlobal x = 4 * Δ) :
    x ∈ C.toGaf02ChainE.cutM3 K₃.carrier :=
  ⟨hxE.1, C.edge_rim_not_relInt A hεr hΔ2 hc hϑ hε0 hε hγc hγc1 hβc1 K₃ D₃ hD hKs hKF hDreg
    hdD hxE hxT⟩

theorem mem_relInt_of_lt
    (C : Gaf02ChainEJA P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hΔ2 : 2 ≤ Δ) (K₃ : SmoothCompactOneDomain C.slimBs) {x : X}
    (hxE : x ∈ C.toGaf02ChainE.cutEdgeSet K₃.carrier)
    (hlt : C.edgeHeightGlobal x < 4 * Δ) :
    x ∈ Subtype.val '' interior (Subtype.val ⁻¹' (C.toGaf02ChainE.cutEdgeSet K₃.carrier) :
      Set (C.toGaf02ChainE.cutM2 K₃.carrier)) := by
  obtain ⟨-, hxsrc⟩ := C.cutEdgeSet_height_le hΔ2 K₃ hxE
  refine (mem_image_interior_preimage_val_iff).mpr ⟨hxE.1, (C.edgeSource : Set X) ∩
    {z | C.edgeHeightGlobal z < 4 * Δ}, C.edgeSource.isOpen.inter
      (isOpen_lt C.toGaf02ChainE.continuous_edgeHeightGlobal continuous_const),
    ⟨hxsrc, hlt⟩, ?_⟩
  rintro z ⟨⟨hzsrc, hzlt⟩, hzM⟩
  exact ⟨hzM, C.mem_edgeRegion_of_source hzsrc (le_of_lt hzlt)⟩

theorem mem_relative_interior_iff
    {C : Gaf02ChainEJA P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj}
    (A : SmoothStageBasesOn74 C.toChain)
    (hεr : εr < 1 / 2) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    {K₃ D₃ : SmoothCompactOneDomain C.slimBs}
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
          C.slimFacePoints))
    {x : X} :
    x ∈ Subtype.val '' interior (Subtype.val ⁻¹' (C.toGaf02ChainE.cutEdgeSet K₃.carrier) :
      Set (C.toGaf02ChainE.cutM2 K₃.carrier)) ↔
      x ∈ C.toGaf02ChainE.cutEdgeSet K₃.carrier ∧ C.edgeHeightGlobal x < 4 * Δ := by
  constructor
  · intro hx
    obtain ⟨-, O, hO, hxO, hOA⟩ := (mem_image_interior_preimage_val_iff).mp hx
    have hxE : x ∈ C.toGaf02ChainE.cutEdgeSet K₃.carrier :=
      hOA ⟨hxO, ((mem_image_interior_preimage_val_iff).mp hx).1⟩
    refine ⟨hxE, lt_of_le_of_ne (C.cutEdgeSet_height_le hΔ2 K₃ hxE).1 fun heq => ?_⟩
    exact C.edge_rim_not_relInt A hεr hΔ2 hc hϑ hε0 hε hγc hγc1 hβc1 K₃ D₃ hD hKs hKF hDreg
      hdD hxE heq hx
  · rintro ⟨hxE, hlt⟩
    exact C.mem_relInt_of_lt hΔ2 K₃ hxE hlt

theorem cutM3_saturated
    (C : Gaf02ChainEJA P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasesOn74 C.toChain)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10)
    (hεr : εr < 1 / 2) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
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
          C.slimFacePoints))
    {x y : X} (hx : x ∈ C.toGaf02ChainE.cutM3 K₃.carrier) (hxX : x ∈ C.circleDomain)
    (hxy : C.toGaf02ChainE.cutQ 0 y = C.toGaf02ChainE.cutQ 0 x) :
    y ∈ C.toGaf02ChainE.cutM3 K₃.carrier := by
  have hπ0 : ∀ w, (gafStageQ P.toLocalChartFamily P.zero 0).starProjection w = w :=
    gafStageQ_zero_starProjection P.toLocalChartPackets
  have hE : C.toChain.E y = C.toChain.E x := by
    have h : (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E y) =
      (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E x) := hxy
    rwa [hπ0, hπ0] at h
  have hyX : y ∈ C.circleDomain := by
    obtain ⟨h1, h2⟩ := C.circleDomain_mem hxX
    refine C.mem_circleDomain_of_EFE ?_ ?_
    · rw [hE]
      exact h1
    · rw [hE]
      exact h2
  have hyM2 : y ∈ edgeM2 C K₃ :=
    C.circle_fibre_saturation hβ hd hεr K₃ D₃ hD hKs hKF hDreg hdD ⟨x, hxX⟩ ⟨y, hyX⟩
      (Subtype.ext (Subtype.ext hxy)) hx.1
  refine ⟨hyM2, fun hyr => hx.2 ?_⟩
  obtain ⟨hyE, hyT⟩ := (mem_relative_interior_iff (C := C) A hεr hΔ2 hc hϑ hε0 hε hγc hγc1 hβc1 hD hKs
    hKF hDreg hdD).mp hyr
  have hxE : x ∈ C.toGaf02ChainE.cutEdgeSet K₃.carrier :=
    ⟨hx.1, (mem_edgeRegion_congr (C := C) hE.symm).mpr hyE.2⟩
  have hxT : C.edgeHeightGlobal x < 4 * Δ := by
    have h2 : C.edgeHeightGlobal x = C.edgeHeightGlobal y :=
      (C.toChain.edgeRim_data_eq_of_E_eq hE.symm).2
    rw [h2]
    exact hyT
  exact C.mem_relInt_of_lt hΔ2 K₃ hxE hxT

end RimRelInt

end Gaf02ChainEJA

end DifferentialGeometry.Geometry.Collapse
