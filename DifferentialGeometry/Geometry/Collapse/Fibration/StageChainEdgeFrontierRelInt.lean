module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEdgeRimRelInt
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCornerRegular
public import DifferentialGeometry.Topology.Manifold.OneManifold.RegularValue
public import DifferentialGeometry.Topology.Ehresmann.ZeroDomainLocal

@[expose] public section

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

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithAdjustmentBound

section FrontierRelInt

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem exists_frontier_point_above
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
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
    {x : X} (hxF : x ∈ frontier (edgeCarrier C K₃)) (hxsrc : x ∈ C.edgeSource)
    (hxT : C.edgeHeightGlobal x = 4 * Δ) {O : Set X} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ z ∈ O, z ∈ frontier (edgeCarrier C K₃) ∧ 4 * Δ < C.edgeHeightGlobal z ∧
      z ∈ C.edgeSource := by
  let _ := A.edgeChartedSpace1
  have := A.edge_isManifold1.1
  obtain ⟨N, hN, hxN, hh, hhN, hzero, hdef, hdb⟩ :=
    C.edge_regular_data A hεr K₃ D₃ hD hKs hKF hDreg hdD ⟨x, hxsrc⟩ hxF
  have hT' : C.edgeHeight ⟨x, hxsrc⟩ = 4 * Δ := hxT
  have hrank := C.toStageChainWithPlanes.edge_corner_rank_raw A hΔ2 hc hϑ hε0 hε hγc hγc1 hβc1 hN hhN
    ⟨x, hxsrc⟩ hxN hT' hdb
  have hval := C.contMDiff_edgeValB A
  let Uo : TopologicalSpace.Opens C.edgeBaseOpens :=
    ⟨C.edgeValB ⁻¹' N, hN.preimage hval.continuous⟩
  have hc₀U : C.edgeProj ⟨x, hxsrc⟩ ∈ Uo := by
    change C.edgeValB (C.edgeProj ⟨x, hxsrc⟩) ∈ N
    rw [C.edgeValB_edgeProj]
    exact hxN
  have hb₀ : ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun cc => hh (C.edgeValB cc)) Uo :=
    hhN.contMDiffOn.comp hval.contMDiffOn (fun cc hcc => hcc)
  obtain ⟨U', hc₀U', hU'U, hreg'⟩ := DifferentialGeometry.Topology.Manifold.exists_nhds_mfderiv_ne_zero hc₀U hb₀ hdb
  have hproj := C.edgeProj_contMDiff A
  have hO₁ : IsOpen (Subtype.val '' (C.edgeProj ⁻¹' (U' : Set C.edgeBaseOpens)) :
      Set X) :=
    C.edgeSource.isOpen.isOpenMap_subtype_val _ (U'.isOpen.preimage hproj.continuous)
  have hxO₁ : x ∈ (Subtype.val '' (C.edgeProj ⁻¹' (U' : Set C.edgeBaseOpens)) : Set X) :=
    ⟨⟨x, hxsrc⟩, hc₀U', rfl⟩
  have hTg := C.contMDiff_edgeHeightGlobal
  have hF : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun y => hh (C.edgeBlockProj y)) x :=
    ((hhN.contDiffAt (hN.mem_nhds hxN)).contMDiffAt).comp x
      ((C.contMDiff_edgeBlockProj A) x)
  have hOs : O ∩ Subtype.val '' (C.edgeProj ⁻¹' (U' : Set C.edgeBaseOpens)) ∈ 𝓝 x :=
    (hO.inter hO₁).mem_nhds ⟨hxO, hxO₁⟩
  obtain ⟨p, hpOS, hpT, hpF0⟩ :=
    exists_above_level_of_submersion (T := C.edgeHeightGlobal)
      (F := fun y => hh (C.edgeBlockProj y)) (x := x) (c := 4 * Δ)
      (A := O ∩ Subtype.val '' (C.edgeProj ⁻¹' (U' : Set C.edgeBaseOpens)))
      hTg.contMDiffAt hF hrank hxT hzero hOs
  obtain ⟨hpO, p₁, hp₁U, rfl⟩ := hpOS
  have hpN : C.edgeBlockProj p₁.1 ∈ N := by
    rw [← C.edgeValB_edgeProj p₁]
    exact hU'U hp₁U
  obtain ⟨-, hFcomp⟩ := C.edge_descended_mfderiv A hN hhN
    (F := fun y => hh (C.edgeBlockProj y)) (fun _ => rfl) p₁ hpN
  have hsubm : Function.Surjective (mfderiv 𝓘(ℝ, E3) (𝓡 1) C.edgeProj p₁) :=
    C.edge_proj_submersion A p₁
  have hdF : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => hh (C.edgeBlockProj y)) p₁.1 ≠ 0 :=
    mfderiv_ne_zero_of_comp_eq_of_surjective C hFcomp hsubm (hreg' _ hp₁U)
  have hcl : p₁.1 ∈ closure {y | hh (C.edgeBlockProj y) < 0} := by
    simpa only [hpF0] using
      (DifferentialGeometry.Topology.Ehresmann.mem_closure_neg_of_mfderiv_ne_zero
        (I := 𝓘(ℝ, E3)) (h := fun y => hh (C.edgeBlockProj y)) hdF)
  have hW : IsOpen {y : X | C.edgeBlockProj y ∈ N} :=
    hN.preimage C.toStageChainWithPlanes.continuous_edgeBlockProj
  have hpM : p₁.1 ∈ edgeCarrier C K₃ := (hdef p₁.1 hpN).mpr hpF0.ge
  have hclM : p₁.1 ∈ closure ((edgeCarrier C K₃)ᶜ) :=
    mem_closure_compl_of_mem_closure_neg hW hpN hdef hcl
  exact ⟨p₁.1, hpO, mem_frontier_of_mem_closure_compl hpM hclM, hpT, p₁.2⟩
where
  exists_above_level_of_submersion
      {T F : X → ℝ} {x : X} {c : ℝ} {A : Set X}
      (hT : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ T x)
      (hF : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ F x)
      (hsurj : Function.Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ × ℝ)
        (fun y : X => (T y - c, F y)) x))
      (hTx : T x = c) (hFx : F x = 0) (hA : A ∈ 𝓝 x) :
      ∃ z ∈ A, c < T z ∧ F z = 0 := by
    have hΨ : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ × ℝ) 1
        (fun y : X => (T y - c, F y)) x :=
      ((hT.sub contMDiffAt_const).prodMk_space hF).of_le (by simp)
    have hmap_shift := map_nhds_eq_of_mfderiv_surjective_at hΨ hsurj
    have hmap : map (fun y : X => (F y, T y - c)) (𝓝 x) = 𝓝 (F x, T x - c) := by
      have heq : (fun y : X => (F y, T y - c)) =
          (Homeomorph.prodComm ℝ ℝ) ∘ (fun y : X => (T y - c, F y)) := rfl
      calc
        map (fun y : X => (F y, T y - c)) (𝓝 x)
            = map ((Homeomorph.prodComm ℝ ℝ) ∘
                fun y : X => (T y - c, F y)) (𝓝 x) := by rw [heq]
        _ = map (Homeomorph.prodComm ℝ ℝ)
              (map (fun y : X => (T y - c, F y)) (𝓝 x)) := map_map.symm
        _ = map (Homeomorph.prodComm ℝ ℝ) (𝓝 (T x - c, F x)) := by rw [hmap_shift]
        _ = 𝓝 ((Homeomorph.prodComm ℝ ℝ) (T x - c, F x)) :=
              (Homeomorph.prodComm ℝ ℝ).map_nhds_eq _
        _ = 𝓝 (F x, T x - c) := rfl
    obtain ⟨z, hzA, hzF, hzT⟩ :=
      exists_eq_and_gt_of_map_nhds_eq (F := F) (T := fun y => T y - c) hmap hA
    exact ⟨z, hzA, by linarith [hzT], by rw [hzF, hFx]⟩
  mem_closure_compl_of_mem_closure_neg {s W : Set X} {F : X → ℝ} {z : X}
      (hW : IsOpen W) (hzW : z ∈ W)
      (hdef : ∀ y : X, y ∈ W → (y ∈ s ↔ 0 ≤ F y))
      (hcl : z ∈ closure {y : X | F y < 0}) :
      z ∈ closure sᶜ := by
    refine closure_mono ?_ (hW.closure_inter ⟨hcl, hzW⟩)
    rintro y ⟨hy1, hy2⟩ hyS
    have h1 := (hdef y hy2).mp hyS
    exact absurd hy1 (not_lt.mpr h1)
  mem_frontier_of_mem_closure_compl {s : Set X} {z : X}
      (hz : z ∈ s) (hcl : z ∈ closure sᶜ) : z ∈ frontier s := by
    refine ⟨subset_closure hz, ?_⟩
    rw [interior_eq_compl_closure_compl]
    exact not_not.mpr hcl
  mfderiv_ne_zero_of_comp_eq_of_surjective
      (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
      [ChartedSpace (EuclideanSpace ℝ (Fin 1)) C.edgeBaseOpens]
      {F : X → ℝ} {base : C.edgeBaseOpens → ℝ}
      {p : C.edgeSource} {c : C.edgeBaseOpens}
      (hcomp : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F p.1 =
        (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) base c).comp
          (mfderiv 𝓘(ℝ, E3) (𝓡 1) C.edgeProj p))
      (hsurj : Function.Surjective (mfderiv 𝓘(ℝ, E3) (𝓡 1) C.edgeProj p))
      (hbase : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) base c ≠ 0) :
      mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F p.1 ≠ 0 := by
    intro h0
    apply hbase
    rw [hcomp] at h0
    ext w
    obtain ⟨v, rfl⟩ := hsurj w
    exact congrArg (fun L => L v) h0

abbrev edgeHorizontalDisks
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (K₃ : SmoothCompactOneDomain C.slimBs) : Set X :=
  frontier (edgeCarrier C K₃) ∩ Subtype.val '' {x : C.edgeSource | C.edgeHeight x ≤ 4 * Δ}

theorem mem_relInterior_horizontalDisks_iff
    {C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj}
    (A : SmoothStageBasis C.toChain)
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
    x ∈ Subtype.val '' interior (Subtype.val ⁻¹' (C.edgeHorizontalDisks K₃) :
      Set (frontier (edgeCarrier C K₃))) ↔
      x ∈ C.edgeHorizontalDisks K₃ ∧ C.edgeHeightGlobal x < 4 * Δ := by
  constructor
  · intro hx
    obtain ⟨hxF, O, hO, hxO, hOA⟩ := (mem_image_interior_preimage_val_iff).mp hx
    obtain ⟨-, x', hx'T, rfl⟩ := hOA ⟨hxO, hxF⟩
    refine ⟨⟨hxF, x', hx'T, rfl⟩, lt_of_le_of_ne hx'T fun heq => ?_⟩
    obtain ⟨z, hzO, hzF, hzT, -⟩ := C.exists_frontier_point_above A hεr hΔ2 hc hϑ hε0
      hε hγc hγc1 hβc1 K₃ D₃ hD hKs hKF hDreg hdD hxF x'.2 heq hO hxO
    obtain ⟨-, z', hz'T, rfl⟩ := hOA ⟨hzO, hzF⟩
    exact absurd hz'T (not_le.mpr hzT)
  · rintro ⟨⟨hxF, hxH⟩, hlt⟩
    refine (mem_image_interior_preimage_val_iff).mpr ⟨hxF, (C.edgeSource : Set X) ∩
      {z | C.edgeHeightGlobal z < 4 * Δ}, C.edgeSource.isOpen.inter
        (isOpen_lt C.toStageChainWithPlanes.continuous_edgeHeightGlobal continuous_const),
      ⟨?_, hlt⟩, ?_⟩
    · obtain ⟨x', -, rfl⟩ := hxH
      exact x'.2
    · rintro z ⟨⟨hzsrc, hzlt⟩, hzF⟩
      have hzle : C.edgeHeight ⟨z, hzsrc⟩ ≤ 4 * Δ := le_of_lt hzlt
      exact ⟨hzF, ⟨z, hzsrc⟩, hzle, rfl⟩

theorem frontier_inter_cutRemainder
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain)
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
    :
    frontier (edgeCarrier C K₃) ∩ C.toStageChainWithPlanes.outsideEdgeSetInterior K₃.carrier =
      frontier (edgeCarrier C K₃) \ Subtype.val '' interior
        (Subtype.val ⁻¹' (C.edgeHorizontalDisks K₃) : Set (frontier (edgeCarrier C K₃))) := by
  apply Set.ext
  intro x
  have hfrontier := mem_relInterior_horizontalDisks_iff (C := C) A hεr hΔ2 hc hϑ
    hε0 hε hγc hγc1 hβc1 hD hKs hKF hDreg hdD (x := x)
  constructor
  · rintro ⟨hxF, hx3⟩
    refine ⟨hxF, fun hrel => ?_⟩
    obtain ⟨⟨-, x', hx'T, hx'x⟩, hlt⟩ := hfrontier.mp hrel
    have hxE : x ∈ C.toStageChainWithPlanes.cutEdgeSet K₃.carrier :=
      ⟨hx3.1, hx'x ▸ C.mem_edgeRegion_of_source x'.2 hx'T⟩
    exact hx3.2 (C.mem_relInt_of_lt hΔ2 K₃ hxE hlt)
  · rintro ⟨hxF, hxnot⟩
    have hxM2 : x ∈ edgeCarrier C K₃ := (C.edge_face_data hεr K₃ D₃ hD hKs hKF hDreg hdD hxF).1
    refine ⟨hxF, hxM2, fun hrel => hxnot ?_⟩
    obtain ⟨hxE, hlt⟩ := (mem_relative_interior_iff (C := C) A hεr hΔ2 hc hϑ hε0 hε hγc hγc1 hβc1 hD hKs
      hKF hDreg hdD).mp hrel
    obtain ⟨hT, hsrc⟩ := C.cutEdgeSet_height_le hΔ2 K₃ hxE
    exact hfrontier.mpr ⟨⟨hxF, ⟨x, hsrc⟩, hT, rfl⟩, hlt⟩

end FrontierRelInt

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
