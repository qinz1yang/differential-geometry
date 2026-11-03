module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import DifferentialGeometry.Geometry.Fibration.StageChainEZeroSaturation
public import DifferentialGeometry.Geometry.Fibration.StageChainSlimAtlas
public import DifferentialGeometry.Topology.Maps.SaturatedImage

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

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem deriv_ne_zero_of_eventuallyEq_comp {r g : M → ℝ} {h : ℝ → ℝ} {p : M}
    (hr : r =ᶠ[𝓝 p] h ∘ g) (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g p)
    (hh : DifferentiableAt ℝ h (g p)) (hne : mfderiv I 𝓘(ℝ, ℝ) r p ≠ 0) :
    deriv h (g p) ≠ 0 := by
  intro h0
  have hf0 : fderiv ℝ h (g p) = 0 :=
    ContinuousLinearMap.ext_ring (by rw [zero_apply]; exact h0)
  have hh' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) h (g p) 0 := by
    have := hh.hasFDerivAt.hasMFDerivAt
    rw [hf0] at this
    exact this
  have hc := (hh'.comp p hg.hasMFDerivAt).congr_of_eventuallyEq hr
  apply hne
  rw [hc.mfderiv]
  ext v
  rfl

theorem exists_isolated_zero {h : ℝ → ℝ} {t₀ : ℝ} (hh : DifferentiableAt ℝ h t₀)
    (hne : deriv h t₀ ≠ 0) :
    ∃ O : Set ℝ, IsOpen O ∧ t₀ ∈ O ∧ ∀ t ∈ O, h t = h t₀ → t = t₀ := by
  have hev := hh.hasDerivAt.eventually_ne (c := h t₀) hne
  obtain ⟨O, hO, ho, hsub⟩ := mem_nhdsWithin.mp hev
  refine ⟨O, hO, ho, fun t ht hht => ?_⟩
  by_contra hne'
  exact hsub ⟨ht, hne'⟩ hht

theorem exists_pos_near {h : ℝ → ℝ} {t₀ : ℝ} (hh : DifferentiableAt ℝ h t₀)
    (hne : deriv h t₀ ≠ 0) (h0 : h t₀ = 0) {T : Set ℝ} (hT : T ∈ 𝓝 t₀) :
    ∃ t ∈ T, 0 < h t := by
  have hs := hh.hasDerivAt.tendsto_slope
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hev : ∀ᶠ t in 𝓝[≠] t₀, slope h t₀ t < 0 := hs (gt_mem_nhds hneg)
    have hev2 : ∀ᶠ t in 𝓝[<] t₀, slope h t₀ t < 0 ∧ t ∈ T :=
      (hev.filter_mono (nhdsLT_le_nhdsNE t₀)).and (nhdsWithin_le_nhds hT)
    obtain ⟨t, ⟨hsl, htT⟩, htlt⟩ := (hev2.and self_mem_nhdsWithin).exists
    refine ⟨t, htT, ?_⟩
    rw [slope_def_field, h0, sub_zero] at hsl
    have hd : t - t₀ < 0 := by linarith [show t < t₀ from htlt]
    exact (div_neg_iff.mp hsl).elim (fun h1 => h1.1) (fun h1 => absurd h1.2 (not_lt.mpr hd.le))
  · have hev : ∀ᶠ t in 𝓝[≠] t₀, 0 < slope h t₀ t := hs (lt_mem_nhds hpos)
    have hev2 : ∀ᶠ t in 𝓝[>] t₀, 0 < slope h t₀ t ∧ t ∈ T :=
      (hev.filter_mono (nhdsGT_le_nhdsNE t₀)).and (nhdsWithin_le_nhds hT)
    obtain ⟨t, ⟨hsl, htT⟩, htgt⟩ := (hev2.and self_mem_nhdsWithin).exists
    refine ⟨t, htT, ?_⟩
    rw [slope_def_field, h0, sub_zero] at hsl
    have hd : 0 < t - t₀ := by linarith [show t₀ < t from htgt]
    exact (div_pos_iff.mp hsl).elim (fun h1 => h1.1) (fun h1 => absurd h1.2 (not_lt.mpr hd.le))

end Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

def zspBaseFun
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (k : P.zero.finite_centres.toFinset) :
    BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ :=
  fun y => ((y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 / (y (.inr (.inr (.inr (.inl k))))).snd -
    2 / 5

namespace StageChainWithPlanes

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz}

def slimMap (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    X → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
  fun p => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.toChain.E p)

def zeroUnion (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) : Set X :=
  ⋃ k : P.zero.finite_centres.toFinset, zspDomain P.toLocalChartFamily P.zero k C.E

def slimFacePoints (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  ⋃ k : P.zero.finite_centres.toFinset, C.slimMap ''
    (frontier (zspDomain P.toLocalChartFamily P.zero k C.E) ∩
      C.slimMap ⁻¹' C.slimBs)

def slimC3 (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  C.slimMap '' ((interior C.zeroUnion)ᶜ ∩ C.slimMap ⁻¹' C.slimBs)

theorem continuous_slimMap (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    Continuous C.slimMap :=
  (gafStageQ P.toLocalChartFamily P.zero 2).starProjection.continuous.comp
    C.toChain.stage_smooth.2.2.continuous

theorem baseFun_slimMap (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (k : P.zero.finite_centres.toFinset) (y : X) :
    zspBaseFun P k (C.slimMap y) =
      ((C.E y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
        (C.E y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5 :=
  (C.toChain.zero_base_function 2 k).1 y

theorem isCompact_zeroUnion (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hεr : εr < 1 / 2) :
    IsCompact C.zeroUnion :=
  isCompact_iUnion fun k => (C.zeroDomain_isCompact_and_defined hεr k).1

end StageChainWithPlanes

namespace StageChainWithAdjustmentBound

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {cadj : ℝ}

theorem slim_face_chart (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) (hεr : εr < 1 / 2)
    (k : P.zero.finite_centres.toFinset) {q : X}
    (hqF : q ∈ zspFace P.toLocalChartFamily P.zero k C.E)
    (hqU : C.slimMap q ∈ C.slimBs) :
    ∃ i : P.slim.finite_centres.toFinset, q ∈ slimChartDomain P.toLocalChartAtlas i ∧
      (∀ y ∈ slimChartDomain P.toLocalChartAtlas i,
        C.toChain.slimChartCoord i y ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∧
        C.slimParam i (C.toChain.slimChartCoord i y) = C.slimMap y) ∧
      DifferentiableAt ℝ (fun t => zspBaseFun P k (C.slimParam i t))
        (C.toChain.slimChartCoord i q) ∧
      deriv (fun t => zspBaseFun P k (C.slimParam i t))
        (C.toChain.slimChartCoord i q) ≠ 0 ∧
      zspBaseFun P k (C.slimParam i (C.toChain.slimChartCoord i q)) = 0 := by
  obtain ⟨i, hY, -, hloc⟩ := C.slim_chart_local hqU
  obtain ⟨O, -, hFO, hOprop, hdne⟩ :=
    (C.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k).2.2.2.2.2.2
  have hR : (0 : ℝ) < (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius :=
    (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  have h1 : 99 / 100 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius <
      (C.E q (.inr (.inr (.inr (.inl k))))).snd := (hOprop q (hFO hqF)).1
  have hvq : 0 < (C.E q (.inr (.inr (.inr (.inl k))))).snd := by
    linarith only [hR, h1]
  have hfq : C.slimParam i (C.toChain.slimChartCoord i q) = C.slimMap q :=
    (hloc q hY).2
  have hzero : zspBaseFun P k (C.slimMap q) = 0 := by
    rw [C.baseFun_slimMap k q, hqF.2, mul_div_assoc, div_self hvq.ne', mul_one, sub_self]
  have hbk : ContDiffAt ℝ ∞ (zspBaseFun P k) (C.slimMap q) :=
    zero_base_function_smooth (κ := GlobalBlockIndex P.toLocalChartFamily P.zero)
      (.inr (.inr (.inr (.inl k)))) (C.slimMap q) (by
        simp only [StageChainWithPlanes.slimMap, gafStageQ_starProjection_zeroTag P 2 k]
        exact hvq.ne')
  have hψ : DifferentiableAt ℝ (C.slimParam i) (C.toChain.slimChartCoord i q) :=
    ((C.slimParam_spec i).1.contDiffAt (isOpen_ball.mem_nhds (hloc q hY).1)).differentiableAt
      (by simp)
  have hh : DifferentiableAt ℝ (fun t => zspBaseFun P k (C.slimParam i t))
      (C.toChain.slimChartCoord i q) := by
    have hb' : DifferentiableAt ℝ (zspBaseFun P k)
        (C.slimParam i (C.toChain.slimChartCoord i q)) := by
      rw [hfq]
      exact hbk.differentiableAt (by simp)
    exact hb'.comp _ hψ
  have heq : (fun y => ((C.E y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
      (C.E y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) =ᶠ[𝓝 q]
      (fun t => zspBaseFun P k (C.slimParam i t)) ∘
        C.toChain.slimChartCoord i := by
    filter_upwards [(isOpen_slimChartDomain P.toLocalChartAtlas i).mem_nhds hY] with y hy
    exact ((congrArg (zspBaseFun P k) (hloc y hy).2).trans
      (C.baseFun_slimMap k y)).symm
  have hg : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (C.toChain.slimChartCoord i) q :=
    ((C.contMDiff_slimCoord i) q).mdifferentiableAt (by simp)
  refine ⟨i, hY, hloc, hh, ?_, ?_⟩
  · exact deriv_ne_zero_of_eventuallyEq_comp heq hg hh (hdne q hqF)
  · rw [hfq]
    exact hzero

theorem slim_fibre (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) (hεr : εr < 1 / 2)
    {w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw : w ∈ C.slimBs) :
    C.slimMap ⁻¹' {w} ⊆ interior C.zeroUnion ∨
      C.slimMap ⁻¹' {w} ⊆ (interior C.zeroUnion)ᶜ := by
  let F : Set X := C.slimMap ⁻¹' {w}
  let Z : P.zero.finite_centres.toFinset → Set X :=
    fun k => zspDomain P.toLocalChartFamily P.zero k C.E
  have hclk : ∀ k, IsClosed (Z k) := fun k =>
    (C.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k).1.isClosed
  obtain ⟨hfrk, hfrU⟩ := frontier_disjoint_iUnion Z hclk
    (fun k k' hkk => C.toStageChainWithPlanes.disjoint hεr hkk)
  obtain ⟨i, hi⟩ := mem_iUnion.mp hw.2
  have hcon : IsConnected F :=
    (C.toStageChainWithPlanes.slim_whole_fibre C.c_two_lt w hw.1 i hi.1 hi.2).2.2.2
  by_cases hmeet : ∃ k : P.zero.finite_centres.toFinset, (F ∩ frontier (Z k)).Nonempty
  · obtain ⟨k, p, hpF, hp⟩ := hmeet
    refine Or.inr fun q hq => hfrk k ?_
    have hpq := (show _ = w from hpF).trans (show _ = w from hq).symm
    exact (StageChainWithPlanes.face_saturated (Ĉ := C.toStageChainWithPlanes) (k := k) hεr 2
      hpq).mp hp
  · have hF : F ⊆ interior (⋃ k : P.zero.finite_centres.toFinset, Z k) ∪
        (closure (⋃ k : P.zero.finite_centres.toFinset, Z k))ᶜ := by
      intro x hx
      by_cases hxi : x ∈ interior (⋃ k : P.zero.finite_centres.toFinset, Z k)
      · exact Or.inl hxi
      · refine Or.inr fun hxc => ?_
        have hxf : x ∈ frontier (⋃ k : P.zero.finite_centres.toFinset, Z k) := ⟨hxc, hxi⟩
        rw [hfrU] at hxf
        obtain ⟨k, hk⟩ := mem_iUnion.mp hxf
        exact hmeet ⟨k, ⟨x, hx, hk⟩⟩
    rcases IsPreconnected.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
        (disjoint_compl_right_iff_subset.mpr interior_subset_closure) hF hcon.isPreconnected with
      h | h
    · exact Or.inl h
    · exact Or.inr (h.trans (compl_subset_compl.mpr interior_subset_closure))

theorem slim_saturated (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    (interior C.zeroUnion)ᶜ ∩ C.slimMap ⁻¹' C.slimBs =
        C.slimMap ⁻¹' C.slimBs ∩ C.slimMap ⁻¹' C.slimC3 ∧
      C.slimC3 ⊆ C.slimBs ∧
      IsClosed (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs) ∧
      C.slimBs \ C.slimMap '' C.zeroUnion ⊆
        Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs) ∧
      C.slimC3 \
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs) ⊆
        C.slimFacePoints := by
  have honto : ∀ w ∈ C.slimBs, ∃ p, C.slimMap p = w := by
    have honto' := fun (w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
        (hw : w ∈ C.slimBs) => C.toStageChainWithPlanes.slim_onto w hw.1
    intro w hw
    simpa only [StageChainWithPlanes.slimMap] using honto' w hw
  have h := DifferentialGeometry.Topology.relative_frontier_image_of_saturated_closed_union
    C.slimMap C.slimBs
    (fun k : P.zero.finite_centres.toFinset =>
      zspDomain P.toLocalChartFamily P.zero k C.E)
    (fun _ hw => C.slim_fibre hεr hw)
    ((C.isCompact_zeroUnion hεr).image C.continuous_slimMap).isClosed
    honto
    (IsClosedMap.restrictPreimage (Continuous.isClosedMap C.continuous_slimMap)
      C.slimBs)
    (fun k => (C.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k).1.isClosed)
  simpa only [StageChainWithPlanes.slimC3, StageChainWithPlanes.zeroUnion,
    StageChainWithPlanes.slimFacePoints] using h

end StageChainWithAdjustmentBound

section Final

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}

namespace StageChainWithAdjustmentBound

variable {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz oM}

theorem slim_face_fibre
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (k : P.zero.finite_centres.toFinset) {p : X}
    (hpF : p ∈ frontier (zspDomain P.toLocalChartFamily P.zero k C.E))
    (hpU : C.slimMap p ∈ C.slimBs) :
    C.slimMap ⁻¹' {C.slimMap p} =
      frontier (zspDomain P.toLocalChartFamily P.zero k C.E) := by
  have hfr := (C.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k).2.2.1
  have hsub : C.slimMap ⁻¹' {C.slimMap p} ⊆
      frontier (zspDomain P.toLocalChartFamily P.zero k C.E) :=
    C.toStageChainWithPlanes.whole_fibre hεr 2 k hpF
  refine Subset.antisymm hsub ?_
  rw [hfr] at hpF ⊢
  have hcon : IsConnected (zspFace P.toLocalChartFamily P.zero k C.E) :=
    ((C.toStageChainWithPlanes.zeroDomain_types hεr k).2.2.2 ⟨p, hpF⟩).2
  have : ConnectedSpace (zspFace P.toLocalChartFamily P.zero k C.E) :=
    isConnected_iff_connectedSpace.mp hcon
  set A : Set (zspFace P.toLocalChartFamily P.zero k C.E) :=
    Subtype.val ⁻¹' (C.slimMap ⁻¹' {C.slimMap p}) with hA
  have hAcl : IsClosed A :=
    (isClosed_singleton.preimage C.continuous_slimMap).preimage continuous_subtype_val
  have hAop : IsOpen A := by
    have hzero : ∀ {z : X}, z ∈ zspFace P.toLocalChartFamily P.zero k C.E →
        zspBaseFun P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k
          (C.slimMap z) = 0 := by
      intro z hz
      have hv : 0 < (C.E z (.inr (.inr (.inr (.inl k))))).snd := by
        have hR := (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
        linarith [hz.1, hR]
      rw [C.baseFun_slimMap k z, hz.2, mul_div_assoc, div_self hv.ne', mul_one, sub_self]
    refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
    have hxw : C.slimMap x.1 = C.slimMap p := hx
    have hxU : C.slimMap x.1 ∈ C.slimBs := by
      rw [hxw]
      exact hpU
    obtain ⟨i, hY, hloc, hh, hne, -⟩ := C.slim_face_chart hεr k x.2 hxU
    obtain ⟨O, hO, htO, hiso⟩ := exists_isolated_zero hh hne
    have hgc : Continuous (C.toChain.slimChartCoord i) :=
      (C.contMDiff_slimCoord i).continuous
    refine ⟨Subtype.val ⁻¹' (slimChartDomain P.toLocalChartAtlas i ∩
      C.toChain.slimChartCoord i ⁻¹' O), fun y hy => ?_,
      ((isOpen_slimChartDomain P.toLocalChartAtlas i).inter (hO.preimage hgc)).preimage
        continuous_subtype_val, ⟨hY, htO⟩⟩
    have hy0 : zspBaseFun P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k
        (C.slimParam i (C.toChain.slimChartCoord i y.1)) =
        zspBaseFun P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections k
          (C.slimParam i (C.toChain.slimChartCoord i x.1)) := by
      rw [(hloc y.1 hy.1).2, (hloc x.1 hY).2]
      exact (hzero y.2).trans (hzero x.2).symm
    have ht := hiso _ hy.2 hy0
    change C.slimMap y.1 = C.slimMap p
    calc C.slimMap y.1
        = C.slimParam i (C.toChain.slimChartCoord i y.1) :=
          ((hloc y.1 hy.1).2).symm
      _ = C.slimParam i (C.toChain.slimChartCoord i x.1) := by rw [ht]
      _ = C.slimMap x.1 := (hloc x.1 hY).2
      _ = C.slimMap p := hxw
  have hpA : (⟨p, hpF⟩ : zspFace P.toLocalChartFamily P.zero k C.E) ∈ A := rfl
  rcases isClopen_iff.mp ⟨hAcl, hAop⟩ with h | h
  · rw [h] at hpA
    exact absurd hpA (notMem_empty _)
  · intro y hy
    have : (⟨y, hy⟩ : zspFace P.toLocalChartFamily P.zero k C.E) ∈ A := by
      rw [h]
      exact mem_univ _
    exact this

theorem slim_face_points
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    (∀ k : P.zero.finite_centres.toFinset, (C.slimMap ''
      (frontier (zspDomain P.toLocalChartFamily P.zero k C.E) ∩
        C.slimMap ⁻¹' C.slimBs)).Subsingleton) ∧
      C.slimFacePoints.Finite := by
  have hsub : ∀ k : P.zero.finite_centres.toFinset, (C.slimMap ''
      (frontier (zspDomain P.toLocalChartFamily P.zero k C.E) ∩
        C.slimMap ⁻¹' C.slimBs)).Subsingleton := by
    rintro k _ ⟨p, ⟨hpF, hpU⟩, rfl⟩ _ ⟨q, ⟨hqF, -⟩, rfl⟩
    have h := C.slim_face_fibre hεr k hpF hpU
    have hq : q ∈ C.slimMap ⁻¹' {C.slimMap p} := by
      rw [h]
      exact hqF
    exact hq.symm
  exact ⟨hsub, finite_iUnion fun k => (hsub k).finite⟩

theorem slim_regular
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    C.slimC3 ⊆ closure
      (Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) := by
  obtain ⟨-, -, -, hrel, hfront⟩ := C.slim_saturated hεr
  intro w hw
  by_cases hwi : w ∈ Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)
  · exact subset_closure hwi
  obtain ⟨k, q, ⟨hqF, hqU⟩, rfl⟩ := mem_iUnion.mp (hfront ⟨hw, hwi⟩)
  have hfr := (C.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k).2.2.1
  have hqF' : q ∈ zspFace P.toLocalChartFamily P.zero k C.E := hfr ▸ hqF
  obtain ⟨i, hY, hloc, hh, hne, h0⟩ := C.slim_face_chart hεr k hqF' hqU
  obtain ⟨-, -, -, -, -, -, O, hO, hFO, hOprop, -⟩ := C.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k
  set Vn : Set X := O ∩ ⋂ l ∈ ({k}ᶜ : Set P.zero.finite_centres.toFinset),
    (zspDomain P.toLocalChartFamily P.zero l C.E)ᶜ with hVn
  have hVo : IsOpen Vn := hO.inter ((toFinite _).isOpen_biInter fun l _ =>
    (C.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr l).1.isClosed.isOpen_compl)
  have hfib : C.slimMap ⁻¹' {C.slimMap q} ⊆ Vn := by
    rw [C.slim_face_fibre hεr k hqF hqU, hfr]
    intro y hy
    refine ⟨hFO hy, mem_iInter₂.mpr fun l hl => ?_⟩
    have hyk : y ∈ zspDomain P.toLocalChartFamily P.zero k C.E :=
      (C.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k).1.isClosed.frontier_subset (hfr ▸ hy)
    exact Set.disjoint_left.mp (C.toStageChainWithPlanes.disjoint hεr
      (Ne.symm (show l ≠ k from hl))) hyk
  have hGc : IsClosed (C.slimMap '' Vnᶜ) :=
    (hVo.isClosed_compl.isCompact.image C.continuous_slimMap).isClosed
  have hqG : C.slimMap q ∉ C.slimMap '' Vnᶜ := by
    rintro ⟨y, hy, hyq⟩
    exact hy (hfib hyq)
  have hdom : C.toChain.slimChartCoord i q ∈ C.slimAtlas.dom i := by
    refine ⟨(hloc q hY).1, ?_⟩
    change C.slimParam i (C.toChain.slimChartCoord i q) ∈
      slimRatio P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas
    rw [(hloc q hY).2]
    exact hqU.2
  have hψc : ContinuousAt (C.slimParam i) (C.toChain.slimChartCoord i q) :=
    (C.slimAtlas.continuousOn_param i).continuousAt
      ((C.slimAtlas.isOpen_dom i).mem_nhds hdom)
  rw [_root_.mem_closure_iff]
  intro N hN hqN
  have hT : C.slimAtlas.dom i ∩ C.slimParam i ⁻¹' (N ∩ (C.slimMap '' Vnᶜ)ᶜ) ∈
      𝓝 (C.toChain.slimChartCoord i q) := by
    refine Filter.inter_mem ((C.slimAtlas.isOpen_dom i).mem_nhds hdom)
      (hψc.preimage_mem_nhds ?_)
    rw [(hloc q hY).2]
    exact (hN.inter hGc.isOpen_compl).mem_nhds ⟨hqN, hqG⟩
  obtain ⟨t, ⟨htd, htN, htG⟩, hpos⟩ := exists_pos_near hh hne h0 hT
  have htB : C.slimParam i t ∈ C.slimBs := C.slimAtlas.param_mem htd
  refine ⟨C.slimParam i t, htN, hrel ⟨htB, ?_⟩⟩
  rintro ⟨y, hyZ, hyt⟩
  have hyV : y ∈ Vn := by
    by_contra hyV
    exact htG ⟨y, hyV, hyt⟩
  obtain ⟨l, hl⟩ := mem_iUnion.mp hyZ
  have hlk : l = k := by
    by_contra hlk
    exact (mem_iInter₂.mp hyV.2 l hlk) hl
  subst hlk
  have hneg := ((hOprop y hyV.1).2.2).mp hl
  rw [← C.baseFun_slimMap l y] at hneg
  have hyt' : C.slimMap y = C.slimParam i t := hyt
  rw [hyt'] at hneg
  linarith

end StageChainWithAdjustmentBound

theorem slim_zero_face_structure
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    (∀ (k : P.zero.finite_centres.toFinset) (p : X),
      p ∈ frontier (zspDomain P.toLocalChartFamily P.zero k C.E) →
      C.slimMap p ∈ C.slimBs →
      C.slimMap ⁻¹' {C.slimMap p} =
        frontier (zspDomain P.toLocalChartFamily P.zero k C.E)) ∧
    C.slimFacePoints.Finite ∧
    (interior C.zeroUnion)ᶜ ∩ C.slimMap ⁻¹' C.slimBs =
      C.slimMap ⁻¹' C.slimBs ∩ C.slimMap ⁻¹' C.slimC3 ∧
    C.slimC3 ⊆ C.slimBs ∧
    IsClosed (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs) ∧
    C.slimC3 ⊆
      closure (Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∧
    C.slimC3 \
        Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs) ⊆
      C.slimFacePoints := by
  obtain ⟨h1, h2, h3, -, h5⟩ := C.slim_saturated hεr
  exact ⟨fun k p hp hpU => C.slim_face_fibre hεr k hp hpU,
    (C.slim_face_points hεr).2, h1, h2, h3, C.slim_regular hεr, h5⟩

end Final

end DifferentialGeometry.Geometry.Collapse
