module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainCircleCover
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEdgeInterior
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEdpHeightApplications
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeRimStructure
public import DifferentialGeometry.Geometry.Collapse.Fibration.ZeroExclusionFourPieceCover

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

section

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithPlanes

theorem rim_localization
    {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz} (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ : 2 ≤ Δ) {p : X}
    (hp : p ∈ {x | (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x) ∈
        Ĉ.toChain.finalBase 1 ∧
        ∃ k : L.edge.finite_centres.toFinset,
          9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x)) ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x))‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
            (.inr (.inr (.inl k)))
            ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x))} ∩
      ({x | L.edge.smoothing x / ρ x ≤ 7 / 20 * Δ} ∪ {x | 0 < Ĉ.toChain.scale x ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
          (Ĉ.toChain.E x)) / Ĉ.toChain.scale x ≤ 4 * Δ}))
    (hT4 : EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
      (Ĉ.toChain.E p)) / Ĉ.toChain.scale p = 4 * Δ) :
    ∃ k : L.toLocalChartFamily.edge.finite_centres.toFinset,
      p ∈ ball k.1 (100 * Δ * ρ k.1) ∧ |L.edge.coord k.1 p| < 5 * Δ ∧
        L.edge.smoothing p / ρ p < 5 * Δ ∧
        |EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector L.toLocalChartFamily L.zero k
          (Ĉ.toChain.E p)) / ρ k.1| < 4 * Δ := by
  obtain ⟨-, k, hv, hu⟩ := Ĉ.edgeBase_ratio hp
  have hV : p ∈ {x | L.edge.smoothing x / ρ x ≤ 7 / 20 * Δ} ∪ {x | 0 < Ĉ.toChain.scale x ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
        (Ĉ.toChain.E x)) / Ĉ.toChain.scale x ≤ 4 * Δ} :=
    Or.inr ⟨(Ĉ.toChain.scale_pos p).2, le_of_eq hT4⟩
  obtain ⟨hball, hη, ht, -⟩ := Ĉ.toChain.ratio_localization hΔ k hv hu hV
  have hmk : blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
      (.inr (.inr (.inl k))) (Ĉ.toChain.E p) = ρ k.1 :=
    Ĉ.edge_plateau k hball (by linarith)
      (by change L.edge.smoothing p / ρ p < 6 * Δ; linarith)
  have hrk := hρ k.1
  refine ⟨k, hball, by linarith, by linarith, ?_⟩
  rw [abs_div, abs_of_pos hrk, div_lt_iff₀ hrk]
  have h1 := EuclideanSpace.abs_proj_zero_le_norm (blockVectorCLM (V := fun _ : GlobalBlockIndex
    L.toLocalChartFamily L.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E p))
  rw [hmk] at hu
  exact lt_of_le_of_lt h1 hu

end StageChainWithPlanes

namespace StageChainWithAdjustmentBound

theorem rim_mem_X₁_of_circle_ball {cadj : ℝ}
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz} (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 3 / 4)
    {p a : X} (ha : a ∈ P.circle.centres) (hpa : dist p a < 2 * ρ a) :
    (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p) ∈
      C.toChain.finalBase 0 ∩ circleRatio P.toLocalChartAtlas :=
  C.circle_ball_mem_X₁ hγ hγ1 ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩ (mem_ball.mpr hpa)

end StageChainWithAdjustmentBound

end

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

theorem eventually_circle_saturation_row {Δ β₂ Λ₀ : ℝ} (hΔ : 100 ≤ Δ)
    (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 1000000) (hΛ₀ : 0 < Λ₀) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧ ∃ w₀ : ℝ, 0 < w₀ ∧
      ∀ w : ℝ, 0 < w → w < w₀ → w < 4 * Real.pi / 3 →
      ∀ (Y : ℕ → Type) [∀ i, MetricSpace (Y i)] [∀ i, ChartedSpace E3 (Y i)]
        [∀ i, IsManifold 𝓘(ℝ, E3) ∞ (Y i)] [∀ i, CompactSpace (Y i)]
        (gY : ∀ i, SmoothRiemannianMetric 𝓘(ℝ, E3) (Y i))
        (hmY : ∀ i a b, riemannianEDistOf (gY i) a b = ENNReal.ofReal (dist a b)),
      ∀ α : ℕ → ℝ, Tendsto α atTop atTop →
      (∀ i (p : Y i), ENNReal.ofReal (α i * firstVolumeScale (gY i) p (α i)⁻¹) ≤
        curvatureRadius (gY i) p) →
      ∀ᶠ i in atTop, ∀ (ρY : Y i → ℝ) (hρY : ∀ y, 0 < ρY y),
        (∀ p, firstVolumeScale (gY i) p w / 2 ≤ ρY p ∧
          ρY p ≤ 2 * firstVolumeScale (gY i) p (w / (2 * (1 + 2 * Λ₀⁻¹) ^ 3))) →
        ∀ (Λ : ℝ) (βY : ℕ → ℝ) (σs : ℝ) (K : ℕ)
          (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
          (oM : ManifoldOrientation 𝓘(ℝ, E3) (Y i) 3),
        βY 3 ≤ threeSplittingExclusionThreshold.{0, 0} → βY 2 < 1 / 1000000 →
        b < 1 / 1000000 → b ≤ η₀ → s < 1 / 1000000 → βY 1 ≤ η₀ → Lc ≤ Lmax →
        (hμ : μ ≤ 1 / 10 ^ 8) → (hτ : τ ≤ 1 / 10 ^ 8) → (hσc : σc ≤ 1 / 10 ^ 12) →
        μ * Δ < 1 / 10 ^ 4 → (hεr : εr < 1 / 2) → e ≤ 1 / 1000 →
        (h3βc : 3 * βc ≤ βY 2) → (hβ : βY 2 ≤ 1 / 10000000) → (hγ : 0 ≤ γ) → (hγ1 : γ ≤ 3 / 4) →
        (hd : γ + βY 2 < 1 / 10) →
        ∀ P : LocalChartFamilyWithZeroSublevelTypes (Y i) (gY i) (hmY i) ρY hρY Λ βY Δ σs K σc μ b s b' s' ε γc
          βc Lmax τ γ δ εr e T V vs ζ Λz oM,
        ∀ (Kj : ℕ) (Ξ Γ S eg c cw : Fin 3 → ℝ) (cadj : ℝ)
          (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw
            cadj),
        (hc : c 2 < 1 / 100000) →
        (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
          1 / 1000000) → (hε0 : 0 ≤ ε) → (hε : ε < 1) → (hb' : b * (1000 * Δ) ≤ 1) →
        (hγc : 0 < γc) → (hγc1 : γc ≤ 1 / 100) → (hβc1 : βc ≤ 1 / 100000) →
        ∀ A : SmoothStageBasis C.toChain,
        ∀ K₃ D₃ : SmoothCompactOneDomain C.slimBs,
          (hD : D₃.carrier = K₃.carrier ∩ C.slimC3) →
          (hKs : C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
            Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) →
          (hKF : Disjoint (K₃.carrier \
              Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
            C.slimFacePoints) →
          (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
            (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs))) →
          (hdD : D₃.carrier \ Subtype.val '' interior
              (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) =
            ((K₃.carrier \ Subtype.val '' interior
                  (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
                Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
              (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
                C.slimFacePoints)) →
          ∃ hcpt : IsCompact (C.edgeCarrier K₃ ∩
              Subtype.val '' {x : C.edgeSource | C.edgeHeight x ≤ 4 * Δ}),
            type_of% (C.circle_fibre_saturation hβ hd hεr K₃ D₃ hD hKs hKF hDreg hdD) ∧
            (∀ cc : C.edgeBaseOpens, type_of% (C.toStageChainWithPlanes.edge_rim_point
              (le_trans (by norm_num) hΔ) hc hϑ hε0 hε hμ hτ (hσc.trans (by norm_num)) hb' hγc
              hγc1 hβc1 cc)) ∧
            (∀ (c₀ : C.edgeBaseOpens) (hc₀ : c₀ ∈ frontier (C.edgeC2 K₃))
              (q₀ : C.edgeSource) (hq₀c : C.edgeProj q₀ = c₀)
              (hT : C.edgeHeight q₀ = 4 * Δ),
              ∃ hX₁ : q₀.1 ∈ C.circleDomain,
                type_of% (C.corner_data A hβ hd hεr (le_trans (by norm_num) hΔ) hc hϑ hε0 hε
                  hμ hτ (hσc.trans (by norm_num)) hb' hγc hγc1 hβc1 K₃ D₃ hD hKs hKF hDreg hdD
                  hcpt hc₀ q₀ hq₀c hT hX₁)) := by
  refine (eventually_edge_compact_domain_of_zero_excluded hΔ hβ₂ hβ₂1 hΛ₀).imp fun Lc h1 => h1.imp fun η₀ h2 =>
    ⟨h2.1, h2.2.1, ?_⟩
  have h3 := h2.2.2
  obtain ⟨w₀', hw₀', hrim⟩ := eventually_rim_points_mem_stratum_and_near_circle hΛ₀
  refine h3.elim fun w₀ h4 => ⟨min w₀ w₀', lt_min h4.1 hw₀', ?_⟩
  have htail := h4.2
  intro w hw hww hwc Y _ _ _ _ gY hmY α hα hstand
  have hww0 : w < w₀ := lt_of_lt_of_le hww (min_le_left _ _)
  have hww1 : w < w₀' := lt_of_lt_of_le hww (min_le_right _ _)
  filter_upwards [htail w hw hww0 hwc Y gY hmY α hα hstand,
    hrim w hw hww1 hwc Y gY hmY α hα hstand] with n hn hrn
  intro ρY hρY hwin Λ βY σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM hβ3 hβ2 hb
    hbη hs hβ1 hLmax hμ hτ hσc hμΔ hεr he h3βc hβ hγ hγ1 hd P Kj Ξ Γ S eg c cw cadj C hc hϑ hε0 hε
    hb' hγc hγc1 hβc1 A K₃ D₃ hD hKs hKF hDreg hdD
  have hΔ2 : 2 ≤ Δ := by linarith
  have hSeq : C.slimPiece K₃.carrier =
      (interior C.zeroUnion)ᶜ ∩ C.slimMap ⁻¹' K₃.carrier :=
    (C.slim_piece_facts hεr K₃ D₃ hD hKs hKF hDreg).2.1
  have hS' : ∀ q ∈ C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier, ∀ k (hk : k ∈ P.slim.centres),
      dist q k < 9 * Δ * ρY k → 10 * Δ ≤ |(P.slim.centre k hk).coord q| := fun q hq k hk hd =>
    C.toStageChainWithPlanes.slim_far_of_relint (fun w hw => hKs (Or.inl hw))
      (M₁ := (interior C.zeroUnion)ᶜ)
      (fun p hp hpK => by rw [hSeq]; exact ⟨hp, hpK⟩) hq hk hd
  have hM := hn ρY hρY hwin Λ βY σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM hβ3
    hβ2 hb hbη hs hβ1 hLmax hμ hτ hσc hμΔ hεr he P Kj Ξ Γ S eg c cw C.toStageChainWithPlanes
    C.zeroUnion (C.slimPiece K₃.carrier) (interior C.zeroUnion)ᶜ
    (C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier) rfl rfl rfl hS'
  have hcpt : IsCompact (C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier ∩
      Subtype.val '' {x : C.edgeSource | C.edgeHeight x ≤ 4 * Δ}) := by
    rw [C.toStageChainWithPlanes.edgePiece_eq hΔ2, hM.1]
    exact hM.2.1
  have hσc' : σc ≤ 1 / 1000 := hσc.trans (by norm_num)
  refine ⟨hcpt, C.circle_fibre_saturation hβ hd hεr K₃ D₃ hD hKs hKF hDreg hdD,
    fun cc => C.toStageChainWithPlanes.edge_rim_point hΔ2 hc hϑ hε0 hε hμ hτ hσc' hb' hγc hγc1 hβc1 cc,
    fun c₀ hc₀ q₀ hq₀c hT => ?_⟩
  have hX₁ : q₀.1 ∈ C.circleDomain := by
    have hR := C.toStageChainWithPlanes.edgeSource_mem q₀.2
    have hV : q₀.1 ∈ {x | P.edge.smoothing x / ρY x ≤ 7 / 20 * Δ} ∪ {x | 0 < C.toChain.scale x ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero (C.toChain.E x)) / C.toChain.scale x ≤ 4 * Δ} :=
      Or.inr ⟨(C.toChain.scale_pos q₀.1).2, hT.le⟩
    obtain ⟨k, hball, hη, ht, hg⟩ := C.toStageChainWithPlanes.rim_localization hΔ2 ⟨hR, hV⟩ hT
    obtain ⟨-, a, ha, hpa, -⟩ := hrn ρY hρY hwin Λ βY Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz hβ3 h3βc (hβ2.trans (by norm_num)) hγ
      P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ
      S eg c cw C.toChain (C.rough.cw_nonneg 0) (C.rough.sigma_le 0).le hc hϑ hε0 hε k.1
      ((Set.Finite.mem_toFinset _).mp k.2) q₀.1 hball hη ht hg hT
    obtain ⟨hW0, hR0⟩ := C.rim_mem_X₁_of_circle_ball hγ hγ1 ha hpa
    exact C.mem_circleDomain_of_projection_mem_base_and_circleRatio hW0 hR0
  exact ⟨hX₁, C.corner_data A hβ hd hεr hΔ2 hc hϑ hε0 hε hμ hτ hσc' hb' hγc hγc1 hβc1 K₃ D₃
    hD hKs hKF hDreg hdD hcpt hc₀ q₀ hq₀c hT hX₁⟩

end DifferentialGeometry.Geometry.Collapse
