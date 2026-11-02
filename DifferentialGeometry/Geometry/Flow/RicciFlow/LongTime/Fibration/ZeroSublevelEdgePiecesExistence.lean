import DifferentialGeometry.Geometry.Fibration.ZeroSlimEdgePieces
import DifferentialGeometry.Geometry.Fibration.ZeroExclusionFourPieceCover
import DifferentialGeometry.Geometry.Fibration.EventuallyZeroSlimEdgePieces
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.ZeroSublevelEdgePieces

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

theorem eventually_zero_slim_edge_pieces {Δ β₂ Λ₀ : ℝ} (hΔ : 100 ≤ Δ)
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
        μ * Δ < 1 / 10 ^ 4 → (hεr : εr < 1 / 2) → e ≤ 1 / 1000 → (hK : 5 ≤ K) →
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
          ∃ hcpt : IsCompact (C.edgeA K₃ Δ),
            type_of% (C.zero_slim_edge_pieces A hεr (le_trans (by norm_num) hΔ) hc hϑ hε0 hε hμ hτ
              (hσc.trans (by norm_num)) hb' hγc hγc1 hβc1 K₃ D₃ hD hKs hKF hDreg hdD hK hcpt) := by
  refine (eventually_edge_compact_domain_of_zero_excluded hΔ hβ₂ hβ₂1 hΛ₀).elim ?_
  intro Lc h₁
  refine h₁.elim ?_
  intro η₀ h₂
  refine (h₂.2.2).elim ?_
  intro w₀ h₄
  refine ⟨Lc, η₀, h₂.1, h₂.2.1, w₀, h₄.1, ?_⟩
  intro w hw hww hwc Y _ _ _ _ gY hmY α hα hstand
  refine (h₄.2 w hw hww hwc Y gY hmY α hα hstand).mono ?_
  intro n hn ρY hρY hwin Λ βY σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM hβ3
    hβ2 hb hbη hs hβ1 hLmax hμ hτ hσc hμΔ hεr he hK P Kj Ξ Γ S eg c cw cadj C hc hϑ hε0 hε hb'
    hγc hγc1 hβc1 A K₃ D₃ hD hKs hKF hDreg hdD
  have hΔ2 : 2 ≤ Δ := le_trans (by norm_num) hΔ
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
  exact ⟨hcpt, C.zero_slim_edge_pieces A hεr hΔ2 hc hϑ hε0 hε hμ hτ (hσc.trans (by norm_num)) hb' hγc
    hγc1 hβc1 K₃ D₃ hD hKs hKF hDreg hdD hK hcpt⟩

end DifferentialGeometry.Geometry.Collapse
