import DifferentialGeometry.Geometry.Fibration.EventuallyCircleFibreSaturation
import DifferentialGeometry.Geometry.Fibration.FourPieceDecomposition
import DifferentialGeometry.Geometry.Fibration.EventuallyClosedDecomposition
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.SlimEdgeDecomposition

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

theorem eventually_closed_decomposition {Δ β₂ Λ₀ : ℝ} (hΔ : 100 ≤ Δ)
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
        (hd : γ + βY 2 < 1 / 10) → (hK : 5 ≤ K) →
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
            type_of% (StageChainWithAdjustmentBound.row_complete P C A hβ hd hεr
              (le_trans (by norm_num) hΔ) hc hϑ hε0 hε hμ hτ (hσc.trans (by norm_num)) hb' hγ hγ1
              hγc hγc1 hβc1 K₃ D₃ hD hKs hKF hDreg hdD hK hcpt) ∧
            (∀ (c₀ : C.edgeBaseOpens) (hc₀ : c₀ ∈ frontier (C.edgeC2 K₃))
              (q₀ : C.edgeSource) (hq₀c : C.edgeProj q₀ = c₀)
              (hT : C.edgeHeight q₀ = 4 * Δ),
              ∃ hX₁ : q₀.1 ∈ C.circleDomain,
                type_of% (C.corner_data A hβ hd hεr (le_trans (by norm_num) hΔ) hc hϑ hε0 hε
                  hμ hτ (hσc.trans (by norm_num)) hb' hγc hγc1 hβc1 K₃ D₃ hD hKs hKF hDreg hdD
                  hcpt hc₀ q₀ hq₀c hT hX₁)) := by
  refine (eventually_circle_saturation_row hΔ hβ₂ hβ₂1 hΛ₀).imp fun Lc h1 => h1.imp fun η₀ h2 =>
    ⟨h2.1, h2.2.1, h2.2.2.imp fun w₀ h3 => ⟨h3.1, ?_⟩⟩
  have htail := h3.2
  intro w hw hww hwc Y _ _ _ _ gY hmY α hα hstand
  filter_upwards [htail w hw hww hwc Y gY hmY α hα hstand] with n hn
  intro ρY hρY hwin Λ βY σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM hβ3 hβ2 hb
    hbη hs hβ1 hLmax hμ hτ hσc hμΔ hεr he h3βc hβ hγ hγ1 hd hK P Kj Ξ Γ S eg c cw cadj C hc hϑ hε0
    hε hb' hγc hγc1 hβc1 A K₃ D₃ hD hKs hKF hDreg hdD
  have hΔ2 : 2 ≤ Δ := by linarith
  have h := hn ρY hρY hwin Λ βY σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM hβ3
    hβ2 hb hbη hs hβ1 hLmax hμ hτ hσc hμΔ hεr he h3βc hβ hγ hγ1 hd P Kj Ξ Γ S eg c cw cadj C hc hϑ
    hε0 hε hb' hγc hγc1 hβc1 A K₃ D₃ hD hKs hKF hDreg hdD
  refine h.elim fun hcpt hrow => ⟨hcpt, StageChainWithAdjustmentBound.row_complete P C A hβ hd hεr hΔ2
    hc hϑ hε0 hε hμ hτ (hσc.trans (by norm_num)) hb' hγ hγ1 hγc hγc1 hβc1 K₃ D₃ hD hKs hKF hDreg
    hdD hK hcpt, hrow.2.2⟩

end DifferentialGeometry.Geometry.Collapse
