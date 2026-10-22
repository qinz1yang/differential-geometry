import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainCutChoiceRegister74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainEdpE
import DifferentialGeometry.Geometry.Fibration.ActualStageChainGoodCutOCL

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

namespace ClosedRegisterV4

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}

theorem qe_le_thousandth_OCL (R : ClosedRegisterV4 (earlyDataSharedV4 K) T) :
    R.later.err.co.qe ≤ 1 / 1000 := by
  have h1 : R.later.err.co.qe < R.later.circle.θe ^ 2 / 10 ^ 8 :=
    R.later.qe_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2 := R.later.θe_lt_hundredth_VAL6
  have h3 := R.later.θe_pos
  have h4 : R.later.circle.θe ^ 2 / 10 ^ 8 ≤ 1 / 1000 := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  linarith

theorem b_mul_le_OCL
    (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
    (R : ClosedRegisterV4 (earlyDataSharedV4 K) T) :
    R.later.split.b * (1000 * R.later.excl.Δ) ≤ 1 := by
  obtain ⟨-, hl, -, -⟩ := hT.complete_caps_V4C
  obtain ⟨⟨hb'0, hb'W, -, -⟩, -, -, hb0, hbl⟩ := R.lfr29_numeric_of_below_V4C hl
  have hΔ := R.later.Δ_pos_VAL6
  have hW : lfr29WV4C R.later.excl.Δ R.later.err.bd.τ ≤ 1 / (10 ^ 6 * R.later.excl.Δ) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hb' : R.later.err.wk.b' * (10 ^ 6 * R.later.excl.Δ) ≤ 1 := by
    have := hb'W.le.trans hW
    rw [le_div_iff₀ (by positivity)] at this
    exact this
  have hbb : R.later.split.b ≤ 1 / 10 ^ 5 * R.later.err.wk.b' :=
    hbl.le.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
      (by norm_num))
  nlinarith

theorem cut_numerics_OCL
    (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
    (R : ClosedRegisterV4 (earlyDataSharedV4 K) T) :
    R.later.err.co.qe ≤ 1 / 2 ∧ 0 ≤ R.later.circle.γ ∧ R.later.circle.γ ≤ 3 / 4 := by
  obtain ⟨-, -, hg, -⟩ := hT.complete_caps_V4C
  obtain ⟨hγ0, hγ1, -⟩ := R.gram_request_of_below_V4C hg
  exact ⟨R.later.qe_le_half_R74, hγ0.le, by linarith⟩

theorem gaf07_numerics_OCL
    (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
    (R : ClosedRegisterV4 (earlyDataSharedV4 K) T) :
    R.β 2 ≤ 1 / 10000000 ∧ R.later.circle.γ + R.β 2 < 1 / 10 := by
  obtain ⟨-, -, hg, -⟩ := hT.complete_caps_V4C
  obtain ⟨-, hγ1, -, hβ⟩ := R.gram_request_of_below_V4C hg
  have h7 : (1 : ℝ) / 10 ^ 7 = 1 / 10000000 := by norm_num
  rw [h7] at hβ
  exact ⟨hβ, by linarith⟩

end ClosedRegisterV4

namespace ClosedChainEZRowsSource_RGC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

def goodCut_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S)
    (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
    (hεr : εr < 1 / 2) : ClosedCutChoice74 S B :=
  ⟨S.chain.goodCutOn_OCL hεr (R.cut_numerics_OCL hT).1 (R.cut_numerics_OCL hT).2.1
    (R.cut_numerics_OCL hT).2.2⟩

theorem goodCut_facts_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S)
    (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
    (hεr : εr < 1 / 2) :
    (S.goodCut_OCL B hT hεr).slimSet = (interior S.chain.zeroUnion_ZSP35)ᶜ ∩
        S.chain.slimMap_ZSP35 ⁻¹' (S.goodCut_OCL B hT hεr).K₃.carrier ∧
      IsCompact (S.goodCut_OCL B hT hεr).slimSet ∧
      S.chain.zeroUnion_ZSP35 ∪ (S.goodCut_OCL B hT hεr).slimSet ∪
        (S.goodCut_OCL B hT hεr).M₂ = univ ∧
      (S.goodCut_OCL B hT hεr).M₃ ⊆ {x | S.chain.toGaf02ChainE.cutQ_R74 0 x ∈
        S.chain.toChain.finalBase_BAS 0 ∩
          gaf07CircleRatio_G47 S.F.family.toLocalChartPacketsC14.toLocalChartPackets} :=
  S.chain.goodCutOn_facts_OCL hεr (R.cut_numerics_OCL hT).1 (R.cut_numerics_OCL hT).2.1
    (R.cut_numerics_OCL hT).2.2

theorem goodCut_bases_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (B : ClosedBases74 S)
    (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
    (hεr : εr < 1 / 2) :
    (S.goodCut_OCL B hT hεr).edgeBaseOpen ⊆ S.chain.toGaf02ChainE.edgeBase_EDP23 ∧
      ((S.goodCut_OCL B hT hεr).C₂ ≠ ∅ →
        (S.goodCut_OCL B hT hεr).edgeBaseOpen = S.chain.toGaf02ChainE.edgeBase_EDP23) ∧
      (S.goodCut_OCL B hT hεr).circleBaseOpen =
        gaf07CircleRatio_G47 S.F.family.toLocalChartPacketsC14.toLocalChartPackets ∩
          S.chain.toChain.finalBase_BAS 0 :=
  ⟨S.chain.goodCutOn_edgeBaseOpen_OCL hεr (R.cut_numerics_OCL hT).1 (R.cut_numerics_OCL hT).2.1
    (R.cut_numerics_OCL hT).2.2,
    S.chain.goodCutOn_edgeBaseOpen_eq_OCL hεr (R.cut_numerics_OCL hT).1 (R.cut_numerics_OCL hT).2.1
    (R.cut_numerics_OCL hT).2.2, rfl⟩

theorem height_eq_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) (x : M.X) :
    S.toE_RGC.toRowsSource_RGC.height x = EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector S.F.family.toLocalChartFamily S.F.family.zero (S.chain.toChain.E x)) /
        S.chain.toChain.scale x := by
  rw [S.toE_RGC.height_fun_RGC]
  rfl

theorem goodCut_edge_disk_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz)
    (B : ClosedBases74 S)
    (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
    (hNb : T.Nb = maxNb_V4C) (hcw : T.cw = maxCw_V4C) (hεr : εr < 1 / 2)
    {w : BlockSpace (fun _ : CGPTag S.F.family.toLocalChartPacketsC14.toLocalChartFamily
      S.F.family.toLocalChartPacketsC14.zero => ℝ²)}
    (hw : w ∈ (S.goodCut_OCL B hT hεr).edgeBaseOpen) :
    ∃ φ : ClosedCell 2 → M.X, IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E3) ∞ φ ∧
      range φ = {x | S.chain.toGaf02ChainE.cutQ_R74 1 x = w ∧
        S.toE_RGC.toRowsSource_RGC.height x ≤ R.edgeLevel_R74} ∧
      range (φ ∘ cellBoundaryInclusion 2) = {x | S.chain.toGaf02ChainE.cutQ_R74 1 x = w ∧
        S.toE_RGC.toRowsSource_RGC.height x = R.edgeLevel_R74} := by
  have hn := R.cut_numerics_OCL hT
  have hE := R.edpE_numerics_RGC hT hNb hcw
  have hw' : w ∈ (S.chain.goodCutOn_OCL hεr hn.1 hn.2.1 hn.2.2).edgeBaseOpen := hw
  have hk := S.chain.goodCutOn_edge_disk_OCL hεr hn.1 hn.2.1 hn.2.2 R.two_le_Δ_EDP23 hE.2.2.1
    hE.2.2.2.1 hE.2.2.2.2.1 hE.2.2.2.2.2.1 R.later.μ_lt_VAL6.le R.later.τ_lt_VAL6.le
    R.qe_le_thousandth_OCL (R.b_mul_le_OCL hT) hE.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.1
    hE.2.2.2.2.2.2.2.2 hw'
  obtain ⟨φ, hφ, h1, h2⟩ := hk
  refine ⟨φ, hφ, h1.trans ?_, h2.trans ?_⟩ <;>
  · ext x
    rw [mem_ofPred_eq, mem_ofPred_eq, S.height_eq_OCL, ClosedRegisterV4.edgeLevel_R74]

theorem goodCut_edge_local_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz)
    (B : ClosedBases74 S)
    (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
    (hεr : εr < 1 / 2) {x : M.X}
    (hx : S.chain.toGaf02ChainE.cutQ_R74 1 x ∈ (S.goodCut_OCL B hT hεr).edgeBaseOpen)
    (hH : S.toE_RGC.toRowsSource_RGC.height x ≤ R.edgeLevel_R74) :
    x ∈ gafStageDomain5_BAS S.F.family.toLocalChartPacketsC14.toLocalChartPackets 1 :=
  have hn := R.cut_numerics_OCL hT
  have hΔ := R.two_le_Δ_EDP23
  have hx' : S.chain.toGaf02ChainE.cutQ_R74 1 x ∈
      (S.chain.goodCutOn_OCL hεr hn.1 hn.2.1 hn.2.2).edgeBaseOpen := hx
  have hH' : EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector S.F.family.toLocalChartFamily S.F.family.zero (S.chain.toChain.E x)) /
        S.chain.toChain.scale x ≤ 4 * R.later.excl.Δ := by
    rw [← S.height_eq_OCL, ← ClosedRegisterV4.edgeLevel_R74]
    exact hH
  S.chain.goodCutOn_edge_local_OCL (P := S.F.family) hεr hn.1 hn.2.1 hn.2.2 hΔ hx' hH'

theorem goodCut_circleSource_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz)
    (B : ClosedBases74 S)
    (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
    (hεr : εr < 1 / 2) :
    (S.goodCut_OCL B hT hεr).circleSource = (S.chain.circleDomain_EFE : Set M.X) ∧
      (S.goodCut_OCL B hT hεr).circleSource ⊆
        gafStageDomain5_BAS S.F.family.toLocalChartPacketsC14.toLocalChartPackets 0 :=
  S.chain.goodCutOn_circleSource_OCL hεr (R.cut_numerics_OCL hT).1 (R.cut_numerics_OCL hT).2.1
    (R.cut_numerics_OCL hT).2.2 (R.gaf07_numerics_OCL hT).1
    (R.gaf07_numerics_OCL hT).2

theorem goodCut_circle_fibre_OCL (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz)
    (B : ClosedBases74 S)
    (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
    (hεr : εr < 1 / 2)
    {w : BlockSpace (fun _ : CGPTag S.F.family.toLocalChartPacketsC14.toLocalChartFamily
      S.F.family.toLocalChartPacketsC14.zero => ℝ²)}
    (hw : w ∈ (S.goodCut_OCL B hT hεr).circleBaseOpen) :
    ∃ f : Circle → M.X, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E3) ∞ f ∧
      range f = S.chain.toGaf02ChainE.cutQ_R74 0 ⁻¹' {w} :=
  S.chain.goodCutOn_circle_fibre_OCL hεr (R.cut_numerics_OCL hT).1 (R.cut_numerics_OCL hT).2.1
    (R.cut_numerics_OCL hT).2.2 (R.gaf07_numerics_OCL hT).1
    (R.gaf07_numerics_OCL hT).2 hw

end ClosedChainEZRowsSource_RGC

theorem register_yields_goodCut_OCL (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedThresholdsV4 (earlyDataSharedV4 K),
      ∃ hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)),
      T.Nb = maxNb_V4C ∧ T.cw = maxCw_V4C ∧
      ∀ R : ClosedRegisterV4 (earlyDataSharedV4 K) T, ∃ εr δ Λz : ℝ,
        ∃ hεr : εr < 1 / 2, ∀ m, R.later.tail ≤ m →
          ∃ M : ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧
          ∀ x₀ : M.X, ∃ S : ClosedChainEZRowsSource_RGC K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            S.chain.zeroUnion_ZSP35 ∪ (S.goodCut_OCL S.bases74 hT hεr).slimSet ∪
              (S.goodCut_OCL S.bases74 hT hεr).M₂ = univ ∧
            (∀ w ∈ (S.goodCut_OCL S.bases74 hT hεr).edgeBaseOpen,
              ∃ φ : ClosedCell 2 → M.X, IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E3) ∞ φ ∧
                range φ = {x | S.chain.toGaf02ChainE.cutQ_R74 1 x = w ∧
                  S.toE_RGC.toRowsSource_RGC.height x ≤ R.edgeLevel_R74}) ∧
            (∀ w ∈ (S.goodCut_OCL S.bases74 hT hεr).circleBaseOpen,
              ∃ f : Circle → M.X, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E3) ∞ f ∧
                range f = S.chain.toGaf02ChainE.cutQ_R74 0 ⁻¹' {w}) := by
  obtain ⟨T, hTU, hNb, hcw, hR⟩ :=
    register_yields_cutChoice_R74 K hK A hA Wseq gseq hf hg
  have hb : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)) :=
    hTU.below_VAL6
  refine ⟨T, hb, hNb, hcw, fun R => ?_⟩
  obtain ⟨εr, δ, Λz, hεr0, hεr14, ht⟩ := hR R
  have hεr : εr < 1 / 2 := by linarith
  refine ⟨εr, δ, Λz, hεr, fun m hm => ?_⟩
  obtain ⟨M, hM, hS⟩ := ht m hm
  refine ⟨M, hM, fun x₀ => ?_⟩
  obtain ⟨S, hSx, D, hD⟩ := hS x₀
  refine ⟨S, hSx, (S.goodCut_facts_OCL S.bases74 hb hεr).2.2.1, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨φ, hφ, hr, -⟩ := S.goodCut_edge_disk_OCL S.bases74 hb hNb hcw hεr hw
    exact ⟨φ, hφ, hr⟩
  · exact S.goodCut_circle_fibre_OCL S.bases74 hb hεr hw

end DifferentialGeometry.Geometry.Collapse
