module

public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Cutoff.UniformAxisCutoff
public import DifferentialGeometry.Analysis.Calculus.Resolvent
public import DifferentialGeometry.Geometry.Collapse.ClosedStaticRegisterConstruction
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.Manifold.OneManifold.AdaptedChart
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Pieces
public import DifferentialGeometry.Topology.UniformSpace.Periodic
public import DifferentialGeometry.Geometry.Collapse.ClosedCutChoiceGeometry
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsE
public import DifferentialGeometry.Geometry.Collapse.ClosedChainRowsGeometry
public import DifferentialGeometry.Geometry.Fibration.GoodCutChoice
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsB
public import DifferentialGeometry.Geometry.Fibration.StageChainCutChoice
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChain.CutCore
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeSublevel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransport

@[expose] public section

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

namespace ClosedStaticRegister

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}

theorem qe_le_thousandth (R : ClosedStaticRegister (earlyDataShared K) T) :
    R.later.err.co.qe ≤ 1 / 1000 := by
  have h1 : R.later.err.co.qe < R.later.circle.θe ^ 2 / 10 ^ 8 :=
    R.later.qe_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2 := R.later.θe_lt_hundredth
  have h3 := R.later.θe_pos
  have h4 : R.later.circle.θe ^ 2 / 10 ^ 8 ≤ 1 / 1000 := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  linarith

theorem b_mul_le
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (R : ClosedStaticRegister (earlyDataShared K) T) :
    R.later.split.b * (1000 * R.later.excl.Δ) ≤ 1 := by
  obtain ⟨-, hl, -, -⟩ := hT.complete_caps
  obtain ⟨⟨hb'0, hb'W, -, -⟩, -, -, hb0, hbl⟩ := R.numeric_of_below hl
  have hΔ := R.later.Δ_pos
  have hW : coarseBorderBound R.later.excl.Δ R.later.err.bd.τ ≤ 1 / (10 ^ 6 * R.later.excl.Δ) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hb' : R.later.err.wk.b' * (10 ^ 6 * R.later.excl.Δ) ≤ 1 := by
    have := hb'W.le.trans hW
    rw [le_div_iff₀ (by positivity)] at this
    exact this
  have hbb : R.later.split.b ≤ 1 / 10 ^ 5 * R.later.err.wk.b' :=
    hbl.le.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
      (by norm_num))
  nlinarith

theorem cut_numerics
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (R : ClosedStaticRegister (earlyDataShared K) T) :
    R.later.err.co.qe ≤ 1 / 2 ∧ 0 ≤ R.later.circle.γ ∧ R.later.circle.γ ≤ 3 / 4 := by
  obtain ⟨-, -, hg, -⟩ := hT.complete_caps
  obtain ⟨hγ0, hγ1, -⟩ := R.gram_request_of_below hg
  exact ⟨R.later.qe_le_half, hγ0.le, by linarith⟩

theorem numerics
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (R : ClosedStaticRegister (earlyDataShared K) T) :
    R.β 2 ≤ 1 / 10000000 ∧ R.later.circle.γ + R.β 2 < 1 / 10 := by
  obtain ⟨-, -, hg, -⟩ := hT.complete_caps
  obtain ⟨-, hγ1, -, hβ⟩ := R.gram_request_of_below hg
  have h7 : (1 : ℝ) / 10 ^ 7 = 1 / 10000000 := by norm_num
  rw [h7] at hβ
  exact ⟨hβ, by linarith⟩

end ClosedStaticRegister

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

def goodCut (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (hεr : εr < 1 / 2) : ClosedCutChoice S B :=
  ⟨S.chain.goodCutOn hεr (R.cut_numerics hT).1 (R.cut_numerics hT).2.1
    (R.cut_numerics hT).2.2⟩

theorem goodCut_facts (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (hεr : εr < 1 / 2) :
    (S.goodCut B hT hεr).slimSet = (interior S.chain.zeroUnion)ᶜ ∩
        S.chain.slimMap ⁻¹' (S.goodCut B hT hεr).K₃.carrier ∧
      IsCompact (S.goodCut B hT hεr).slimSet ∧
      S.chain.zeroUnion ∪ (S.goodCut B hT hεr).slimSet ∪
        (S.goodCut B hT hεr).M₂ = univ ∧
      (S.goodCut B hT hεr).M₃ ⊆ {x | S.chain.toStageChainWithPlanes.cutQ 0 x ∈
        S.chain.toChain.finalBase 0 ∩
          circleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas} :=
  S.chain.goodCutOn_facts hεr (R.cut_numerics hT).1 (R.cut_numerics hT).2.1
    (R.cut_numerics hT).2.2

theorem goodCut_bases (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (B : ClosedStageBases S)
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (hεr : εr < 1 / 2) :
    (S.goodCut B hT hεr).edgeBaseOpen ⊆ S.chain.toStageChainWithPlanes.edgeMarkedBase ∧
      ((S.goodCut B hT hεr).C₂ ≠ ∅ →
        (S.goodCut B hT hεr).edgeBaseOpen = S.chain.toStageChainWithPlanes.edgeMarkedBase) ∧
      (S.goodCut B hT hεr).circleBaseOpen =
        circleRatio S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas ∩
          S.chain.toChain.finalBase 0 :=
  ⟨S.chain.goodCutOn_edgeBaseOpen hεr (R.cut_numerics hT).1 (R.cut_numerics hT).2.1
    (R.cut_numerics hT).2.2,
    S.chain.goodCutOn_edgeBaseOpen_eq hεr (R.cut_numerics hT).1 (R.cut_numerics hT).2.1
    (R.cut_numerics hT).2.2, rfl⟩

theorem height_eq (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (x : M.X) :
    S.toE.toRowsSource.height x = EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector S.F.family.toLocalChartFamily S.F.family.zero (S.chain.toChain.E x)) /
        S.chain.toChain.scale x := by
  rw [S.toE.height_fun]
  rfl

theorem goodCut_edge_disk (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (B : ClosedStageBases S)
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw) (hεr : εr < 1 / 2)
    {w : BlockSpace (fun _ : GlobalBlockIndex S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
      S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero => ℝ²)}
    (hw : w ∈ (S.goodCut B hT hεr).edgeBaseOpen) :
    ∃ φ : ClosedCell 2 → M.X, IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E3) ∞ φ ∧
      range φ = {x | S.chain.toStageChainWithPlanes.cutQ 1 x = w ∧
        S.toE.toRowsSource.height x ≤ R.edgeLevel} ∧
      range (φ ∘ cellBoundaryInclusion 2) = {x | S.chain.toStageChainWithPlanes.cutQ 1 x = w ∧
        S.toE.toRowsSource.height x = R.edgeLevel} := by
  have hn := R.cut_numerics hT
  have hE := R.edpE_numerics hT hNb hcw
  have hw' : w ∈ (S.chain.goodCutOn hεr hn.1 hn.2.1 hn.2.2).edgeBaseOpen := hw
  have hk := S.chain.goodCutOn_edge_disk hεr hn.1 hn.2.1 hn.2.2 R.two_le_Δ hE.2.2.1
    hE.2.2.2.1 hE.2.2.2.2.1 hE.2.2.2.2.2.1 R.later.μ_lt_hundred_millionth.le R.later.τ_lt_hundred_millionth.le
    R.qe_le_thousandth (R.b_mul_le hT) hE.2.2.2.2.2.2.1 hE.2.2.2.2.2.2.2.1
    hE.2.2.2.2.2.2.2.2 hw'
  obtain ⟨φ, hφ, h1, h2⟩ := hk
  refine ⟨φ, hφ, h1.trans ?_, h2.trans ?_⟩ <;>
  · ext x
    rw [mem_ofPred_eq, mem_ofPred_eq, S.height_eq, ClosedStaticRegister.edgeLevel]

theorem goodCut_edge_local (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (B : ClosedStageBases S)
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (hεr : εr < 1 / 2) {x : M.X}
    (hx : S.chain.toStageChainWithPlanes.cutQ 1 x ∈ (S.goodCut B hT hεr).edgeBaseOpen)
    (hH : S.toE.toRowsSource.height x ≤ R.edgeLevel) :
    x ∈ gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 1 :=
  have hn := R.cut_numerics hT
  have hΔ := R.two_le_Δ
  have hx' : S.chain.toStageChainWithPlanes.cutQ 1 x ∈
      (S.chain.goodCutOn hεr hn.1 hn.2.1 hn.2.2).edgeBaseOpen := hx
  have hH' : EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector S.F.family.toLocalChartFamily S.F.family.zero (S.chain.toChain.E x)) /
        S.chain.toChain.scale x ≤ 4 * R.later.excl.Δ := by
    rw [← S.height_eq, ← ClosedStaticRegister.edgeLevel]
    exact hH
  S.chain.goodCutOn_edge_local (P := S.F.family) hεr hn.1 hn.2.1 hn.2.2 hΔ hx' hH'

theorem goodCut_circleSource (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (B : ClosedStageBases S)
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (hεr : εr < 1 / 2) :
    (S.goodCut B hT hεr).circleSource = (S.chain.circleDomain : Set M.X) ∧
      (S.goodCut B hT hεr).circleSource ⊆
        gafStageDomain5 S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartAtlas 0 :=
  S.chain.goodCutOn_circleSource hεr (R.cut_numerics hT).1 (R.cut_numerics hT).2.1
    (R.cut_numerics hT).2.2 (R.numerics hT).1
    (R.numerics hT).2

theorem goodCut_circle_fibre (S : ClosedChainOrientedRowsSource K R M δ εr Λz)
    (B : ClosedStageBases S)
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (hεr : εr < 1 / 2)
    {w : BlockSpace (fun _ : GlobalBlockIndex S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.toLocalChartFamily
      S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections.zero => ℝ²)}
    (hw : w ∈ (S.goodCut B hT hεr).circleBaseOpen) :
    ∃ f : Circle → M.X, IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E3) ∞ f ∧
      range f = S.chain.toStageChainWithPlanes.cutQ 0 ⁻¹' {w} :=
  S.chain.goodCutOn_circle_fibre hεr (R.cut_numerics hT).1 (R.cut_numerics hT).2.1
    (R.cut_numerics hT).2.2 (R.numerics hT).1
    (R.numerics hT).2 hw

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse
