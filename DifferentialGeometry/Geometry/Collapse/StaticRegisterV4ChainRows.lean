import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainPbr
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEdpBlocks

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

namespace Gaf02Chain

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {P : LocalChartPackets X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

def rowsAxis_RGC (C : Gaf02Chain P Kj Ξ Γ S eg c cw) : X → ℝ :=
  fun p => EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p))

def rowsHeight_RGC (C : Gaf02Chain P Kj Ξ Γ S eg c cw) : X → ℝ :=
  fun p => C.rowsAxis_RGC p / C.scale p

def rowsStageMap_RGC (C : Gaf02Chain P Kj Ξ Γ S eg c cw) (j : Fin 3) :
    X → BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²) :=
  fun p => (gafStageQ P.toLocalChartFamily P.zero j).starProjection (C.E p)

end Gaf02Chain

structure ClosedChainRowsSource_RGC (K : ℕ) {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    (R : ClosedRegisterV4 (earlyDataSharedV4 K) T) {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} (M : ClosedModel W g) (δ εr Λz : ℝ) where
  F : ClosedFamilyInstanceC14DV4 K R M δ εr Λz
  sel : Fin 3 → BlockSpace (fun _ : CGPTag F.family.toLocalChartFamily F.family.zero => ℝ²) → M.X
  hsel : ∀ st, ∀ x ∈ gafCloudEnlarged F.family.toLocalChartFamily F.family.zero st,
    cgpProjMap F.family.toLocalChartFamily F.family.zero
      (gafStageTags F.family.toLocalChartFamily F.family.zero st) (sel st x) = x
  chain : Gaf02Chain F.family.toLocalChartPackets K
    (fun j => (earlyDataSharedV4 K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig R.stage.e R.stage.c
    (stageCwAt_V4C R.stage)
  chain_sel : chain.sel = sel

namespace ClosedChainRowsSource_RGC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

def adj (S : ClosedChainRowsSource_RGC K R M δ εr Λz) :
    M.X → BlockSpace (fun _ : CGPTag S.F.family.toLocalChartFamily S.F.family.zero => ℝ²) :=
  S.chain.E

def scale (S : ClosedChainRowsSource_RGC K R M δ εr Λz) : M.X → ℝ :=
  S.chain.scale

def axis (S : ClosedChainRowsSource_RGC K R M δ εr Λz) : M.X → ℝ :=
  S.chain.rowsAxis_RGC

def height (S : ClosedChainRowsSource_RGC K R M δ εr Λz) : M.X → ℝ :=
  S.chain.rowsHeight_RGC

def stageMap (S : ClosedChainRowsSource_RGC K R M δ εr Λz) (j : Fin 3) :
    M.X → BlockSpace (fun _ : CGPTag S.F.family.toLocalChartFamily S.F.family.zero => ℝ²) :=
  S.chain.rowsStageMap_RGC j

theorem height_eq_RGC (S : ClosedChainRowsSource_RGC K R M δ εr Λz) :
    S.height = fun p => S.axis p / S.scale p :=
  rfl

theorem stageMap_eq_RGC (S : ClosedChainRowsSource_RGC K R M δ εr Λz) (j : Fin 3) :
    S.stageMap j = fun p =>
      (gafStageQ S.F.family.toLocalChartFamily S.F.family.zero j).starProjection (S.adj p) :=
  rfl

theorem smooth_RGC (S : ClosedChainRowsSource_RGC K R M δ εr Λz) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ S.axis ∧ ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ S.scale ∧
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ S.height := by
  exact rowsSmooth_RGC S.chain
where
  rowsSmooth_RGC {X : Type} [MetricSpace X] [ChartedSpace E3 X]
      [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X]
      {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ}
      {Δ σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
      {P : LocalChartPackets X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V}
      {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
      (C : Gaf02Chain P Kj Ξ Γ S eg c cw) :
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ C.rowsAxis_RGC ∧
        ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ C.scale ∧
        ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ C.rowsHeight_RGC := by
    have h := C.final_smooth_EDPE
    exact ⟨h.1, h.2.1, h.2.2.2.1⟩

theorem axis_value_RGC (S : ClosedChainRowsSource_RGC K R M δ εr Λz) (p : M.X) :
    |S.axis p - cgpEdgeMarker S.F.family.toLocalChartFamily p * S.F.family.edge.smoothing p| <
      R.stage.c 2 * S.F.ρ p :=
  (S.chain.heightAxis_value_EDPE p).1

theorem scale_value_RGC (hNb : T.Nb = maxNb_V4C) (hcw : T.cw = maxCw_V4C)
    (S : ClosedChainRowsSource_RGC K R M δ εr Λz) (p : M.X) :
    |S.scale p - S.F.ρ p| ≤
      closedScaleConstantV4 (earlyDataSharedV4 K) T R.stage * R.later.scale.Λ * S.F.ρ p := by
  have hed := (S.chain.edp01_GAF8 (P := S.F.family.toLocalChartPacketsC14)
    (stageCwAt_nonneg_V4C R.stage 0) R.stage.sig_zero_le_RGC).2
  have hdom := R.stage.chain_scaleConstant_le_RGC hNb hcw
  have hΛ : 0 ≤ R.later.scale.Λ := R.later.Λ_pos.le
  exact (hed p).2.1.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdom hΛ) (S.F.ρ_pos p).le)

theorem scale_deriv_RGC (hNb : T.Nb = maxNb_V4C) (hcw : T.cw = maxCw_V4C)
    (S : ClosedChainRowsSource_RGC K R M δ εr Λz) (p : M.X) (v : TangentSpace 𝓘(ℝ, E3) p) :
    |mvfderiv 𝓘(ℝ, E3) S.scale p v| ≤
      closedScaleConstantV4 (earlyDataSharedV4 K) T R.stage * R.later.scale.Λ *
        Real.sqrt (M.gX.inner p v v) := by
  have hed := (S.chain.edp01_GAF8 (P := S.F.family.toLocalChartPacketsC14)
    (stageCwAt_nonneg_V4C R.stage 0) R.stage.sig_zero_le_RGC).2
  have hdom := R.stage.chain_scaleConstant_le_RGC hNb hcw
  have hΛ : 0 ≤ R.later.scale.Λ := R.later.Λ_pos.le
  exact ((hed p).2.2.1 v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdom hΛ) (Real.sqrt_nonneg _))

theorem facts_RGC (hNb : T.Nb = maxNb_V4C) (hcw : T.cw = maxCw_V4C)
    (S : ClosedChainRowsSource_RGC K R M δ εr Λz) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ S.axis ∧ ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ S.scale ∧
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ S.height ∧
      ∀ p : M.X, 0 < S.scale p ∧
        |S.axis p - cgpEdgeMarker S.F.family.toLocalChartFamily p *
            S.F.family.edge.smoothing p| < R.stage.c 2 * S.F.ρ p ∧
        |S.scale p - S.F.ρ p| ≤
          closedScaleConstantV4 (earlyDataSharedV4 K) T R.stage * R.later.scale.Λ * S.F.ρ p ∧
        ∀ v : TangentSpace 𝓘(ℝ, E3) p, |mvfderiv 𝓘(ℝ, E3) S.scale p v| ≤
          closedScaleConstantV4 (earlyDataSharedV4 K) T R.stage * R.later.scale.Λ *
            Real.sqrt (M.gX.inner p v v) := by
  have h := S.smooth_RGC
  exact ⟨h.1, h.2.1, h.2.2, fun p => ⟨(S.chain.scale_pos p).2, S.axis_value_RGC p,
    S.scale_value_RGC hNb hcw p, S.scale_deriv_RGC hNb hcw p⟩⟩

end ClosedChainRowsSource_RGC

theorem exists_closedChainRowsSource_RGC (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedThresholdsV4 (earlyDataSharedV4 K),
      ClosedStrategyRefinesV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)) ∧
      PartialClosedThresholdValidityV4Rows K A Wseq gseq (earlyDataSharedV4 K) T ∧
      T.Nb = maxNb_V4C ∧ T.cw = maxCw_V4C ∧
      ∀ R : ClosedRegisterV4 (earlyDataSharedV4 K) T, ∃ εr δ Λz : ℝ, ∀ m, R.later.tail ≤ m →
        ∃ M : ClosedModel (Wseq m) (gseq m),
          Nonempty (ClosedChainRowsSource_RGC K R M δ εr Λz) := by
  obtain ⟨T, hvalid, hrefines, -, hNb, hcw, hregister⟩ :=
    register_yields_chain_RGC K hK A hA Wseq gseq hf hg
  refine ⟨T, hrefines, hvalid, hNb, hcw, ?_⟩
  intro R
  obtain ⟨εr, -, Λz, δc, -, -, htail⟩ := (hregister R).2
  refine ⟨εr, δc, Λz, ?_⟩
  intro m hm
  obtain ⟨M, F, -, -, -, -, -, -, hchain⟩ := htail m hm
  have : ConnectedSpace (Wseq m).Carrier := (hf m).connected
  have : Nonempty M.X := ⟨M.ψ.symm (Classical.arbitrary (Wseq m).Carrier)⟩
  obtain ⟨sel, hsel⟩ := exists_gafSelection_RGC (X := M.X) (g := M.gX)
    (hmetric := M.hmetric) (ρ := F.ρ) (hρ := F.ρ_pos) F.family.toLocalChartPackets
  obtain ⟨C, hchain_sel, -⟩ := hchain sel hsel
  refine ⟨M, ?_⟩
  exact ⟨{ F := F, sel := sel, hsel := hsel, chain := C, chain_sel := hchain_sel }⟩

end DifferentialGeometry.Geometry.Collapse
