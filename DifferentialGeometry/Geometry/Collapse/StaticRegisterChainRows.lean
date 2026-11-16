module

public import DifferentialGeometry.Geometry.Fibration.StageChainEdpBlocks
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainNumbers
public import DifferentialGeometry.Geometry.Fibration.EdgeScaleBounds

@[expose] public section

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

namespace StageChain

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

def rowsAxis (C : StageChain P Kj Ξ Γ S eg c cw) : X → ℝ :=
  fun p => EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p))

def rowsHeight (C : StageChain P Kj Ξ Γ S eg c cw) : X → ℝ :=
  fun p => C.rowsAxis p / C.scale p

def rowsStageMap (C : StageChain P Kj Ξ Γ S eg c cw) (j : Fin 3) :
    X → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) :=
  fun p => (gafStageQ P.toLocalChartFamily P.zero j).starProjection (C.E p)

end StageChain

structure ClosedChainRowsSource (K : ℕ) {T : ClosedStaticThresholds (earlyDataShared K)}
    (R : ClosedStaticRegister (earlyDataShared K) T) {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} (M : Boundary.ClosedModel W g) (δ εr Λz : ℝ) where
  F : ClosedFamilyInstanceDensity K R M δ εr Λz
  sel : Fin 3 → BlockSpace (fun _ : GlobalBlockIndex F.family.toLocalChartFamily F.family.zero => ℝ²) → M.X
  hsel : ∀ st, ∀ x ∈ gafCloudEnlarged F.family.toLocalChartFamily F.family.zero st,
    cgpProjMap F.family.toLocalChartFamily F.family.zero
      (gafStageTags F.family.toLocalChartFamily F.family.zero st) (sel st x) = x
  chain : StageChain F.family.toLocalChartAtlas K
    (fun j => (earlyDataShared K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig R.stage.e R.stage.c
    (stageCwAt R.stage)
  chain_sel : chain.sel = sel

namespace ClosedChainRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

def adj (S : ClosedChainRowsSource K R M δ εr Λz) :
    M.X → BlockSpace (fun _ : GlobalBlockIndex S.F.family.toLocalChartFamily S.F.family.zero => ℝ²) :=
  S.chain.E

def scale (S : ClosedChainRowsSource K R M δ εr Λz) : M.X → ℝ :=
  S.chain.scale

def axis (S : ClosedChainRowsSource K R M δ εr Λz) : M.X → ℝ :=
  S.chain.rowsAxis

def height (S : ClosedChainRowsSource K R M δ εr Λz) : M.X → ℝ :=
  S.chain.rowsHeight

def stageMap (S : ClosedChainRowsSource K R M δ εr Λz) (j : Fin 3) :
    M.X → BlockSpace (fun _ : GlobalBlockIndex S.F.family.toLocalChartFamily S.F.family.zero => ℝ²) :=
  S.chain.rowsStageMap j

theorem height_eq (S : ClosedChainRowsSource K R M δ εr Λz) :
    S.height = fun p => S.axis p / S.scale p :=
  rfl

theorem stageMap_eq (S : ClosedChainRowsSource K R M δ εr Λz) (j : Fin 3) :
    S.stageMap j = fun p =>
      (gafStageQ S.F.family.toLocalChartFamily S.F.family.zero j).starProjection (S.adj p) :=
  rfl

theorem smooth (S : ClosedChainRowsSource K R M δ εr Λz) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ S.axis ∧ ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ S.scale ∧
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ S.height := by
  exact rowsSmooth S.chain
where
  rowsSmooth {X : Type} [MetricSpace X] [ChartedSpace E3 X]
      [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X]
      {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
      {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
      {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ}
      {Δ σs : ℝ} {K : ℕ}
      {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
      {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V}
      {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
      (C : StageChain P Kj Ξ Γ S eg c cw) :
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ C.rowsAxis ∧
        ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ C.scale ∧
        ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ C.rowsHeight := by
    have h := C.contMDiff_height_scale_and_normalized_coordinates
    exact ⟨h.1, h.2.1, h.2.2.2.1⟩

theorem axis_value (S : ClosedChainRowsSource K R M δ εr Λz) (p : M.X) :
    |S.axis p - cgpEdgeMarker S.F.family.toLocalChartFamily p * S.F.family.edge.smoothing p| <
      R.stage.c 2 * S.F.ρ p :=
  (S.chain.heightAxis_value p).1

theorem scale_value (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (S : ClosedChainRowsSource K R M δ εr Λz) (p : M.X) :
    |S.scale p - S.F.ρ p| ≤
      closedStaticScaleConstant (earlyDataShared K) T R.stage * R.later.scale.Λ * S.F.ρ p := by
  have hed := (S.chain.scale_bounds (P := S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections)
    (stageCwAt_nonneg R.stage 0) R.stage.sig_zero_le).2
  have hdom := R.stage.chain_scaleConstant_le hNb hcw
  have hΛ : 0 ≤ R.later.scale.Λ := R.later.Λ_pos.le
  exact (hed p).2.1.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdom hΛ) (S.F.ρ_pos p).le)

theorem scale_deriv (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (S : ClosedChainRowsSource K R M δ εr Λz) (p : M.X) (v : TangentSpace 𝓘(ℝ, E3) p) :
    |mvfderiv 𝓘(ℝ, E3) S.scale p v| ≤
      closedStaticScaleConstant (earlyDataShared K) T R.stage * R.later.scale.Λ *
        Real.sqrt (M.gX.inner p v v) := by
  have hed := (S.chain.scale_bounds (P := S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections)
    (stageCwAt_nonneg R.stage 0) R.stage.sig_zero_le).2
  have hdom := R.stage.chain_scaleConstant_le hNb hcw
  have hΛ : 0 ≤ R.later.scale.Λ := R.later.Λ_pos.le
  exact ((hed p).2.2.1 v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdom hΛ) (Real.sqrt_nonneg _))

theorem facts (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (S : ClosedChainRowsSource K R M δ εr Λz) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ S.axis ∧ ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ S.scale ∧
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ S.height ∧
      ∀ p : M.X, 0 < S.scale p ∧
        |S.axis p - cgpEdgeMarker S.F.family.toLocalChartFamily p *
            S.F.family.edge.smoothing p| < R.stage.c 2 * S.F.ρ p ∧
        |S.scale p - S.F.ρ p| ≤
          closedStaticScaleConstant (earlyDataShared K) T R.stage * R.later.scale.Λ * S.F.ρ p ∧
        ∀ v : TangentSpace 𝓘(ℝ, E3) p, |mvfderiv 𝓘(ℝ, E3) S.scale p v| ≤
          closedStaticScaleConstant (earlyDataShared K) T R.stage * R.later.scale.Λ *
            Real.sqrt (M.gX.inner p v v) := by
  have h := S.smooth
  exact ⟨h.1, h.2.1, h.2.2, fun p => ⟨(S.chain.scale_pos p).2, S.axis_value p,
    S.scale_value hNb hcw p, S.scale_deriv hNb hcw p⟩⟩

end ClosedChainRowsSource

end DifferentialGeometry.Geometry.Collapse
