module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsB
public import DifferentialGeometry.Geometry.Fibration.StageChainCutChoice
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChain.CutCore
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimArcPieces
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.Fibration.SlimBundle

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition (slimModelEnd slimModelIsInterval)

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithAdjustmentBound

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem slim_arc_pieces74
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hK : 5 ≤ K) {W : CompactCarrier.{0}} (φ : X ≃ₘ⟮𝓘(ℝ, E3), W.model⟯ W.Carrier)
    (D : StageChainCutChoice C.toStageChainWithPlanes) (k : Fin D.D₃.m) :
    ∃ (Pc : PieceEmbedding W) (mo : SlimModel Pc), slimModelIsInterval mo ∧
      range Pc.map = φ '' (C.slimMap ⁻¹' (D.D₃.arc k '' Icc 0 1)) ∧
      ∀ b : Bool, Pc.map '' slimModelEnd mo b =
        φ '' (C.slimMap ⁻¹' {D.D₃.arc k (iccEnd b)}) := by
  rcases C.slim_arc_product hK (D.D₃.toRegularEmbeddedArc k) with ⟨F₀, ⟨Wp⟩⟩ | ⟨F₀, ⟨Wp⟩⟩
  · obtain ⟨Pc, mo, hi, -, hr, he⟩ := Wp.exists_slimPiece_sphere74 φ
    exact ⟨Pc, mo, hi, hr, he⟩
  · obtain ⟨Pc, mo, hi, -, hr, he⟩ := Wp.exists_slimPiece_torus74 φ
    exact ⟨Pc, mo, hi, hr, he⟩

end StageChainWithAdjustmentBound

theorem ClosedCutChoice.slim_arc_pieces {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)} {R : ClosedStaticRegister (earlyDataShared K) T}
    {W : CompactCarrier.{0}} {g : SmoothRiemannianMetric W.model W.Carrier}
    {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ} {S : ClosedChainOrientedRowsSource K R M δ εr Λz}
    {B : ClosedStageBases S} (D : ClosedCutChoice S B) (hK : 5 ≤ K) (k : Fin D.D₃.m) :
    ∃ (Pc : PieceEmbedding W) (mo : SlimModel Pc), slimModelIsInterval mo ∧
      range Pc.map = M.ψ '' (S.chain.slimMap ⁻¹' (D.D₃.arc k '' Icc 0 1)) ∧
      ∀ b : Bool, Pc.map '' slimModelEnd mo b =
        M.ψ '' (S.chain.slimMap ⁻¹' {D.D₃.arc k (iccEnd b)}) :=
  S.chain.slim_arc_pieces74 hK M.ψ D.toStageChainCutChoice k

end DifferentialGeometry.Geometry.Collapse
