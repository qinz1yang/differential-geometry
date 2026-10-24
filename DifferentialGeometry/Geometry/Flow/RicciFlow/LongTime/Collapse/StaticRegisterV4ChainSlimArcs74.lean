import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainCutChoice
import DifferentialGeometry.Geometry.Fibration.StageChainSlimBundleEFE
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimArcPieces74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainSlimArcs74
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.StageChainSlimBundleEFE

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartPackets.instMetricN LocalChartPackets.instChartedN
  LocalChartPackets.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace Gaf02ChainEJA

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : ChartPacketsWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem slim_arc_pieces74
    (C : Gaf02ChainEJA P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hK : 5 ≤ K) {W : CompactCarrier.{0}} (φ : X ≃ₘ⟮𝓘(ℝ, E3), W.model⟯ W.Carrier)
    (D : CutChoiceOn74 C.toGaf02ChainE) (k : Fin D.D₃.m) :
    ∃ (Pc : PieceEmbedding W) (mo : SlimModel Pc), slimModelIsInterval mo ∧
      range Pc.map = φ '' (C.slimMap ⁻¹' (D.D₃.arc k '' Icc 0 1)) ∧
      ∀ b : Bool, Pc.map '' slimModelEnd mo b =
        φ '' (C.slimMap ⁻¹' {D.D₃.arc k (iccEnd b)}) := by
  rcases C.slim_arc_product hK (D.D₃.toRegularEmbeddedArc k) with ⟨F₀, ⟨Wp⟩⟩ | ⟨F₀, ⟨Wp⟩⟩
  · obtain ⟨Pc, mo, hi, -, hr, he⟩ := Wp.exists_slimPiece_sphere74 φ
    exact ⟨Pc, mo, hi, hr, he⟩
  · obtain ⟨Pc, mo, hi, -, hr, he⟩ := Wp.exists_slimPiece_torus74 φ
    exact ⟨Pc, mo, hi, hr, he⟩

end Gaf02ChainEJA

theorem ClosedCutChoice74.slim_arc_pieces_R74 {K : ℕ}
    {T : ClosedStaticThresholds (earlyDataShared K)} {R : ClosedStaticRegister (earlyDataShared K) T}
    {W : CompactCarrier.{0}} {g : SmoothRiemannianMetric W.model W.Carrier}
    {M : ClosedModel W g} {δ εr Λz : ℝ} {S : ClosedChainEZRowsSource K R M δ εr Λz}
    {B : ClosedBases74 S} (D : ClosedCutChoice74 S B) (hK : 5 ≤ K) (k : Fin D.D₃.m) :
    ∃ (Pc : PieceEmbedding W) (mo : SlimModel Pc), slimModelIsInterval mo ∧
      range Pc.map = M.ψ '' (S.chain.slimMap ⁻¹' (D.D₃.arc k '' Icc 0 1)) ∧
      ∀ b : Bool, Pc.map '' slimModelEnd mo b =
        M.ψ '' (S.chain.slimMap ⁻¹' {D.D₃.arc k (iccEnd b)}) :=
  S.chain.slim_arc_pieces74 hK M.ψ D.toCutChoiceOn74 k

end DifferentialGeometry.Geometry.Collapse
