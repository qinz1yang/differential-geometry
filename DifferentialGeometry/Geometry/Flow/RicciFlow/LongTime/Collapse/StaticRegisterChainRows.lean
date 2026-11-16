module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainPbr
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedChainRealization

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

end StageChain

namespace ClosedChainRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

end ClosedChainRowsSource

theorem exists_closedChainRowsSource (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      ClosedStaticStrategyRefines T (closedStrategyCompleteC (earlyDataShared K)) ∧
      PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T ∧
      T.Nb = maxNb ∧ T.cw = maxCw ∧
      ∀ R : ClosedStaticRegister (earlyDataShared K) T, ∃ εr δ Λz : ℝ, ∀ m, R.later.tail ≤ m →
        ∃ M : Boundary.ClosedModel (Wseq m) (gseq m),
          Nonempty (ClosedChainRowsSource K R M δ εr Λz) := by
  obtain ⟨T, hvalid, hrefines, -, hNb, hcw, hregister⟩ :=
    register_yields_chain K hK A hA Wseq gseq hf hg
  refine ⟨T, hrefines, hvalid, hNb, hcw, ?_⟩
  intro R
  obtain ⟨εr, -, Λz, δc, -, -, htail⟩ := (hregister R).2
  refine ⟨εr, δc, Λz, ?_⟩
  intro m hm
  obtain ⟨M, F, -, -, -, -, -, -, hchain⟩ := htail m hm
  have : ConnectedSpace (Wseq m).Carrier := (hf m).connected
  have : Nonempty M.X := ⟨M.ψ.symm (Classical.arbitrary (Wseq m).Carrier)⟩
  obtain ⟨sel, hsel⟩ := exists_gafSelection (X := M.X) (g := M.gX)
    (hmetric := M.hmetric) (ρ := F.ρ) (hρ := F.ρ_pos) F.family.toLocalChartAtlas
  obtain ⟨C, hchain_sel, -⟩ := hchain sel hsel
  refine ⟨M, ?_⟩
  exact ⟨{ F := F, sel := sel, hsel := hsel, chain := C, chain_sel := hchain_sel }⟩

end DifferentialGeometry.Geometry.Collapse
