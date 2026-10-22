import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainCutChoiceRegister74
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainExitsOfRows74

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem closedRowsNumerics_of_register_RNUM {K : ℕ}
    {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
    (hNb : T.Nb = maxNb_V4C) (hcw : T.cw = maxCw_V4C) (hεr : εr < 1 / 2)
    (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) : ClosedRowsNumericsAt74 S := by
  obtain ⟨-, -, hgram, -⟩ := hT.complete_caps_V4C
  obtain ⟨hγ0, hγ1, -⟩ := R.gram_request_of_below_V4C hgram
  exact ⟨hεr, R.later.qe_le_half_R74, hγ0.le,
    hγ1.le.trans (by norm_num : (1 : ℝ) / 100 ≤ 3 / 4),
    (R.later.e₀_lt.trans_le (min_le_left _ _)).le, hT, hNb, hcw⟩

theorem register_yields_numerics_RNUM (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedThresholdsV4 (earlyDataSharedV4 K),
      ClosedStrategyRefinesV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)) ∧
      T.Nb = maxNb_V4C ∧ T.cw = maxCw_V4C ∧
      ∀ R : ClosedRegisterV4 (earlyDataSharedV4 K) T, ∃ εr δ Λz : ℝ, 0 < εr ∧ εr < 1 / 4 ∧
        ∀ m, R.later.tail ≤ m → ∃ M : ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧
          ∀ x₀ : M.X, ∃ S : ClosedChainEZRowsSource_RGC K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            Nonempty (ClosedRowsNumericsAt74 S) := by
  obtain ⟨T, hTU, hNb, hcw, h⟩ := register_yields_cutChoice_R74 K hK A hA Wseq gseq hf hg
  refine ⟨T, hTU, hNb, hcw, fun R => ?_⟩
  obtain ⟨εr, δ, Λz, hεr0, hεr14, hm⟩ := h R
  refine ⟨εr, δ, Λz, hεr0, hεr14, fun m hmt => ?_⟩
  obtain ⟨M, hne, hx⟩ := hm m hmt
  refine ⟨M, hne, fun x₀ => ?_⟩
  obtain ⟨S, hS, -⟩ := hx x₀
  exact ⟨S, hS, ⟨closedRowsNumerics_of_register_RNUM hTU.below_VAL6 hNb hcw
    (hεr14.trans (by norm_num : (1 : ℝ) / 4 < 1 / 2)) S⟩⟩

end DifferentialGeometry.Geometry.Collapse
