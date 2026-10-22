import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainFdcFacts74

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

theorem closedCutChoice_with_fdcFacts_RNUM {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource_RGC K R M δ εr Λz} (B : ClosedBases74 S)
    (N : ClosedRowsNumericsAt74 S) (H : ClosedFdcMemberFacts74 S B) :
    ∃ D : ClosedCutChoice74 S B,
      D.slimSet = (interior S.chain.zeroUnion_ZSP35)ᶜ ∩
        S.chain.slimMap_ZSP35 ⁻¹' D.K₃.carrier ∧
      IsCompact D.slimSet ∧ S.chain.zeroUnion_ZSP35 ∪ D.slimSet ∪ D.M₂ = univ ∧
      ClosedFdcFacts74 D := by
  obtain ⟨D, h1, h2, h3, -⟩ := exists_closedCutChoice74 S B N.eps_lt N.qe_le N.gamma_nonneg
    N.gamma_le
  exact ⟨D, h1, h2, h3, H.facts D⟩

theorem closedFdcFacts_M₂_compact_RNUM {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    {S : ClosedChainEZRowsSource_RGC K R M δ εr Λz} {B : ClosedBases74 S}
    {D : ClosedCutChoice74 S B} (H : ClosedFdcFacts74 D) : IsCompact D.M₂ := by
  rw [H.M₂_eq]
  exact H.edge_compact.union H.remainder_compact

theorem exists_closedChainEZRowsSource_fdcFacts_RNUM (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedThresholdsV4 (earlyDataSharedV4 K),
      ClosedStrategyRefinesV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)) ∧
      ∀ R : ClosedRegisterV4 (earlyDataSharedV4 K) T, ∃ εr δ Λz : ℝ, ∃ n : ℕ, ∀ m, n ≤ m →
        ∃ M : ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧ ∀ x₀ : M.X,
          ∃ S : ClosedChainEZRowsSource_RGC K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ D : ClosedCutChoice74 S S.bases74, ClosedFdcFacts74 D := by
  obtain ⟨T, hTU, -, -, h⟩ := register_yields_fdcFacts_RNUM K hK A hA Wseq gseq hf hg
  refine ⟨T, hTU, fun R => ?_⟩
  obtain ⟨εr, δ, Λz, -, -, n, hn⟩ := h R
  refine ⟨εr, δ, Λz, n, fun m hm => ?_⟩
  obtain ⟨M, hne, hx⟩ := hn m hm
  refine ⟨M, hne, fun x₀ => ?_⟩
  obtain ⟨S, hS, ⟨N⟩, hH⟩ := hx x₀
  obtain ⟨D, -, -, -, hD⟩ := closedCutChoice_with_fdcFacts_RNUM S.bases74 N (hH S.bases74)
  exact ⟨S, hS, D, hD⟩

end DifferentialGeometry.Geometry.Collapse
