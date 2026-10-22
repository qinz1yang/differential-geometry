import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainEZComplete
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainRowsE

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

structure ClosedChainEZRowsSource_RGC (K : ℕ) {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    (R : ClosedRegisterV4 (earlyDataSharedV4 K) T) {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} (M : ClosedModel W g) (δ εr Λz : ℝ) where
  F : ClosedFamilyInstanceC14ZV4 K R M δ εr Λz
  chain : Gaf02ChainEJA F.family.toLocalChartPacketsC14 K
    (fun j => (earlyDataSharedV4 K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig R.stage.e R.stage.c
    (stageCwAt_V4C R.stage) (registerCadj_RGC K)

namespace ClosedChainEZRowsSource_RGC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

def toE_RGC (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) :
    ClosedChainERowsSource_RGC K R M δ εr Λz where
  F := S.F.toC14D_RGC
  chain := S.chain

def familyZ_RGC (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) :
    LocalChartPacketsC14Z M.X M.gX M.hmetric S.F.ρ S.F.ρ_pos R.later.scale.Λ R.β R.later.excl.Δ
      R.later.err.co.qs K R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc R.later.circle.βc
      R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀ R.later.split.T₀
      R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz M.orientation_RGC :=
  S.F.family

theorem chain_packet_RGC (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) :
    S.toE_RGC.F.family.toLocalChartPacketsC14 = S.familyZ_RGC.toLocalChartPacketsC14 :=
  rfl

theorem adj_eq_RGC (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) :
    S.toE_RGC.toRowsSource_RGC.adj = S.chain.toChain.E :=
  rfl

theorem scale_eq_RGC (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) :
    S.toE_RGC.toRowsSource_RGC.scale = S.chain.toChain.scale :=
  rfl

end ClosedChainEZRowsSource_RGC

theorem exists_closedChainEZRowsSource_RGC (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedThresholdsV4 (earlyDataSharedV4 K),
      ClosedStrategyRefinesV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)) ∧
      PartialClosedThresholdValidityV4Rows K A Wseq gseq (earlyDataSharedV4 K) T ∧
      T.Nb = maxNb_V4C ∧ T.cw = maxCw_V4C ∧
      ∀ R : ClosedRegisterV4 (earlyDataSharedV4 K) T, ∃ εr δ Λz : ℝ, ∀ m, R.later.tail ≤ m →
        ∃ M : ClosedModel (Wseq m) (gseq m), Nonempty M.X ∧ ∀ x₀ : M.X,
          ∃ S : ClosedChainEZRowsSource_RGC K R M δ εr Λz, S.chain.x₀ = x₀ := by
  obtain ⟨T, hT⟩ := register_yields_chainEJAZ_RGC K hK A hA Wseq gseq hf hg
  refine ⟨T, hT.2.1, hT.1, hT.2.2.2.1, hT.2.2.2.2.1, fun R => ?_⟩
  obtain ⟨εr, -, Λz, δc, -, -, ht⟩ := (hT.2.2.2.2.2 R).2
  refine ⟨εr, δc, Λz, fun m hm => ?_⟩
  obtain ⟨M, F, hF⟩ := ht m hm
  have : ConnectedSpace (Wseq m).Carrier := (hf m).connected
  refine ⟨M, ⟨M.ψ.symm (Classical.arbitrary (Wseq m).Carrier)⟩, fun x₀ => ?_⟩
  obtain ⟨C, hC⟩ := hF.2.2.2.2.2.2 x₀
  exact ⟨⟨F, C⟩, hC.1⟩

end DifferentialGeometry.Geometry.Collapse
