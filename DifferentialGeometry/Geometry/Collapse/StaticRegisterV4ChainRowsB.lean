import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainRowsEZ
import DifferentialGeometry.Geometry.Fibration.ActualStageChainBasesApplications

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

abbrev ClosedBases74 {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) : Type :=
  Gaf02Bases S.chain.toChain S.chain.rough

namespace ClosedChainEZRowsSource_RGC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

def bases74 (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz) : ClosedBases74 S :=
  S.chain.bases_BAS

end ClosedChainEZRowsSource_RGC

namespace ClosedBases74

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
  {S : ClosedChainEZRowsSource_RGC K R M δ εr Λz}

theorem stageMap_ident_R74 (B : ClosedBases74 S) (j : Fin 3) (p : M.X) :
    S.toE_RGC.toRowsSource_RGC.stageMap j p =
      S.chain.toChain.Θ_BAS j (S.chain.toChain.stageMap_BAS j p) :=
  B.later.final_factor j p

theorem final_mapsTo_R74 (B : ClosedBases74 S) (j : Fin 3) :
    MapsTo (S.toE_RGC.toRowsSource_RGC.stageMap j)
      (gafStageDomain5_BAS S.F.family.toLocalChartPacketsC14.toLocalChartPackets j)
      (S.chain.toChain.finalBase_BAS j) :=
  B.later.mapsTo_final j

theorem fibre_eq_R74 (B : ClosedBases74 S) {j : Fin 3}
    {w₀ : BlockSpace (fun _ : CGPTag S.F.family.toLocalChartPacketsC14.toLocalChartFamily
      S.F.family.toLocalChartPacketsC14.zero => ℝ²)}
    (hw₀ : w₀ ∈ S.chain.toChain.markedBase_BAS j) {p : M.X}
    (hp : p ∈ S.chain.toChain.carrier_BAS j) :
    S.toE_RGC.toRowsSource_RGC.stageMap j p = S.chain.toChain.Θ_BAS j w₀ ↔
      S.chain.toChain.stageMap_BAS j p = w₀ :=
  Gaf02Bases.fibre_eq_BAS B hw₀ hp

end ClosedBases74

theorem register_yields_bases_R74 (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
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
          ∃ S : ClosedChainEZRowsSource_RGC K R M δ εr Λz, S.chain.x₀ = x₀ ∧
            ∃ B : ClosedBases74 S, B = S.bases74 ∧
              (∀ j p, S.toE_RGC.toRowsSource_RGC.stageMap j p =
                S.chain.toChain.Θ_BAS j (S.chain.toChain.stageMap_BAS j p)) ∧
              ∀ j, MapsTo (S.toE_RGC.toRowsSource_RGC.stageMap j)
                (gafStageDomain5_BAS S.F.family.toLocalChartPacketsC14.toLocalChartPackets j)
                (S.chain.toChain.finalBase_BAS j) := by
  obtain ⟨T, hTU, hv, hNb, hcw, hR⟩ := exists_closedChainEZRowsSource_RGC K hK A hA Wseq gseq hf hg
  refine ⟨T, hTU, hv, hNb, hcw, fun R => ?_⟩
  obtain ⟨εr, δ, Λz, ht⟩ := hR R
  refine ⟨εr, δ, Λz, fun m hm => ?_⟩
  obtain ⟨M, hne, hS⟩ := ht m hm
  refine ⟨M, hne, fun x₀ => ?_⟩
  obtain ⟨S, hS0⟩ := hS x₀
  refine ⟨S, hS0, S.bases74, rfl, ?_, ?_⟩
  · intro j p
    exact S.bases74.stageMap_ident_R74 j p
  · intro j
    exact S.bases74.final_mapsTo_R74 j

end DifferentialGeometry.Geometry.Collapse
