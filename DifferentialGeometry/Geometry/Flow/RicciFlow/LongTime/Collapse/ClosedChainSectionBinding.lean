import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainPbr
import DifferentialGeometry.Geometry.Collapse.ClosedChainSelection
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ClosedChainRealization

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

theorem closed_binding (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedStaticThresholds (earlyDataShared K),
      ClosedStaticStrategyRefines T (closedStrategyCompleteC (earlyDataShared K)) ∧
      PartialClosedStaticThresholdValidityRows K A Wseq gseq (earlyDataShared K) T ∧
      Nonempty (ClosedStaticRegister (earlyDataShared K) T) ∧
      ∀ R : ClosedStaticRegister (earlyDataShared K) T,
        ((∀ j, 0 < (earlyDataShared K).Ξ j (R.stage.Γ j) ∧ 0 < R.stage.Sig j ∧
            128 * ((earlyDataShared K).Ξ j (R.stage.Γ j))⁻¹ * R.stage.Sig j ≤ 1 / 5 ∧
            0 ≤ R.stage.e j) ∧
          5 / 3 * (earlyDataShared K).Ξ 0 (R.stage.Γ 0) * R.stage.Sig 0 < R.stage.c 0 ∧
          R.stage.c 0 ≤ 1 / 512 ∧
          (5 / 3 * (earlyDataShared K).Ξ 0 (R.stage.Γ 0) * R.stage.Sig 0 * gafCutoffConstant *
              gafDerivativeBound + (earlyDataShared K).Ξ 0 (R.stage.Γ 0) * gafDerivativeBound +
              R.stage.e 0) < R.stage.c 0 ∧
          R.stage.c 0 ≤ 4 * gafKappa / 5 ∧ R.stage.c 0 ≤ 3 * R.stage.Sig 1 / 10 ∧
          (R.stage.c 0 + (5 / 3 * (earlyDataShared K).Ξ 1 (R.stage.Γ 1) * R.stage.Sig 1 +
              (1 + (earlyDataShared K).Ξ 1 (R.stage.Γ 1)) * R.stage.c 0)) < R.stage.c 1 ∧
          R.stage.c 1 ≤ 1 / 512 ∧
          ((5 / 3 * (earlyDataShared K).Ξ 1 (R.stage.Γ 1) * R.stage.Sig 1 +
              (1 + (earlyDataShared K).Ξ 1 (R.stage.Γ 1)) * R.stage.c 0) * gafCutoffConstant *
              (gafDerivativeBound + R.stage.c 0) +
              (earlyDataShared K).Ξ 1 (R.stage.Γ 1) * (gafDerivativeBound + R.stage.c 0) +
              R.stage.e 1 + 2 * R.stage.c 0) < R.stage.c 1 ∧
          R.stage.c 1 ≤ 4 * gafKappa / 5 ∧ R.stage.c 1 ≤ 3 * R.stage.Sig 2 / 10 ∧
          (R.stage.c 1 + (5 / 3 * (earlyDataShared K).Ξ 2 (R.stage.Γ 2) * R.stage.Sig 2 +
              (1 + (earlyDataShared K).Ξ 2 (R.stage.Γ 2)) * R.stage.c 1)) < R.stage.c 2 ∧
          R.stage.c 2 ≤ 1 / 512 ∧
          ((5 / 3 * (earlyDataShared K).Ξ 2 (R.stage.Γ 2) * R.stage.Sig 2 +
              (1 + (earlyDataShared K).Ξ 2 (R.stage.Γ 2)) * R.stage.c 1) * gafCutoffConstant *
              (gafDerivativeBound + R.stage.c 1) +
              (earlyDataShared K).Ξ 2 (R.stage.Γ 2) * (gafDerivativeBound + R.stage.c 1) +
              R.stage.e 2 + 2 * R.stage.c 1) < R.stage.c 2) ∧
        100 * (gafDerivativeBound + 1) *
            (1 + gafCutoffConstant + 1 * stageCwAt R.stage 0 / R.stage.Sig 0) ≤
          closedStaticScaleConstant (earlyDataShared K) T R.stage ∧
        (∀ j, 2 * stageCwAt R.stage j / R.stage.Sig j ≤
          closedStaticScaleConstant (earlyDataShared K) T R.stage / 100) ∧
        closedStaticScaleConstant (earlyDataShared K) T R.stage * R.later.excl.Δ *
          R.later.scale.Λ < 1 / 10 ^ 6 ∧
        ∃ εr δ Λz : ℝ, ∀ m, R.later.tail ≤ m →
          ∃ M : ClosedModel (Wseq m) (gseq m),
            ∃ F : ClosedFamilyInstanceDensity K R M δ εr Λz,
              ∃ sel : Fin 3 → BlockSpace (fun _ : GlobalBlockIndex F.family.toLocalChartFamily
                  F.family.zero => ℝ²) → M.X,
                (∀ st, ∀ x ∈ gafCloudEnlarged F.family.toLocalChartFamily F.family.zero st,
                  cgpProjMap F.family.toLocalChartFamily F.family.zero
                    (gafStageTags F.family.toLocalChartFamily F.family.zero st) (sel st x) = x) ∧
                ∃ C : StageChain F.family.toLocalChartAtlas K
                    (fun j => (earlyDataShared K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig
                    R.stage.e R.stage.c (stageCwAt R.stage),
                  C.sel = sel := by
  obtain ⟨T, hv, hTU, -, hNb, hcw, hR⟩ := register_yields_chain K hK A hA Wseq gseq hf hg
  refine ⟨T, hTU, hv, exists_closedStaticRegister _ T, fun R => ⟨R.stage.chain_numbers,
    R.stage.chain_scaleConstant_le hNb hcw, R.stage.smv_le_scaleConstant hNb hcw,
    R.later.regScale_Cρ, ?_⟩⟩
  obtain ⟨-, εr, -, Λz, δc, -, -, ht⟩ := hR R
  refine ⟨εr, δc, Λz, fun m hm => ?_⟩
  obtain ⟨M, F, -, -, -, -, -, -, hchain⟩ := ht m hm
  have : ConnectedSpace (Wseq m).Carrier := (hf m).connected
  have : Nonempty M.X := ⟨M.ψ.symm (Classical.arbitrary (Wseq m).Carrier)⟩
  obtain ⟨sel, hsel⟩ := exists_gafSelection F.family.toLocalChartAtlas
  obtain ⟨C, hC, -⟩ := hchain sel hsel
  exact ⟨M, F, sel, hsel, C, hC⟩

end DifferentialGeometry.Geometry.Collapse
