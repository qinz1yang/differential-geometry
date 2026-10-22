import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainRows
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainEComplete
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEJAApplications
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEZeroBlock
import DifferentialGeometry.Geometry.Fibration.ActualStageChainEdpHeight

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

structure ClosedChainERowsSource_RGC (K : ℕ) {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    (R : ClosedRegisterV4 (earlyDataSharedV4 K) T) {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} (M : ClosedModel W g) (δ εr Λz : ℝ) where
  F : ClosedFamilyInstanceC14DV4 K R M δ εr Λz
  chain : Gaf02ChainEJA F.family.toLocalChartPacketsC14 K
    (fun j => (earlyDataSharedV4 K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig R.stage.e R.stage.c
    (stageCwAt_V4C R.stage) (registerCadj_RGC K)

theorem ClosedRegisterV4.chain_scale_small_RGC {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4
    K)}
    (hNb : T.Nb = maxNb_V4C) (hcw : T.cw = maxCw_V4C) (R : ClosedRegisterV4 (earlyDataSharedV4 K)
      T) :
    100 * (gafDerivativeBound + 1) *
        (1 + gafCutoffConstant + 1 * stageCwAt_V4C R.stage 0 / R.stage.Sig 0) *
        R.later.scale.Λ * R.later.excl.Δ < 1 / 1000000 := by
  have hdom := R.stage.chain_scaleConstant_le_RGC hNb hcw
  have hC := R.later.regScale_Cρ
  have hΛ := R.later.Λ_pos
  have hΔ := R.later.Δ_pos_VAL6
  have hΛΔ : 0 ≤ R.later.scale.Λ * R.later.excl.Δ := mul_nonneg hΛ.le hΔ.le
  have h1 := mul_le_mul_of_nonneg_right hdom hΛΔ
  have h2 : closedScaleConstantV4 (earlyDataSharedV4 K) T R.stage *
      (R.later.scale.Λ * R.later.excl.Δ) < 1 / 1000000 := by
    have e : closedScaleConstantV4 (earlyDataSharedV4 K) T R.stage *
        (R.later.scale.Λ * R.later.excl.Δ) = closedScaleConstantV4 (earlyDataSharedV4 K) T R.stage *
          R.later.excl.Δ * R.later.scale.Λ := by
      rw [← mul_assoc, mul_right_comm]
    rw [e]
    norm_num at hC ⊢
    exact hC
  have e2 : 100 * (gafDerivativeBound + 1) *
        (1 + gafCutoffConstant + 1 * stageCwAt_V4C R.stage 0 / R.stage.Sig 0) *
        R.later.scale.Λ * R.later.excl.Δ = 100 * (gafDerivativeBound + 1) *
        (1 + gafCutoffConstant + 1 * stageCwAt_V4C R.stage 0 / R.stage.Sig 0) *
        (R.later.scale.Λ * R.later.excl.Δ) := mul_assoc _ _ _
  rw [e2]
  exact h1.trans_lt h2

def ClosedRegisterV4.heightTol_RGC {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    (R : ClosedRegisterV4 (earlyDataSharedV4 K) T) : ℝ :=
  50 * (R.stage.c 2 + 100 * (gafDerivativeBound + 1) *
    (1 + gafCutoffConstant + 1 * stageCwAt_V4C R.stage 0 / R.stage.Sig 0) * R.later.scale.Λ *
      R.later.excl.Δ)

theorem ClosedRegisterV4.heightTol_eq_RGC {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
    (R : ClosedRegisterV4 (earlyDataSharedV4 K) T) :
    R.heightTol_RGC = 50 * (R.stage.c 2 + 100 * (gafDerivativeBound + 1) *
      (1 + gafCutoffConstant + 1 * stageCwAt_V4C R.stage 0 / R.stage.Sig 0) * R.later.scale.Λ *
        R.later.excl.Δ) :=
  rfl

namespace ClosedChainERowsSource_RGC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

def toRowsSource_RGC (S : ClosedChainERowsSource_RGC K R M δ εr Λz) :
    ClosedChainRowsSource_RGC K R M δ εr Λz where
  F := S.F
  sel := S.chain.toChain.sel
  hsel := S.chain.toChain.hsel
  chain := S.chain.toChain
  chain_sel := rfl

theorem adj_eq_RGC (S : ClosedChainERowsSource_RGC K R M δ εr Λz) :
    S.toRowsSource_RGC.adj = S.chain.toChain.E :=
  rfl

theorem scale_eq_RGC (S : ClosedChainERowsSource_RGC K R M δ εr Λz) :
    S.toRowsSource_RGC.scale = S.chain.toChain.scale :=
  rfl

theorem sel_eq_RGC (S : ClosedChainERowsSource_RGC K R M δ εr Λz) :
    S.toRowsSource_RGC.sel 0 = S.chain.planes₀.rsel S.chain.x₀ ∧
      S.toRowsSource_RGC.sel 1 = S.chain.planes₁.rsel S.chain.x₀ ∧
      S.toRowsSource_RGC.sel 2 = S.chain.planes₂.rsel S.chain.x₀ :=
  S.chain.sel_eq

theorem plane_eq_RGC (S : ClosedChainERowsSource_RGC K R M δ εr Λz) :
    S.chain.toChain.plane 0 = S.chain.planes₀.plane ∧
      S.chain.toChain.plane 1 = S.chain.planes₁.plane ∧
      S.chain.toChain.plane 2 = S.chain.planes₂.plane :=
  S.chain.plane_eq

theorem adj_close_RGC (S : ClosedChainERowsSource_RGC K R M δ εr Λz) (p : M.X) :
    ‖S.chain.toChain.E p - cgpGlobalMap S.F.family.toLocalChartFamily S.F.family.zero p‖ <
      R.stage.c 2 * S.F.ρ p :=
  S.chain.toChain.stage_error_lt.2.2 p

theorem eps_lt_one_RGC (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4
    K)))
    (S : ClosedChainERowsSource_RGC K R M δ εr Λz) : R.later.err.co.ε < 1 := by
  obtain ⟨-, -, -, hrows⟩ := hT.complete_caps_V4C
  have hsc : ClosedStrategyBelowV4 T (scaleStrategyV4 (earlyDataSharedV4 K)) :=
    hrows.trans_VAL6 ((ClosedThresholdsV4.inf_below_left_VAL6 _ _).trans_VAL6
      (ClosedThresholdsV4.inf_below_left_VAL6 _ _))
  obtain ⟨-, -, -, hb, -, -⟩ := closedScaleBudgetV4_of_below_VAL6 hsc R
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hγc, -⟩ := S.chain.toChain.std
  have hΔΛ : 0 ≤ 300 * R.later.excl.Δ * R.later.scale.Λ := by
    have := R.later.Λ_pos
    have := R.later.Δ_pos_VAL6
    positivity
  have hsq := Real.sqrt_nonneg (504000 / R.later.excl.Δ + 3780 * R.later.err.bd.τ)
  have hε := R.later.ε_pos
  linarith [hγc.2]

theorem height_fun_RGC (S : ClosedChainERowsSource_RGC K R M δ εr Λz) :
    S.toRowsSource_RGC.height = fun z => EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector S.F.family.toLocalChartFamily S.F.family.zero (S.chain.toChain.E z)) /
        S.chain.toChain.scale z :=
  by
    unfold ClosedChainRowsSource_RGC.height ClosedChainERowsSource_RGC.toRowsSource_RGC
      Gaf02Chain.rowsHeight_RGC Gaf02Chain.rowsAxis_RGC
    simp only [gafHeightVector, blockVectorCLM_apply, cgpEdgeTag]
    all_goals rfl

theorem edge_height_RGC
    (hT : ClosedStrategyBelowV4 T (closedStrategyCompleteV4C (earlyDataSharedV4 K)))
    (hNb : T.Nb = maxNb_V4C) (hcw : T.cw = maxCw_V4C)
    (S : ClosedChainERowsSource_RGC K R M δ εr Λz) {j : M.X} (hj : j ∈ S.F.family.edge.centres) :
    R.heightTol_RGC < 1 / 1000 ∧
    (∀ p ∈ ball j (100 * R.later.excl.Δ * S.F.ρ j), |S.F.family.edge.coord j p| <
        5 * R.later.excl.Δ → 3 / 10 * R.later.excl.Δ ≤ S.F.family.edge.smoothing p / S.F.ρ p →
      S.F.family.edge.smoothing p / S.F.ρ p < 5 * R.later.excl.Δ →
        |S.toRowsSource_RGC.height p - S.F.family.edge.smoothing p / S.F.ρ p| <
          R.heightTol_RGC) ∧
    ∀ p ∈ ball j (100 * R.later.excl.Δ * S.F.ρ j), |S.F.family.edge.coord j p| <
        5 * R.later.excl.Δ → 3 / 10 * R.later.excl.Δ < S.F.family.edge.smoothing p / S.F.ρ p →
      S.F.family.edge.smoothing p / S.F.ρ p < 5 * R.later.excl.Δ →
      ∀ W : TangentSpace 𝓘(ℝ, E3) p, (S.F.ρ j)⁻¹ ^ 2 * M.gX.inner p W W = 1 →
        |mvfderiv 𝓘(ℝ, E3) S.toRowsSource_RGC.height p W -
            mvfderiv 𝓘(ℝ, E3) (fun z => S.F.family.edge.smoothing z / S.F.ρ z) p W| <
          R.heightTol_RGC :=
by
  have hEH := S.chain.toChain.edge_height_EH_EDPE (L := S.F.family.toLocalChartPacketsC14)
    (stageCwAt_nonneg_V4C R.stage 0) R.stage.sig_zero_le_RGC R.stage.c_two_bounds_RGC.2.2.1
    (R.chain_scale_small_RGC hNb hcw) R.later.ε_pos.le (S.eps_lt_one_RGC hT) hj
  rw [R.heightTol_eq_RGC, S.height_fun_RGC]
  exact hEH

end ClosedChainERowsSource_RGC

theorem exists_closedChainERowsSource_RGC (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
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
          ∃ S : ClosedChainERowsSource_RGC K R M δ εr Λz, S.chain.x₀ = x₀ := by
  obtain ⟨T, hv, hTU, -, hNb, hcw, hR⟩ := register_yields_chainEJA_RGC K hK A hA Wseq gseq hf hg
  refine ⟨T, hTU, hv, hNb, hcw, fun R => ?_⟩
  obtain ⟨-, εr, -, Λz, δc, -, -, ht⟩ := hR R
  refine ⟨εr, δc, Λz, fun m hm => ?_⟩
  obtain ⟨M, F, -, -, -, -, -, -, hchain⟩ := ht m hm
  have : ConnectedSpace (Wseq m).Carrier := (hf m).connected
  refine ⟨M, ⟨M.ψ.symm (Classical.arbitrary (Wseq m).Carrier)⟩, fun x₀ => ?_⟩
  obtain ⟨C, hC, -⟩ := hchain x₀
  exact ⟨⟨F, C⟩, hC⟩

end DifferentialGeometry.Geometry.Collapse
