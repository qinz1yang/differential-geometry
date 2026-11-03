module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRows
public import DifferentialGeometry.Geometry.Fibration.StageChainEdpHeight
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRegisterBound
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterComplete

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

structure ClosedChainERowsSource (K : ℕ) {T : ClosedStaticThresholds (earlyDataShared K)}
    (R : ClosedStaticRegister (earlyDataShared K) T) {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} (M : ClosedModel W g) (δ εr Λz : ℝ) where
  F : ClosedFamilyInstanceDensity K R M δ εr Λz
  chain : StageChainWithAdjustmentBound F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections K
    (fun j => (earlyDataShared K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig R.stage.e R.stage.c
    (stageCwAt R.stage) (registerCadj K)

theorem ClosedStaticRegister.chain_scale_small {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared
    K)}
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw) (R : ClosedStaticRegister (earlyDataShared K)
      T) :
    100 * (gafDerivativeBound + 1) *
        (1 + gafCutoffConstant + 1 * stageCwAt R.stage 0 / R.stage.Sig 0) *
        R.later.scale.Λ * R.later.excl.Δ < 1 / 1000000 := by
  have hdom := R.stage.chain_scaleConstant_le hNb hcw
  have hC := R.later.regScale_Cρ
  have hΛ := R.later.Λ_pos
  have hΔ := R.later.Δ_pos
  have hΛΔ : 0 ≤ R.later.scale.Λ * R.later.excl.Δ := mul_nonneg hΛ.le hΔ.le
  have h1 := mul_le_mul_of_nonneg_right hdom hΛΔ
  have h2 : closedStaticScaleConstant (earlyDataShared K) T R.stage *
      (R.later.scale.Λ * R.later.excl.Δ) < 1 / 1000000 := by
    have e : closedStaticScaleConstant (earlyDataShared K) T R.stage *
        (R.later.scale.Λ * R.later.excl.Δ) = closedStaticScaleConstant (earlyDataShared K) T R.stage *
          R.later.excl.Δ * R.later.scale.Λ := by
      rw [← mul_assoc, mul_right_comm]
    rw [e]
    norm_num at hC ⊢
    exact hC
  have e2 : 100 * (gafDerivativeBound + 1) *
        (1 + gafCutoffConstant + 1 * stageCwAt R.stage 0 / R.stage.Sig 0) *
        R.later.scale.Λ * R.later.excl.Δ = 100 * (gafDerivativeBound + 1) *
        (1 + gafCutoffConstant + 1 * stageCwAt R.stage 0 / R.stage.Sig 0) *
        (R.later.scale.Λ * R.later.excl.Δ) := mul_assoc _ _ _
  rw [e2]
  exact h1.trans_lt h2

def ClosedStaticRegister.heightTol {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    (R : ClosedStaticRegister (earlyDataShared K) T) : ℝ :=
  50 * (R.stage.c 2 + 100 * (gafDerivativeBound + 1) *
    (1 + gafCutoffConstant + 1 * stageCwAt R.stage 0 / R.stage.Sig 0) * R.later.scale.Λ *
      R.later.excl.Δ)

theorem ClosedStaticRegister.heightTol_eq {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
    (R : ClosedStaticRegister (earlyDataShared K) T) :
    R.heightTol = 50 * (R.stage.c 2 + 100 * (gafDerivativeBound + 1) *
      (1 + gafCutoffConstant + 1 * stageCwAt R.stage 0 / R.stage.Sig 0) * R.later.scale.Λ *
        R.later.excl.Δ) :=
  rfl

namespace ClosedChainERowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

def toRowsSource (S : ClosedChainERowsSource K R M δ εr Λz) :
    ClosedChainRowsSource K R M δ εr Λz where
  F := S.F
  sel := S.chain.toChain.sel
  hsel := S.chain.toChain.hsel
  chain := S.chain.toChain
  chain_sel := rfl

theorem adj_eq (S : ClosedChainERowsSource K R M δ εr Λz) :
    S.toRowsSource.adj = S.chain.toChain.E :=
  rfl

theorem scale_eq (S : ClosedChainERowsSource K R M δ εr Λz) :
    S.toRowsSource.scale = S.chain.toChain.scale :=
  rfl

theorem sel_eq (S : ClosedChainERowsSource K R M δ εr Λz) :
    S.toRowsSource.sel 0 = S.chain.planes₀.rsel S.chain.x₀ ∧
      S.toRowsSource.sel 1 = S.chain.planes₁.rsel S.chain.x₀ ∧
      S.toRowsSource.sel 2 = S.chain.planes₂.rsel S.chain.x₀ :=
  S.chain.sel_eq

theorem plane_eq (S : ClosedChainERowsSource K R M δ εr Λz) :
    S.chain.toChain.plane 0 = S.chain.planes₀.plane ∧
      S.chain.toChain.plane 1 = S.chain.planes₁.plane ∧
      S.chain.toChain.plane 2 = S.chain.planes₂.plane :=
  S.chain.plane_eq

theorem adj_close (S : ClosedChainERowsSource K R M δ εr Λz) (p : M.X) :
    ‖S.chain.toChain.E p - cgpGlobalMap S.F.family.toLocalChartFamily S.F.family.zero p‖ <
      R.stage.c 2 * S.F.ρ p :=
  S.chain.toChain.stage_error_lt.2.2 p

theorem eps_lt_one (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared
    K)))
    (S : ClosedChainERowsSource K R M δ εr Λz) : R.later.err.co.ε < 1 := by
  obtain ⟨-, -, -, hrows⟩ := hT.complete_caps
  have hsc : ClosedStrategyBelow T (scaleStrategy (earlyDataShared K)) :=
    hrows.transitive ((ClosedStaticThresholds.inf_below_left _ _).transitive
      (ClosedStaticThresholds.inf_below_left _ _))
  obtain ⟨-, -, -, hb, -, -⟩ := closedScaleBudget_of_below hsc R
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hγc, -⟩ := S.chain.toChain.std
  have hΔΛ : 0 ≤ 300 * R.later.excl.Δ * R.later.scale.Λ := by
    have := R.later.Λ_pos
    have := R.later.Δ_pos
    positivity
  have hsq := Real.sqrt_nonneg (504000 / R.later.excl.Δ + 3780 * R.later.err.bd.τ)
  have hε := R.later.ε_pos
  linarith [hγc.2]

theorem height_fun (S : ClosedChainERowsSource K R M δ εr Λz) :
    S.toRowsSource.height = fun z => EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector S.F.family.toLocalChartFamily S.F.family.zero (S.chain.toChain.E z)) /
        S.chain.toChain.scale z :=
  by
    unfold ClosedChainRowsSource.height ClosedChainERowsSource.toRowsSource
      StageChain.rowsHeight StageChain.rowsAxis
    simp only [gafHeightVector, blockVectorCLM_apply, cgpEdgeTag]
    all_goals rfl

theorem edge_height
    (hT : ClosedStrategyBelow T (closedStrategyCompleteC (earlyDataShared K)))
    (hNb : T.Nb = maxNb) (hcw : T.cw = maxCw)
    (S : ClosedChainERowsSource K R M δ εr Λz) {j : M.X} (hj : j ∈ S.F.family.edge.centres) :
    R.heightTol < 1 / 1000 ∧
    (∀ p ∈ ball j (100 * R.later.excl.Δ * S.F.ρ j), |S.F.family.edge.coord j p| <
        5 * R.later.excl.Δ → 3 / 10 * R.later.excl.Δ ≤ S.F.family.edge.smoothing p / S.F.ρ p →
      S.F.family.edge.smoothing p / S.F.ρ p < 5 * R.later.excl.Δ →
        |S.toRowsSource.height p - S.F.family.edge.smoothing p / S.F.ρ p| <
          R.heightTol) ∧
    ∀ p ∈ ball j (100 * R.later.excl.Δ * S.F.ρ j), |S.F.family.edge.coord j p| <
        5 * R.later.excl.Δ → 3 / 10 * R.later.excl.Δ < S.F.family.edge.smoothing p / S.F.ρ p →
      S.F.family.edge.smoothing p / S.F.ρ p < 5 * R.later.excl.Δ →
      ∀ W : TangentSpace 𝓘(ℝ, E3) p, (S.F.ρ j)⁻¹ ^ 2 * M.gX.inner p W W = 1 →
        |mvfderiv 𝓘(ℝ, E3) S.toRowsSource.height p W -
            mvfderiv 𝓘(ℝ, E3) (fun z => S.F.family.edge.smoothing z / S.F.ρ z) p W| <
          R.heightTol :=
by
  have hEH := S.chain.toChain.edge_height (L := S.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections)
    (stageCwAt_nonneg R.stage 0) R.stage.sig_zero_le R.stage.c_two_bounds.2.2.1
    (R.chain_scale_small hNb hcw) R.later.ε_pos.le (S.eps_lt_one hT) hj
  rw [R.heightTol_eq, S.height_fun]
  exact hEH

end ClosedChainERowsSource

end DifferentialGeometry.Geometry.Collapse
