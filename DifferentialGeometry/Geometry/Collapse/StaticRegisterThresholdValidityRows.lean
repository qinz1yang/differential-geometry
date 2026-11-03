module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterBranchOuts
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterRowOuts
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterThresholdValidity
public import DifferentialGeometry.Geometry.Fibration.StageClouds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

def closedRowConclusions {K : ℕ} {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
    {R : ClosedStaticRegister D T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (F : ClosedFamilyInstanceAtRegister K R M δ εr Λz) : Prop :=
  circleCoordDifferentialAlmostIsometry F.family.toLocalChartAtlas ∧
  circleRawAlignment F.family.toLocalChartAtlas R.later.circle.E ∧
  circleZeroCoisometricComparison F.family.toLocalChartAtlasWithZeroShell R.later.circle.θ₂ ∧
  circleEdgeSmoothingDichotomy F.family.toLocalChartAtlas R.later.circle.θ₂ ∧
  circleGraphApproximation F.family (R.stage.e 0) ∧
  circlePlaneApproximation F.family (R.stage.Γ 0) (R.stage.Sig 0) (R.stage.e 0) ∧
  edgeRawSignAlignment F.family.toLocalChartFamilyE R.later.circle.E ∧
  edgeCoordinateComparison F.family.toLocalChartAtlasWithSlimValueAndZeroShell R.later.circle.θe ∧
  edgeGraphApproximation F.family.toLocalChartAtlasWithSlimValueAndZeroShell (R.stage.e 1) ∧
  edgePlaneApproximation F.family (R.stage.Γ 1) (R.stage.Sig 1) (R.stage.e 1) ∧
  slimComparison F.family.toLocalChartAtlasWithResidual ∧
  slimRawSignAlignment F.family.toLocalChartFamilyQ R.later.circle.E ∧
  slimZeroComparison F.family.toLocalChartAtlasWithSlimValueAndZeroShell R.later.circle.θs
    (R.later.circle.θs ^ 2 / (2 * 10 ^ 6)) ∧
  slimGraphApproximation F.family.toLocalChartAtlasWithSlimValueAndZeroShell (R.stage.e 2) ∧
  slimPlaneApproximation F.family (R.stage.Γ 2) (R.stage.Sig 2) (R.stage.e 2)

def closedScaleBudget {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
    (R : ClosedStaticRegister D T) : Prop :=
  R.later.excl.Δ * R.later.scale.Λ * 2000000 ≤ 1 / 100 ∧
  R.later.scale.Λ < 1 / (1000000 * R.later.excl.Δ) ∧
  100 * R.later.excl.Δ * R.later.scale.Λ ≤ 1 / 1000000 ∧
  2 * R.later.err.co.ε + 300 * R.later.excl.Δ * R.later.scale.Λ +
      Real.sqrt (504000 / R.later.excl.Δ + 3780 * R.later.err.bd.τ) < R.later.circle.γc / 1000 ∧
  R.later.scale.Λ < R.later.err.wk.s' / (100000000 * R.later.excl.Δ ^ 2) ∧
  100 * R.later.excl.Δ * R.later.scale.Λ ≤ 1 / 10 ^ 8

structure PartialClosedStaticThresholdValidityRows (K : ℕ) (A : ℝ → ℝ)
    (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (D : ClosedEarlyData) (T : ClosedStaticThresholds D) : Prop
    extends PartialClosedStaticThresholdValidity K A Wseq gseq D T where
  C_ge : ∀ j, gafGraphConst j ≤ D.C j
  scale_budget : ∀ R : ClosedStaticRegister D T, closedScaleBudget R
  rows : ∀ (R : ClosedStaticRegister D T) (δ εr Λz : ℝ), εr < R.later.err.co.ε₀ →
    20 * Λz ≤ R.later.split.T₀ → ∀ m (M : ClosedModel (Wseq m) (gseq m))
    (F : ClosedFamilyInstanceAtRegister K R M δ εr Λz), closedRowConclusions F

namespace PartialClosedStaticThresholdValidityRows

variable {K : ℕ} {A : ℝ → ℝ} {Wseq : ℕ → CompactCarrier.{u}}
  {gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier}
  {D : ClosedEarlyData} {T : ClosedStaticThresholds D}

theorem exists_family_rows_on_tail
    (hv : PartialClosedStaticThresholdValidityRows K A Wseq gseq D T)
    (hf : ∀ m, ClosedMemberFacts (Wseq m)) (R : ClosedStaticRegister D T) :
    ∃ N : ℕ, R.later.tail ≤ N ∧ ∃ δ εr Λz : ℝ, 20 * Λz ≤ R.later.split.T₀ ∧
      εr < R.later.err.co.ε₀ ∧ ∀ m, N ≤ m → ∃ M : ClosedModel (Wseq m) (gseq m),
        ∃ F : ClosedFamilyInstanceAtRegister K R M δ εr Λz, closedRowConclusions F := by
  obtain ⟨εrF, δ'F, ΛzF, h⟩ := hv.family hf
  obtain ⟨-, -, hcap, -, -, hT, δ, -, -, ht⟩ := h R
  have hT₀ := hT.trans ((le_max_right _ _).trans R.later.T₀_ge)
  refine ⟨R.later.tail, le_rfl, δ, _, _, hT₀, hcap, fun m hm => ?_⟩
  obtain ⟨M, ⟨F⟩, -, -⟩ := ht m hm
  exact ⟨M, F, hv.rows R δ _ _ hcap hT₀ m M F⟩

theorem graph_derivative_le_C
    (hv : PartialClosedStaticThresholdValidityRows K A Wseq gseq D T) {R : ClosedStaticRegister D T}
    {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g}
    {δ εr Λz : ℝ} (F : ClosedFamilyInstanceAtRegister K R M δ εr Λz) (hF : closedRowConclusions F) (i : M.X)
    (hi : i ∈ F.family.circle.centres) :
    ∃ Φ : ℝ² → BlockSpace (fun _ : GlobalBlockIndex F.family.toLocalChartFamily F.family.zero => ℝ²),
      ContDiff ℝ ∞ Φ ∧ ∀ a, ‖fderiv ℝ Φ a‖ ≤ D.C 0 ∧ ‖fderiv ℝ (fderiv ℝ Φ) a‖ ≤ D.C 0 := by
  obtain ⟨Φ, hΦ, -, hb, -⟩ := hF.2.2.2.2.1 i hi
  have hC : tcpGraphConst ≤ D.C 0 := hv.C_ge 0
  exact ⟨Φ, hΦ, fun a => ⟨(hb a).1.trans hC, (hb a).2.trans hC⟩⟩

end PartialClosedStaticThresholdValidityRows

theorem ClosedStaticRegister.tcp_scale_budget {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
    (hC : ∀ j, gafGraphConst j ≤ D.C j) (R : ClosedStaticRegister D T) :
    1000 * tcpGraphConst * R.later.excl.Δ * R.later.scale.Λ < R.stage.e 0 := by
  have hreg := R.later.regScale_e
  have hC0 := D.C_pos 0
  have hΔΛ : 0 ≤ R.later.excl.Δ * R.later.scale.Λ :=
    mul_nonneg R.later.Δ_pos.le R.later.Λ_pos.le
  have hT : tcpGraphConst ≤ D.C 0 := hC 0
  rw [lt_div_iff₀ (by positivity)] at hreg
  calc 1000 * tcpGraphConst * R.later.excl.Δ * R.later.scale.Λ
      = 1000 * tcpGraphConst * (R.later.excl.Δ * R.later.scale.Λ) := by ring
    _ ≤ 1000 * D.C 0 * (R.later.excl.Δ * R.later.scale.Λ) := by gcongr
    _ = R.later.excl.Δ * R.later.scale.Λ * (1000 * D.C 0) := by ring
    _ < R.stage.e 0 := hreg

theorem ClosedStaticChoices.twelve_hundred_le_Δ {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
    {st : ClosedStage D} (la : ClosedStaticChoices D T st) : 1200 ≤ la.excl.Δ := by
  have h := la.Δ_gt
  have h1 : (10 : ℝ) ^ 6 < la.excl.Δ := (le_max_left _ _).trans_lt h
  linarith

end DifferentialGeometry.Geometry.Collapse
