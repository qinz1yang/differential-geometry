import DifferentialGeometry.Geometry.Collapse.BoundaryEarlyBetaBounds
import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterRowBounds
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesFromEdgeAndSlimCharts
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainCuspFrontRow
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryFibrationRows
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryEarlyThresholds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryEarlyWithChoice
import DifferentialGeometry.Geometry.Collapse.BoundaryParameterThresholds
import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterExt
import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterOver
import DifferentialGeometry.Geometry.Collapse.BoundarySequenceAssignmentJoint
import DifferentialGeometry.Geometry.Collapse.CurvatureScale
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySupplySlots
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedData
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageChainWithBounds
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorCompletion
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPairData
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySupply
import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily
import DifferentialGeometry.Geometry.Collapse.StaticCounterexamples
import DifferentialGeometry.Geometry.TensorField.Defs
import DifferentialGeometry.Topology.Manifold.Orientation
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

attribute [local instance] BoundaryStandingSequence.conn

structure EarlyRowReady {Θ : BoundaryParameterThresholds}
    {χ : BoundaryChainThresholds} (E : BoundaryEarlyOverX Θ χ) (Cρ : ℝ) : Prop where
  e_lt : E.e < 1 / 1000
  hC : Cρ * E.Λ * E.Δ < 1 / 1000000
  three_βc : 3 * E.βc ≤ E.β₂
  β₂_le7 : E.β₂ ≤ 1 / 10000000
  γ_le : E.γ ≤ 1 / 20

structure RegisterRowReady {Θ : BoundaryParameterThresholds}
    {E : BoundaryEarlyOver Θ} {V : ℝ} (R : BoundaryRegisterOver E V) (c2 : ℝ) :
    Prop where
  rd_mul : 20 * (c2 + 1) * R.rd < 1 / 1000000

structure MemberRowReady {Θ : BoundaryParameterThresholds}
    (E : BoundaryEarlyOver Θ) (m : ℕ) : Prop where
  index : 32 * (1000000 * E.Δ) ≤ ((m + 1 : ℕ) : ℝ)

theorem tau_le {Θ : BoundaryParameterThresholds} (E : BoundaryEarlyOver Θ) :
    E.τ ≤ 1 / 10 ^ 8 := by
  have h1 := E.τ_sqrt
  have hε := E.ε_lt
  have hε0 := E.ε_pos
  have hs : 0 ≤ Real.sqrt E.τ := Real.sqrt_nonneg _
  have hτ : Real.sqrt E.τ ^ 2 = E.τ := Real.sq_sqrt E.τ_pos.le
  have h2 : Real.sqrt E.τ ≤ 1 / 10 ^ 4 := by nlinarith
  rw [← hτ]
  nlinarith

theorem b_le_inv {Θ : BoundaryParameterThresholds} (E : BoundaryEarlyOver Θ) :
    E.b ≤ 1 / (1000 * E.Δ) := by
  have hΔ := E.Δ_pos
  have h3 := E.b'_lt
  rw [lt_div_iff₀ (by positivity)] at h3
  rw [le_div_iff₀ (by positivity)]
  have h12 : E.b ≤ E.b' / 10000000000 := by linarith [E.b_lt_s, E.s_lt_b']
  have hb0 := E.b_pos
  nlinarith [mul_le_mul_of_nonneg_right h12 (by positivity : (0 : ℝ) ≤ 1000 * E.Δ)]

namespace EarlyRowReady

variable {Θ : BoundaryParameterThresholds} {χ : BoundaryChainThresholds}
  {E : BoundaryEarlyOverX Θ χ} {Cρ : ℝ} (ea : EarlyRowReady E Cρ)

include ea in
theorem f1_premises : 3 * E.βc ≤ E.β 2 ∧ E.β 2 < 1 ∧ 0 ≤ E.γ ∧ E.γ ≤ 3 / 4 ∧
    Cρ * E.Λ * E.Δ < 1 / 1000000 := by
  have h2 : E.β 2 = E.β₂ := E.β_two
  refine ⟨by rw [h2]; exact ea.three_βc, ?_, E.γ_pos.le, by linarith [ea.γ_le], ea.hC⟩
  rw [h2]
  linarith [ea.β₂_le7]

include ea in
theorem f3_premises : E.εr < 1 / 2 ∧ E.e ≤ 1 / 1000 :=
  ⟨E.toBoundaryEarlyOver.εr_lt_half, ea.e_lt.le⟩

include ea in
theorem a4_premises : E.β 2 ≤ 1 / 10000000 ∧ E.γ ≤ 1 / 2 ∧ E.γ + E.β 2 < 1 / 10 ∧
    E.μ ≤ 1 / 10 ^ 8 ∧ E.τ ≤ 1 / 10 ^ 8 ∧ E.σc ≤ 1 / 1000 ∧ E.b ≤ 1 / (1000 * E.Δ) ∧
    0 ≤ E.ε ∧ E.ε < 1 ∧ 0 < E.γc ∧ E.γc ≤ 1 / 100 ∧ E.βc ≤ 1 / 100000 := by
  have h2 : E.β 2 = E.β₂ := E.β_two
  obtain ⟨hε0, hε, hγc, hγc1, hβc1⟩ := E.toBoundaryEarlyOver.edgeParent_numerics
  refine ⟨by rw [h2]; exact ea.β₂_le7, by linarith [ea.γ_le], ?_, E.μ_le8,
    tau_le E.toBoundaryEarlyOver, E.σc_le_milli,
    b_le_inv E.toBoundaryEarlyOver, hε0, hε, hγc, hγc1, hβc1⟩
  rw [h2]
  linarith [ea.β₂_le7, ea.γ_le]

end EarlyRowReady

namespace RegisterRowReady

variable {Θ : BoundaryParameterThresholds} {E : BoundaryEarlyOver Θ} {V : ℝ}
  {R : BoundaryRegisterOver E V} {c2 : ℝ} (rr : RegisterRowReady R c2)

include rr in
theorem rdBlock : 0 < R.rd ∧ R.rd < 1 / 10000 ∧ 20 * (c2 + 1) * R.rd < 1 / 1000000 :=
  ⟨R.rd_pos, R.rd_lt_ten_thousandth, rr.rd_mul⟩

end RegisterRowReady

namespace BoundaryStageChainWithBounds

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
