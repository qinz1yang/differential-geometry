import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterRowBounds
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesCore
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryFibrationRows
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryEarlyThresholds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryEarlyWithChoice
import DifferentialGeometry.Geometry.Collapse.BoundaryEarlyStaged
import DifferentialGeometry.Geometry.Collapse.BoundaryParameterThresholds
import DifferentialGeometry.Geometry.Collapse.BoundarySequenceAssignmentJoint
import DifferentialGeometry.Geometry.Collapse.CurvatureScale
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySupplySlots
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedData
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedTransfer
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageChainWithBounds
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorCompletion
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPairData
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySupply
import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily
import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyParameterRefinement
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

namespace BoundaryEarlyOver

variable {Θ : BoundaryParameterThresholds} (E : BoundaryEarlyOver Θ)

theorem a4_numerics {P : LocalChartFamilyParameters}
    (hEP : E.toBoundaryEarlyParams = P.toBdryParams) :
    E.β 2 ≤ 1 / 10000000 ∧ E.γ ≤ 1 / 2 ∧ E.γ + E.β 2 < 1 / 10 ∧ E.σc ≤ 1 / 4 ∧
      E.b ≤ 1 / (1000 * E.Δ) := by
  have eβ₂ : E.β₂ = P.β₂ := congrArg (fun q : BoundaryEarlyParams => q.β₂) hEP
  have eγ : E.γ = P.γ := congrArg (fun q : BoundaryEarlyParams => q.γ) hEP
  have eσc : E.σc = P.σc := congrArg (fun q : BoundaryEarlyParams => q.σc) hEP
  have hβ : E.β 2 ≤ 1 / 10000000 := by
    rw [E.β_two, eβ₂]
    exact P.β₂_le7
  have hγ : E.γ ≤ 1 / 20 := by
    rw [eγ]
    linarith [P.γ_le_γT, P.γT_le]
  have hΔ := E.Δ_pos
  have hb : E.b ≤ 1 / (1000 * E.Δ) := by
    have h3 := E.b'_lt
    rw [lt_div_iff₀ (by positivity)] at h3
    rw [le_div_iff₀ (by positivity)]
    have h12 : E.b ≤ E.b' / 10000000000 := by linarith [E.b_lt_s, E.s_lt_b']
    have hb0 := E.b_pos
    nlinarith [mul_le_mul_of_nonneg_right h12 (by positivity : (0 : ℝ) ≤ 1000 * E.Δ)]
  exact ⟨hβ, by linarith, by linarith, by rw [eσc]; linarith [P.sigma_c_le_one_over_ten_pow_ten], hb⟩

end BoundaryEarlyOver

theorem r1_of_theta_le {ϑ₀ θ : ℝ} {eg : Fin 3 → ℝ}
    (hϑ : ϑ₀ ≤ min (eg 0) (min (eg 1) (eg 2)) / (16 * bmConst)) (hθ : θ ≤ ϑ₀) :
    ∀ j, 16 * bmConst * θ ≤ eg j := by
  have hP0 : 0 < 16 * bmConst := by linarith [one_le_bmConst]
  intro j
  have h1 : θ * (16 * bmConst) ≤ min (eg 0) (min (eg 1) (eg 2)) :=
    (le_div_iff₀ hP0).1 (hθ.trans hϑ)
  have hj : min (eg 0) (min (eg 1) (eg 2)) ≤ eg j := by
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  linarith

namespace BoundaryStageChainWithBounds

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
