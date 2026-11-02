import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterRowBounds
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesCore
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryFibrationRows
import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterSmallParameterBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryEarlyThresholds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryEarlyWithChoice
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryRegisterRowNumerics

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

end BoundaryEarlyOver

theorem exists_boundaryRegister_rowPremises_index {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w} {Ch : Type}
    {egOf : Ch → Fin 3 → ℝ} (EW : BoundaryEarlyWithChoice K hK A hA egOf)
    (Sq : BoundaryStandingSequence K A
      (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar) (c2 : ℝ) :
    EW.θ < 1 / 100 ∧ ∃ V : ℝ, ∃ R : BoundaryRegisterOverChainScale EW.early V,
      0 < R.rd ∧ R.rd < 1 / 10000 ∧ 20 * (c2 + 1) * R.rd < 1 / 1000000 ∧
      ∃ n₀ : ℕ, ∀ m, n₀ ≤ m → BoundaryMemberOutputWithChainScale Sq m R ∧
        1000 * boundaryCounterexampleRatio Sq.δ₀ (m + 1) ^ 2 <
          EW.early.w / (2 * (1 + 2 * EW.early.Λ⁻¹) ^ 3) * min (1 / 2) (R.rd / 4) ^ 2 ∧
        32 * (1000000 * EW.early.Δ) ≤ ((m + 1 : ℕ) : ℝ) := by
  obtain ⟨hθ, V, R, h1, h2, h3, n₀, hmem⟩ := exists_boundaryRegister_rowPremises EW Sq c2
  refine ⟨hθ, V, R, h1, h2, h3, max n₀ ⌈32 * (1000000 * EW.early.Δ)⌉₊, fun m hm => ?_⟩
  obtain ⟨hm1, hm2⟩ := hmem m ((le_max_left _ _).trans hm)
  refine ⟨hm1, hm2, ?_⟩
  have hc : 32 * (1000000 * EW.early.Δ) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)
  have hm' : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  linarith

variable {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
  {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w} {Ch : Type}
  {egOf : Ch → Fin 3 → ℝ} {EW : BoundaryEarlyWithChoice K hK A hA egOf}
  {Sq : BoundaryStandingSequence K A
    (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar}
  {V : ℝ} {R : BoundaryRegisterOverChainScale EW.early V} {m : ℕ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) ((Sq.W m).pieceInterior ⊤) 3}
  {S : BoundarySupply K A EW.early.β R.βd R.εN EW.early.Λ EW.early.w EW.early.Δ EW.early.σs
    EW.early.σc EW.early.μ EW.early.b EW.early.s EW.early.b' EW.early.s' EW.early.ε EW.early.γc
    EW.early.βc R.Lmax EW.early.τ EW.early.γ R.δlocal EW.early.εr EW.early.e EW.early.T V
    EW.early.vs EW.early.ζ EW.early.Λz EW.θ (Sq.W m) (Sq.g m)
    (boundaryCounterexampleRatio Sq.δ₀ (m + 1)) (m + 1) (Sq.B m) oM}
  {Γ Sg eg : Fin 3 → ℝ} {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg}
  {Kj : ℕ} {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem basesCore_register {P : LocalChartFamilyParameters}
    (hEP : EW.early.toBoundaryEarlyParams = P.toBdryParams) :
    Nonempty (BoundaryStageBasesCore C.toChain) := by
  obtain ⟨hβ, hγ, -, hσ, hb⟩ := EW.early.toBoundaryEarlyOver.a4_numerics hEP
  exact ⟨C.basesCore hβ hγ hσ hb⟩

theorem fibration_row_register
    (hA4 : ∃ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs)
    (hrd : R.rd ≤ (bdryRdRequest (c 2)).rd V R.δlocal R.Lmax R.βd R.εN R.Hd)
    (hmem : BoundaryMemberOutputWithChainScale Sq m R) :
    type_of% (C.fibration_row hA4 (rd := R.rd) R.rd_pos
      R.toBoundaryRegisterOver.rd_lt_ten_thousandth
      (R.toBoundaryRegisterOver.rd_mul_lt_of_request hrd) hmem.1.1.2 EW.θ_lt) :=
  C.fibration_row hA4 R.rd_pos R.toBoundaryRegisterOver.rd_lt_ten_thousandth
    (R.toBoundaryRegisterOver.rd_mul_lt_of_request hrd) hmem.1.1.2 EW.θ_lt

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
