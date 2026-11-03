module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterRowBounds
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainCuspFrontRow
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeParentOfCore
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRowsExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryEarlyWithChoice

@[expose] public section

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

theorem row_register (hmem : BoundaryMemberOutputWithChainScale Sq m R) :
    type_of% (C.rowAll (rd := R.rd) R.rd_pos hmem.1.1.2) :=
  C.rowAll R.rd_pos hmem.1.1.2

theorem boundary_marker_row_register (hmem : BoundaryMemberOutputWithChainScale Sq m R) :
    type_of% (C.boundary_marker_row (rd := R.rd) R.rd_pos
      R.toBoundaryRegisterOver.rd_lt_ten_thousandth hmem.1.1.2 EW.θ_lt) :=
  C.boundary_marker_row R.rd_pos R.toBoundaryRegisterOver.rd_lt_ten_thousandth
    hmem.1.1.2 EW.θ_lt

theorem cusp_core_row_register
    (hrd : R.rd ≤ (bdryRdRequest (c 2)).rd V R.δlocal R.Lmax R.βd R.εN R.Hd)
    (hmem : BoundaryMemberOutputWithChainScale Sq m R) :
    type_of% (C.cusp_core_row (rd := R.rd) R.rd_pos
      R.toBoundaryRegisterOver.rd_lt_ten_thousandth
      (R.toBoundaryRegisterOver.rd_mul_lt_of_request hrd) hmem.1.1.2 EW.θ_lt) :=
  C.cusp_core_row R.rd_pos R.toBoundaryRegisterOver.rd_lt_ten_thousandth
    (R.toBoundaryRegisterOver.rd_mul_lt_of_request hrd) hmem.1.1.2 EW.θ_lt

theorem rim_mem_source_zero_register
    (hval : BoundaryChainChoiceValidity Ξ Γ Sg eg c cw cadj)
    (h3βc : 3 * EW.early.βc ≤ EW.early.β₂) {P : LocalChartFamilyParameters}
    (hEP : EW.early.toBoundaryEarlyParams = P.toBdryParams)
    (hM : (bdryRowRequests (100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0))).toStagedRequests.Meets P)
    (Bs : Bases C.toChain) {p : (Sq.W m).Carrier} (hp : p ∈ Bs.source 1)
    (hT : C.toChain.heightRatio p = 4 * EW.early.Δ) : p ∈ Bs.source 0 := by
  obtain ⟨hβ2, hγ0, hγ34⟩ := EW.early.toBoundaryEarlyOver.f1_numerics
  have hC := hC_of_early_request EW.early.toBoundaryEarlyOver hEP hM
  exact C.rim_mem_source_zero (by rw [EW.early.β_two]; exact h3βc) hβ2 hγ0 hγ34
    hval.c_two_lt_one_hundred_thousandth hC Bs hp hT

theorem exists_edgeParent_register
    (hval : BoundaryChainChoiceValidity Ξ Γ Sg eg c cw cadj) {P : LocalChartFamilyParameters}
    (hEP : EW.early.toBoundaryEarlyParams = P.toBdryParams)
    (hM : (bdryRowRequests (100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0))).toStagedRequests.Meets P)
    (Bc : BoundaryStageBasesCore C.toChain) (U : Set (Sq.W m).Carrier) (hU : IsOpen U)
    (hcut : Bc.source 1 = U ∩ {p | C.toChain.heightRatio p ≤ 4 * EW.early.Δ})
    (hsub : U ⊆ C.toChain.stageMap 1 ⁻¹' Bc.base 1)
    (hrk : ∀ p ∈ U, C.toChain.stageRank 1 p = 1) :
    Nonempty (BoundaryEdgeParent C.toChain Bc.source Bc.base) := by
  obtain ⟨hε0, hε, hγc, hγc1, hβc1⟩ := EW.early.toBoundaryEarlyOver.edgeParent_numerics
  have hC := hC_of_early_request EW.early.toBoundaryEarlyOver hEP hM
  exact C.exists_edgeParent_of_core hval.c_two_lt_one_hundred_thousandth hC hε0 hε hγc hγc1 hβc1 Bc U hU hcut
    hsub hrk

theorem actualZeroDomain_cover_register {P : LocalChartFamilyParameters}
    (hEP : EW.early.toBoundaryEarlyParams = P.toBdryParams) (k : S.ZeroIdx)
    (q : (Sq.W m).pieceInterior ⊤)
    (hq : (letI := inducedMetricSpace S.completion.metric; dist q k.1) <
      38 / 100 * S.zeroRadius k) :
    q.val ∈ interior (C.toChain.actualZeroDomain k) :=
  C.actualZeroDomain_cover (e_lt_milli_of_prefix EW.early.toBoundaryEarlyOver hEP).le
    k q hq

theorem boundary_chain_row_register
    (hval : BoundaryChainChoiceValidity Ξ Γ Sg eg c cw cadj)
    (h3βc : 3 * EW.early.βc ≤ EW.early.β 2) {P : LocalChartFamilyParameters}
    (hEP : EW.early.toBoundaryEarlyParams = P.toBdryParams)
    (hM : (bdryRowRequests (100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0))).toStagedRequests.Meets P)
    (hrd : R.rd ≤ (bdryRdRequest (c 2)).rd V R.δlocal R.Lmax R.βd R.εN R.Hd)
    (hmem : BoundaryMemberOutputWithChainScale Sq m R) {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) :
    type_of% (C.boundaryBuffer_zeroDomains_cuspFront (rd := R.rd) h3βc
      EW.early.toBoundaryEarlyOver.f1_numerics.1
      EW.early.toBoundaryEarlyOver.f1_numerics.2.1
      EW.early.toBoundaryEarlyOver.f1_numerics.2.2 hval.c_two_lt_one_hundred_thousandth
      (hC_of_early_request EW.early.toBoundaryEarlyOver hEP hM)
      EW.early.toBoundaryEarlyOver.εr_lt_half
      (e_lt_milli_of_prefix EW.early.toBoundaryEarlyOver hEP).le R.rd_pos
      R.toBoundaryRegisterOver.rd_lt_ten_thousandth
      (R.toBoundaryRegisterOver.rd_mul_lt_of_request hrd) hmem.1.1.2 EW.θ_lt WF) :=
  have hf1 := EW.early.toBoundaryEarlyOver.f1_numerics
  C.boundaryBuffer_zeroDomains_cuspFront (rd := R.rd) h3βc hf1.1 hf1.2.1 hf1.2.2 hval.c_two_lt_one_hundred_thousandth
    (hC_of_early_request EW.early.toBoundaryEarlyOver hEP hM)
    EW.early.toBoundaryEarlyOver.εr_lt_half
    (e_lt_milli_of_prefix EW.early.toBoundaryEarlyOver hEP).le R.rd_pos
    R.toBoundaryRegisterOver.rd_lt_ten_thousandth
    (R.toBoundaryRegisterOver.rd_mul_lt_of_request hrd) hmem.1.1.2 EW.θ_lt WF

theorem row_extras_register
    (hrd : R.rd ≤ (bdryRdRequest (c 2)).rd V R.δlocal R.Lmax R.βd R.εN R.Hd)
    (hmem : BoundaryMemberOutputWithChainScale Sq m R) {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) :
    type_of% (C.row_extras (rd := R.rd)
      EW.early.toBoundaryEarlyOver.εr_lt_half R.rd_pos
      R.toBoundaryRegisterOver.rd_lt_ten_thousandth
      (R.toBoundaryRegisterOver.rd_mul_lt_of_request hrd) hmem.1.1.2 EW.θ_lt WF) :=
  C.row_extras EW.early.toBoundaryEarlyOver.εr_lt_half R.rd_pos
    R.toBoundaryRegisterOver.rd_lt_ten_thousandth
    (R.toBoundaryRegisterOver.rd_mul_lt_of_request hrd) hmem.1.1.2 EW.θ_lt WF

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
