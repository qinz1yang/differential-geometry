import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterRowNumericsRNUM
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRowsFinalBGR
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRimSourceZeroOF1
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeParentOfCore
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBcg07RowBGR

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

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  connectedSpace_interior_BDRY2

attribute [local instance] BoundaryStandingSequence_BSTD1.conn

variable {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
  {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w} {Ch : Type}
  {egOf : Ch → Fin 3 → ℝ} {EW : BoundaryEarlyWithChoice_BSTD2 K hK A hA egOf}
  {Sq : BoundaryStandingSequence_BSTD1 K A
    (bdryThresholdsBA_BSTD2 K hK A hA EW.θ EW.νBA).δStar}
  {V : ℝ} {R : BoundaryRegisterOverXBA_BSTD2 EW.early V} {m : ℕ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) ((Sq.W m).pieceInterior ⊤) 3}
  {S : BoundarySupply K A EW.early.β R.βd R.εN EW.early.Λ EW.early.w EW.early.Δ EW.early.σs
    EW.early.σc EW.early.μ EW.early.b EW.early.s EW.early.b' EW.early.s' EW.early.ε EW.early.γc
    EW.early.βc R.Lmax EW.early.τ EW.early.γ R.δlocal EW.early.εr EW.early.e EW.early.T V
    EW.early.vs EW.early.ζ EW.early.Λz EW.θ (Sq.W m) (Sq.g m)
    (boundaryCounterexampleRatio Sq.δ₀ (m + 1)) (m + 1) (Sq.B m) oM}
  {Γ Sg eg : Fin 3 → ℝ} {DP : BoundaryAugmentedDataPV3 S (actualSlotsV2_BAUGD S) Γ Sg eg}
  {Kj : ℕ} {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryGaf02ChainE

variable (C : BoundaryGaf02ChainE DP Kj Ξ c cw bcut bder κ cadj)

theorem bcg04_row_register_RNUM (hmem : BoundaryMemberOutputXBA_BSTD2 Sq m R) :
    type_of% (C.bcg04_rowAll_BGR (rd := R.rd) R.rd_pos hmem.1.1.2) :=
  C.bcg04_rowAll_BGR R.rd_pos hmem.1.1.2

theorem bcg05_row_register_RNUM (hmem : BoundaryMemberOutputXBA_BSTD2 Sq m R) :
    type_of% (C.bcg05_rowAll_BGR (rd := R.rd) R.rd_pos
      R.toBoundaryRegisterOver_BSTD1.rd_lt_ten_thousandth_RNUM hmem.1.1.2 EW.θ_lt) :=
  C.bcg05_rowAll_BGR R.rd_pos R.toBoundaryRegisterOver_BSTD1.rd_lt_ten_thousandth_RNUM
    hmem.1.1.2 EW.θ_lt

theorem bcg06_row_register_RNUM
    (hrd : R.rd ≤ (bdryRdRequest_RNUM (c 2)).rd V R.δlocal R.Lmax R.βd R.εN R.Hd)
    (hmem : BoundaryMemberOutputXBA_BSTD2 Sq m R) :
    type_of% (C.bcg06_rowAll_BGR (rd := R.rd) R.rd_pos
      R.toBoundaryRegisterOver_BSTD1.rd_lt_ten_thousandth_RNUM
      (R.toBoundaryRegisterOver_BSTD1.rd_mul_lt_of_request_RNUM hrd) hmem.1.1.2 EW.θ_lt) :=
  C.bcg06_rowAll_BGR R.rd_pos R.toBoundaryRegisterOver_BSTD1.rd_lt_ten_thousandth_RNUM
    (R.toBoundaryRegisterOver_BSTD1.rd_mul_lt_of_request_RNUM hrd) hmem.1.1.2 EW.θ_lt

theorem rim_mem_source_zero_register_RNUM
    (hval : BoundaryChainChoiceValidity_BAUGD Ξ Γ Sg eg c cw cadj)
    (h3βc : 3 * EW.early.βc ≤ EW.early.β₂) {P : C14PreFinal}
    (hEP : EW.early.toBoundaryEarlyParams_BSTD1 = P.toBdryParams_BSTD1)
    (hM : (bdryRowRequests_RNUM (100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0))).toC14.Meets P)
    (Bs : BoundaryGaf02BasesV2 C.toChain) {p : (Sq.W m).Carrier} (hp : p ∈ Bs.source 1)
    (hT : C.toChain.heightRatio p = 4 * EW.early.Δ) : p ∈ Bs.source 0 := by
  obtain ⟨hβ2, hγ0, hγ34⟩ := EW.early.toBoundaryEarlyOver_BSTD1.f1_numerics_RNUM
  have hC := hC_of_early_request_RNUM EW.early.toBoundaryEarlyOver_BSTD1 hEP hM
  exact C.rim_mem_source_zero_OF1 (by rw [EW.early.β_two]; exact h3βc) hβ2 hγ0 hγ34
    hval.c_two_lt_E4 hC Bs hp hT

theorem exists_edgeParent_register_RNUM
    (hval : BoundaryChainChoiceValidity_BAUGD Ξ Γ Sg eg c cw cadj) {P : C14PreFinal}
    (hEP : EW.early.toBoundaryEarlyParams_BSTD1 = P.toBdryParams_BSTD1)
    (hM : (bdryRowRequests_RNUM (100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0))).toC14.Meets P)
    (Bc : BoundaryGaf02BasesCore_BIFc C.toChain) (U : Set (Sq.W m).Carrier) (hU : IsOpen U)
    (hcut : Bc.source 1 = U ∩ {p | C.toChain.heightRatio p ≤ 4 * EW.early.Δ})
    (hsub : U ⊆ C.toChain.stageMap 1 ⁻¹' Bc.base 1)
    (hrk : ∀ p ∈ U, C.toChain.stageRank_BIFc 1 p = 1) :
    Nonempty (BoundaryEdgeParent_BIFc C.toChain Bc.source Bc.base) := by
  obtain ⟨hε0, hε, hγc, hγc1, hβc1⟩ := EW.early.toBoundaryEarlyOver_BSTD1.edgeParent_numerics_RNUM
  have hC := hC_of_early_request_RNUM EW.early.toBoundaryEarlyOver_BSTD1 hEP hM
  exact C.exists_edgeParent_of_core_BAUGD hval.c_two_lt_E4 hC hε0 hε hγc hγc1 hβc1 Bc U hU hcut
    hsub hrk

theorem actualZeroDomain_cover_register_RNUM {P : C14PreFinal}
    (hEP : EW.early.toBoundaryEarlyParams_BSTD1 = P.toBdryParams_BSTD1) (k : S.ZeroIdx_BAUGC)
    (q : (Sq.W m).pieceInterior ⊤)
    (hq : (letI := inducedMetricSpace S.completion.metric; dist q k.1) <
      38 / 100 * S.zeroRadius_BAUGC k) :
    q.val ∈ interior (C.toChain.actualZeroDomain_BIFc k) :=
  C.actualZeroDomain_cover_BGR (e_lt_milli_of_prefix_RNUM EW.early.toBoundaryEarlyOver_BSTD1 hEP).le
    k q hq

theorem bcg07_row_register_RNUM
    (hval : BoundaryChainChoiceValidity_BAUGD Ξ Γ Sg eg c cw cadj)
    (h3βc : 3 * EW.early.βc ≤ EW.early.β 2) {P : C14PreFinal}
    (hEP : EW.early.toBoundaryEarlyParams_BSTD1 = P.toBdryParams_BSTD1)
    (hM : (bdryRowRequests_RNUM (100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0))).toC14.Meets P)
    (hrd : R.rd ≤ (bdryRdRequest_RNUM (c 2)).rd V R.δlocal R.Lmax R.βd R.εN R.Hd)
    (hmem : BoundaryMemberOutputXBA_BSTD2 Sq m R) {Bs : BoundaryGaf02BasesV2 C.toChain}
    (WF : BoundaryWholeFiberSpecV2b C.toChain Bs) :
    type_of% (C.bcg07_row_BGR (rd := R.rd) h3βc
      EW.early.toBoundaryEarlyOver_BSTD1.f1_numerics_RNUM.1
      EW.early.toBoundaryEarlyOver_BSTD1.f1_numerics_RNUM.2.1
      EW.early.toBoundaryEarlyOver_BSTD1.f1_numerics_RNUM.2.2 hval.c_two_lt_E4
      (hC_of_early_request_RNUM EW.early.toBoundaryEarlyOver_BSTD1 hEP hM)
      EW.early.toBoundaryEarlyOver_BSTD1.εr_lt_half_RNUM
      (e_lt_milli_of_prefix_RNUM EW.early.toBoundaryEarlyOver_BSTD1 hEP).le R.rd_pos
      R.toBoundaryRegisterOver_BSTD1.rd_lt_ten_thousandth_RNUM
      (R.toBoundaryRegisterOver_BSTD1.rd_mul_lt_of_request_RNUM hrd) hmem.1.1.2 EW.θ_lt WF) :=
  have hf1 := EW.early.toBoundaryEarlyOver_BSTD1.f1_numerics_RNUM
  C.bcg07_row_BGR (rd := R.rd) h3βc hf1.1 hf1.2.1 hf1.2.2 hval.c_two_lt_E4
    (hC_of_early_request_RNUM EW.early.toBoundaryEarlyOver_BSTD1 hEP hM)
    EW.early.toBoundaryEarlyOver_BSTD1.εr_lt_half_RNUM
    (e_lt_milli_of_prefix_RNUM EW.early.toBoundaryEarlyOver_BSTD1 hEP).le R.rd_pos
    R.toBoundaryRegisterOver_BSTD1.rd_lt_ten_thousandth_RNUM
    (R.toBoundaryRegisterOver_BSTD1.rd_mul_lt_of_request_RNUM hrd) hmem.1.1.2 EW.θ_lt WF

theorem bcg07_row_extras_register_RNUM
    (hrd : R.rd ≤ (bdryRdRequest_RNUM (c 2)).rd V R.δlocal R.Lmax R.βd R.εN R.Hd)
    (hmem : BoundaryMemberOutputXBA_BSTD2 Sq m R) {Bs : BoundaryGaf02BasesV2 C.toChain}
    (WF : BoundaryWholeFiberSpecV2b C.toChain Bs) :
    type_of% (C.bcg07_row_extras_BGR (rd := R.rd)
      EW.early.toBoundaryEarlyOver_BSTD1.εr_lt_half_RNUM R.rd_pos
      R.toBoundaryRegisterOver_BSTD1.rd_lt_ten_thousandth_RNUM
      (R.toBoundaryRegisterOver_BSTD1.rd_mul_lt_of_request_RNUM hrd) hmem.1.1.2 EW.θ_lt WF) :=
  C.bcg07_row_extras_BGR EW.early.toBoundaryEarlyOver_BSTD1.εr_lt_half_RNUM R.rd_pos
    R.toBoundaryRegisterOver_BSTD1.rd_lt_ten_thousandth_RNUM
    (R.toBoundaryRegisterOver_BSTD1.rd_mul_lt_of_request_RNUM hrd) hmem.1.1.2 EW.θ_lt WF

end BoundaryGaf02ChainE

end DifferentialGeometry.Geometry.Collapse
