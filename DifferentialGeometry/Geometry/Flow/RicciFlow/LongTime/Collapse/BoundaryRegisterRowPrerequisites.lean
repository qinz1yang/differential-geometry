import DifferentialGeometry.Geometry.Collapse.BoundaryEarlyBetaBounds
import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterRowBounds
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryBasesFromEdgeAndSlimCharts
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainCuspFrontRow
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryFibrationRows
import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterRowThresholds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryEarlyThreeChoice
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryEarlyThresholds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryEarlyWithChoice
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.BoundaryBasesWithWholeFiberSpec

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

namespace EarlyRowReady

variable {Θ : BoundaryParameterThresholds} {χ : BoundaryChainThresholds}
  {E : BoundaryEarlyOverX Θ χ} {Cρ : ℝ} (ea : EarlyRowReady E Cρ)

end EarlyRowReady

namespace RegisterRowReady

variable {Θ : BoundaryParameterThresholds} {E : BoundaryEarlyOver Θ} {V : ℝ}
  {R : BoundaryRegisterOver E V} {c2 : ℝ} (rr : RegisterRowReady R c2)

end RegisterRowReady

theorem memberPremise {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w} {Ch : Type}
    {egOf : Ch → Fin 3 → ℝ} {EW : BoundaryEarlyWithChoice K hK A hA egOf}
    {Sq : BoundaryStandingSequence K A
      (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar}
    {V : ℝ} {R : BoundaryRegisterOverChainScale EW.early V} {m : ℕ}
    (hm : BoundaryMemberOutputWithChainScale Sq m R) :
    1000 * boundaryCounterexampleRatio Sq.δ₀ (m + 1) ^ 2 <
      EW.early.w / (2 * (1 + 2 * EW.early.Λ⁻¹) ^ 3) * min (1 / 2) (R.rd / 4) ^ 2 :=
  hm.1.1.2

theorem exists_boundaryEarlyWithChoice_ready (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) {Ch : Type}
    (egOf : Ch → Fin 3 → ℝ) (c : Ch) (χ : BoundaryChainThresholds) (heg : χ.eg = egOf c)
    {θ νBA : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1 / 100) (hθχ : θ ≤ χ.ϑ₀) (hν : 0 < νBA)
    (hν1 : νBA < 1 / 1000000) (hν3 : 3 * νBA ≤ threeSplittingExclusionThreshold.{0, 0})
    (Cρ : ℝ) :
    ∃ EW : BoundaryEarlyWithChoice K hK A hA egOf, EW.choice = c ∧ EW.χ = χ ∧ EW.θ = θ ∧
      EW.splittingMargin = νBA ∧ EarlyRowReady EW.early.toBoundaryEarlyOverX Cρ := by
  have h := exists_boundaryEarlyWithChoice_of_three K hK A hA egOf c χ heg hθ hθ1 hθχ hν
    hν1 hν3 (bdryRowRequests Cρ)
  obtain ⟨EW, hc, hχ, hθ', hν', h3, P, hM, hEP⟩ := h
  have eβ₂ : EW.early.β₂ = P.β₂ := congrArg (fun q : BoundaryEarlyParams => q.β₂) hEP
  have eγ : EW.early.γ = P.γ := congrArg (fun q : BoundaryEarlyParams => q.γ) hEP
  exact ⟨EW, hc, hχ, hθ', hν',
    ⟨e_lt_milli_of_prefix EW.early.toBoundaryEarlyOver hEP,
      hC_of_early_request EW.early.toBoundaryEarlyOver hEP hM, h3,
      by rw [eβ₂]; exact P.β₂_le7, by rw [eγ]; linarith [P.γ_le_γT, P.γT_le]⟩⟩

theorem exists_register_ready {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w} {Ch : Type}
    {egOf : Ch → Fin 3 → ℝ} (EW : BoundaryEarlyWithChoice K hK A hA egOf)
    (Sq : BoundaryStandingSequence K A
      (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar) (c2 : ℝ) :
    ∃ V : ℝ, ∃ R : BoundaryRegisterOverChainScale EW.early V,
      RegisterRowReady R.toBoundaryRegisterOver c2 ∧
      ∃ n₀ : ℕ, ∀ m, n₀ ≤ m → BoundaryMemberOutputWithChainScale Sq m R ∧
        MemberRowReady EW.early.toBoundaryEarlyOver m := by
  obtain ⟨V, -, R, -, -, -, -, hrd, n₀, hR⟩ :=
    exists_boundarySequenceAssignment_of_early_choice_satisfying_late_requests EW Sq (bdryRdRequest c2)
  refine ⟨V, R, ⟨R.toBoundaryRegisterOver.rd_mul_lt_of_request hrd⟩,
    max n₀ ⌈32 * (1000000 * EW.early.Δ)⌉₊, fun m hm => ⟨hR m ((le_max_left _ _).trans hm), ?_⟩⟩
  have hc : 32 * (1000000 * EW.early.Δ) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)
  have hm' : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact ⟨hc.trans hm'⟩

private theorem exists_ready_package_of_early_RNUM {α : Type _}
    {P Q R S T U : α → Prop} (h : ∃ x, P x ∧ Q x ∧ R x ∧ S x ∧ T x)
    (hu : ∀ x, U x) : ∃ x, P x ∧ Q x ∧ R x ∧ S x ∧ T x ∧ U x :=
  h.elim fun x hx => ⟨x, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2, hu x⟩

theorem exists_ready_package (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) {Ch : Type}
    (egOf : Ch → Fin 3 → ℝ) (c : Ch) (χ : BoundaryChainThresholds) (heg : χ.eg = egOf c)
    {θ νBA : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1 / 100) (hθχ : θ ≤ χ.ϑ₀) (hν : 0 < νBA)
    (hν1 : νBA < 1 / 1000000) (hν3 : 3 * νBA ≤ threeSplittingExclusionThreshold.{0, 0})
    (Cρ c2 : ℝ) :
    ∃ EW : BoundaryEarlyWithChoice K hK A hA egOf, EW.choice = c ∧ EW.χ = χ ∧ EW.θ = θ ∧
      EW.splittingMargin = νBA ∧ EarlyRowReady EW.early.toBoundaryEarlyOverX Cρ ∧
      ∀ Sq : BoundaryStandingSequence K A
        (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar,
        ∃ V : ℝ, ∃ R : BoundaryRegisterOverChainScale EW.early V,
          RegisterRowReady R.toBoundaryRegisterOver c2 ∧
          ∃ n₀ : ℕ, ∀ m, n₀ ≤ m → BoundaryMemberOutputWithChainScale Sq m R ∧
            MemberRowReady EW.early.toBoundaryEarlyOver m := by
  exact exists_ready_package_of_early_RNUM
    (exists_boundaryEarlyWithChoice_ready K hK A hA egOf c χ heg hθ hθ1 hθχ hν
      hν1 hν3 Cρ)
    (fun EW Sq => exists_register_ready (K := K) (hK := hK) (A := A) (hA := hA)
      (Ch := Ch) (egOf := egOf) EW Sq c2)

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

include C in
theorem a4_whole_ready
    (hval : BoundaryChainChoiceValidity Ξ Γ Sg eg c cw cadj)
    (ea : EarlyRowReady EW.early.toBoundaryEarlyOverX
      (100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0)))
    (mr : MemberRowReady EW.early.toBoundaryEarlyOver m) :
    ∃ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs := by
  obtain ⟨hβ2, hγ, hd, hμ, hτ, hσc, hb, hε0, hε, hγc, hγc1, hβc1⟩ := ea.a4_premises
  exact C.exists_boundaryBases_with_wholeFiberSpec hβ2 hγ hd (by omega) mr.index hμ hτ hσc hb
    hval.c_two_lt_one_hundred_thousandth ea.hC hε0 hε hγc hγc1 hβc1

theorem row_ready
    (rr : RegisterRowReady R.toBoundaryRegisterOver (c 2))
    (hmem : BoundaryMemberOutputWithChainScale Sq m R) :
    type_of% (C.cusp_core_row (rd := R.rd) R.rd_pos
      R.toBoundaryRegisterOver.rd_lt_ten_thousandth rr.rd_mul hmem.1.1.2 EW.θ_lt) :=
  C.cusp_core_row R.rd_pos R.toBoundaryRegisterOver.rd_lt_ten_thousandth rr.rd_mul
    hmem.1.1.2 EW.θ_lt

theorem fibration_row_ready
    (hA4 : ∃ Bs : Bases C.toChain, BoundarySmoothWholeFiberSpec C.toChain Bs)
    (rr : RegisterRowReady R.toBoundaryRegisterOver (c 2))
    (hmem : BoundaryMemberOutputWithChainScale Sq m R) :
    type_of% (C.fibration_row hA4 (rd := R.rd) R.rd_pos
      R.toBoundaryRegisterOver.rd_lt_ten_thousandth rr.rd_mul hmem.1.1.2 EW.θ_lt) :=
  C.fibration_row hA4 R.rd_pos R.toBoundaryRegisterOver.rd_lt_ten_thousandth
    rr.rd_mul hmem.1.1.2 EW.θ_lt

theorem rim_mem_source_zero_ready
    (hval : BoundaryChainChoiceValidity Ξ Γ Sg eg c cw cadj)
    (ea : EarlyRowReady EW.early.toBoundaryEarlyOverX
      (100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0)))
    (Bs : Bases C.toChain) {p : (Sq.W m).Carrier} (hp : p ∈ Bs.source 1)
    (hT : C.toChain.heightRatio p = 4 * EW.early.Δ) : p ∈ Bs.source 0 := by
  obtain ⟨h3, hβ2, hγ0, hγ34, hC⟩ := ea.f1_premises
  exact C.rim_mem_source_zero h3 hβ2 hγ0 hγ34 hval.c_two_lt_one_hundred_thousandth hC Bs hp hT

theorem boundary_chain_row_ready
    (hval : BoundaryChainChoiceValidity Ξ Γ Sg eg c cw cadj)
    (ea : EarlyRowReady EW.early.toBoundaryEarlyOverX
      (100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0)))
    (rr : RegisterRowReady R.toBoundaryRegisterOver (c 2))
    (hmem : BoundaryMemberOutputWithChainScale Sq m R) {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) :
    type_of% (C.boundaryBuffer_zeroDomains_cuspFront (rd := R.rd) ea.f1_premises.1 ea.f1_premises.2.1
      ea.f1_premises.2.2.1 ea.f1_premises.2.2.2.1 hval.c_two_lt_one_hundred_thousandth
      ea.f1_premises.2.2.2.2 ea.f3_premises.1 ea.f3_premises.2 R.rd_pos
      R.toBoundaryRegisterOver.rd_lt_ten_thousandth rr.rd_mul hmem.1.1.2 EW.θ_lt WF) :=
  C.boundaryBuffer_zeroDomains_cuspFront ea.f1_premises.1 ea.f1_premises.2.1 ea.f1_premises.2.2.1
    ea.f1_premises.2.2.2.1 hval.c_two_lt_one_hundred_thousandth ea.f1_premises.2.2.2.2
    ea.f3_premises.1 ea.f3_premises.2 R.rd_pos
    R.toBoundaryRegisterOver.rd_lt_ten_thousandth rr.rd_mul hmem.1.1.2 EW.θ_lt WF

theorem exists_edgeParent_ready
    (hval : BoundaryChainChoiceValidity Ξ Γ Sg eg c cw cadj)
    (ea : EarlyRowReady EW.early.toBoundaryEarlyOverX
      (100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0)))
    (Bc : BoundaryStageBasesCore C.toChain) (U : Set (Sq.W m).Carrier) (hU : IsOpen U)
    (hcut : Bc.source 1 = U ∩ {p | C.toChain.heightRatio p ≤ 4 * EW.early.Δ})
    (hsub : U ⊆ C.toChain.stageMap 1 ⁻¹' Bc.base 1)
    (hrk : ∀ p ∈ U, C.toChain.stageRank 1 p = 1) :
    Nonempty (BoundaryEdgeParent C.toChain Bc.source Bc.base) := by
  obtain ⟨hε0, hε, hγc, hγc1, hβc1⟩ := EW.early.toBoundaryEarlyOver.edgeParent_numerics
  exact C.exists_edgeParent_of_core hval.c_two_lt_one_hundred_thousandth ea.hC hε0 hε hγc hγc1 hβc1 Bc U hU
    hcut hsub hrk

theorem actualZeroDomain_cover_ready
    (ea : EarlyRowReady EW.early.toBoundaryEarlyOverX
      (100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0))) (k : S.ZeroIdx)
    (q : (Sq.W m).pieceInterior ⊤)
    (hq : (letI := inducedMetricSpace S.completion.metric; dist q k.1) <
      38 / 100 * S.zeroRadius k) :
    q.val ∈ interior (C.toChain.actualZeroDomain k) :=
  C.actualZeroDomain_cover ea.e_lt.le k q hq

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
