module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainCuspFrontRow
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryFibrationRows
public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterRowThresholds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryEarlyThreeChoice
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.BoundaryBasesWithWholeFiberSpec

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

attribute [local instance] Collapse.BoundaryStandingSequence.conn

namespace EarlyRowReady

variable {Θ : Collapse.BoundaryParameterThresholds} {χ : Collapse.BoundaryChainThresholds}
  {E : Collapse.BoundaryEarlyOverX Θ χ} {Cρ : ℝ} (ea : Collapse.EarlyRowReady E Cρ)

end EarlyRowReady

namespace RegisterRowReady

variable {Θ : Collapse.BoundaryParameterThresholds} {E : Collapse.BoundaryEarlyOver Θ} {V : ℝ}
  {R : Collapse.BoundaryRegisterOver E V} {c2 : ℝ} (rr : Collapse.RegisterRowReady R c2)

end RegisterRowReady

theorem memberPremise {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w} {Ch : Type}
    {egOf : Ch → Fin 3 → ℝ} {EW : BoundaryEarlyWithChoice K hK A hA egOf}
    {Sq : Collapse.BoundaryStandingSequence K A
      (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar}
    {V : ℝ} {R : Collapse.BoundaryRegisterOverChainScale EW.early V} {m : ℕ}
    (hm : Collapse.BoundaryMemberOutputWithChainScale Sq m R) :
    1000 * Collapse.boundaryCounterexampleRatio Sq.δ₀ (m + 1) ^ 2 <
      EW.early.w / (2 * (1 + 2 * EW.early.Λ⁻¹) ^ 3) * min (1 / 2) (R.rd / 4) ^ 2 :=
  hm.1.1.2

theorem exists_boundaryEarlyWithChoice_ready (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) {Ch : Type}
    (egOf : Ch → Fin 3 → ℝ) (c : Ch) (χ : Collapse.BoundaryChainThresholds) (heg : χ.eg = egOf c)
    {θ νBA : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1 / 100) (hθχ : θ ≤ χ.ϑ₀) (hν : 0 < νBA)
    (hν1 : νBA < 1 / 1000000) (hν3 : 3 * νBA ≤ Collapse.threeSplittingExclusionThreshold.{0, 0})
    (Cρ : ℝ) :
    ∃ EW : BoundaryEarlyWithChoice K hK A hA egOf, EW.choice = c ∧ EW.χ = χ ∧ EW.θ = θ ∧
      EW.splittingMargin = νBA ∧ Collapse.EarlyRowReady EW.early.toBoundaryEarlyOverX Cρ := by
  have h := exists_boundaryEarlyWithChoice_of_three K hK A hA egOf c χ heg hθ hθ1 hθχ hν
    hν1 hν3 (Collapse.bdryRowRequests Cρ)
  obtain ⟨EW, hc, hχ, hθ', hν', h3, P, hM, hEP⟩ := h
  have eβ₂ : EW.early.β₂ = P.β₂ := congrArg (fun q : Collapse.BoundaryEarlyParams => q.β₂) hEP
  have eγ : EW.early.γ = P.γ := congrArg (fun q : Collapse.BoundaryEarlyParams => q.γ) hEP
  exact ⟨EW, hc, hχ, hθ', hν',
    ⟨Collapse.e_lt_milli_of_prefix EW.early.toBoundaryEarlyOver hEP,
      Collapse.hC_of_early_request EW.early.toBoundaryEarlyOver hEP hM, h3,
      by rw [eβ₂]; exact P.β₂_le7, by rw [eγ]; linarith [P.γ_le_γT, P.γT_le]⟩⟩

theorem exists_register_ready {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w} {Ch : Type}
    {egOf : Ch → Fin 3 → ℝ} (EW : BoundaryEarlyWithChoice K hK A hA egOf)
    (Sq : Collapse.BoundaryStandingSequence K A
      (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar) (c2 : ℝ) :
    ∃ V : ℝ, ∃ R : Collapse.BoundaryRegisterOverChainScale EW.early V,
      Collapse.RegisterRowReady R.toBoundaryRegisterOver c2 ∧
      ∃ n₀ : ℕ, ∀ m, n₀ ≤ m → Collapse.BoundaryMemberOutputWithChainScale Sq m R ∧
        Collapse.MemberRowReady EW.early.toBoundaryEarlyOver m := by
  obtain ⟨V, -, R, -, -, -, -, hrd, n₀, hR⟩ :=
    exists_boundarySequenceAssignment_of_early_choice_satisfying_late_requests EW Sq (Collapse.bdryRdRequest c2)
  refine ⟨V, R, ⟨R.toBoundaryRegisterOver.rd_mul_lt_of_request hrd⟩,
    max n₀ ⌈32 * (1000000 * EW.early.Δ)⌉₊, fun m hm => ⟨hR m ((le_max_left _ _).trans hm), ?_⟩⟩
  have hc : 32 * (1000000 * EW.early.Δ) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)
  have hm' : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact ⟨hc.trans hm'⟩

theorem exists_ready_package (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) {Ch : Type}
    (egOf : Ch → Fin 3 → ℝ) (c : Ch) (χ : Collapse.BoundaryChainThresholds) (heg : χ.eg = egOf c)
    {θ νBA : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1 / 100) (hθχ : θ ≤ χ.ϑ₀) (hν : 0 < νBA)
    (hν1 : νBA < 1 / 1000000) (hν3 : 3 * νBA ≤ Collapse.threeSplittingExclusionThreshold.{0, 0})
    (Cρ c2 : ℝ) :
    ∃ EW : BoundaryEarlyWithChoice K hK A hA egOf, EW.choice = c ∧ EW.χ = χ ∧ EW.θ = θ ∧
      EW.splittingMargin = νBA ∧ Collapse.EarlyRowReady EW.early.toBoundaryEarlyOverX Cρ ∧
      ∀ Sq : Collapse.BoundaryStandingSequence K A
        (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar,
        ∃ V : ℝ, ∃ R : Collapse.BoundaryRegisterOverChainScale EW.early V,
          Collapse.RegisterRowReady R.toBoundaryRegisterOver c2 ∧
          ∃ n₀ : ℕ, ∀ m, n₀ ≤ m → Collapse.BoundaryMemberOutputWithChainScale Sq m R ∧
            Collapse.MemberRowReady EW.early.toBoundaryEarlyOver m := by
  exact (exists_boundaryEarlyWithChoice_ready K hK A hA egOf c χ heg hθ hθ1 hθχ hν
      hν1 hν3 Cρ).elim fun EW hEW =>
    ⟨EW, hEW.1, hEW.2.1, hEW.2.2.1, hEW.2.2.2.1, hEW.2.2.2.2,
      fun Sq => exists_register_ready (K := K) (hK := hK) (A := A) (hA := hA)
        (Ch := Ch) (egOf := egOf) EW Sq c2⟩

variable {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
  {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w} {Ch : Type}
  {egOf : Ch → Fin 3 → ℝ} {EW : BoundaryEarlyWithChoice K hK A hA egOf}
  {Sq : Collapse.BoundaryStandingSequence K A
    (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar}
  {V : ℝ} {R : Collapse.BoundaryRegisterOverChainScale EW.early V} {m : ℕ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) ((Sq.W m).pieceInterior ⊤) 3}
  {S : Collapse.BoundarySupply K A EW.early.β R.βd R.εN EW.early.Λ EW.early.w EW.early.Δ EW.early.σs
    EW.early.σc EW.early.μ EW.early.b EW.early.s EW.early.b' EW.early.s' EW.early.ε EW.early.γc
    EW.early.βc R.Lmax EW.early.τ EW.early.γ R.δlocal EW.early.εr EW.early.e EW.early.T V
    EW.early.vs EW.early.ζ EW.early.Λz EW.θ (Sq.W m) (Sq.g m)
    (Collapse.boundaryCounterexampleRatio Sq.δ₀ (m + 1)) (m + 1) (Sq.B m) oM}
  {Γ Sg eg : Fin 3 → ℝ} {DP : Collapse.BoundaryAugmentedPlaneModel S (Collapse.actualSlots S) Γ Sg eg}
  {Kj : ℕ} {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : Collapse.BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.a4_whole_ready
    (hval : Collapse.BoundaryChainChoiceValidity Ξ Γ Sg eg c cw cadj)
    (ea : Collapse.EarlyRowReady EW.early.toBoundaryEarlyOverX
      (100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0)))
    (mr : Collapse.MemberRowReady EW.early.toBoundaryEarlyOver m) :
    ∃ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs := by
  obtain ⟨hβ2, hγ, hd, hμ, hτ, hσc, hb, hε0, hε, hγc, hγc1, hβc1⟩ := ea.a4_premises
  exact C.exists_boundaryBases_with_wholeFiberSpec hβ2 hγ hd (by omega) mr.index hμ hτ hσc hb
    hval.c_two_lt_one_hundred_thousandth ea.hC hε0 hε hγc hγc1 hβc1

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.row_ready
    (rr : Collapse.RegisterRowReady R.toBoundaryRegisterOver (c 2))
    (hmem : Collapse.BoundaryMemberOutputWithChainScale Sq m R) :
    type_of% (C.cusp_core_row (rd := R.rd) R.rd_pos
      R.toBoundaryRegisterOver.rd_lt_ten_thousandth rr.rd_mul hmem.1.1.2 EW.θ_lt) :=
  C.cusp_core_row R.rd_pos R.toBoundaryRegisterOver.rd_lt_ten_thousandth rr.rd_mul
    hmem.1.1.2 EW.θ_lt

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.fibration_row_ready
    (hA4 : ∃ Bs : Collapse.Bases C.toChain, Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs)
    (rr : Collapse.RegisterRowReady R.toBoundaryRegisterOver (c 2))
    (hmem : Collapse.BoundaryMemberOutputWithChainScale Sq m R) :
    type_of% (C.fibration_row hA4 (rd := R.rd) R.rd_pos
      R.toBoundaryRegisterOver.rd_lt_ten_thousandth rr.rd_mul hmem.1.1.2 EW.θ_lt) :=
  C.fibration_row hA4 R.rd_pos R.toBoundaryRegisterOver.rd_lt_ten_thousandth
    rr.rd_mul hmem.1.1.2 EW.θ_lt

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.rim_mem_source_zero_ready
    (hval : Collapse.BoundaryChainChoiceValidity Ξ Γ Sg eg c cw cadj)
    (ea : Collapse.EarlyRowReady EW.early.toBoundaryEarlyOverX
      (100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0)))
    (Bs : Collapse.Bases C.toChain) {p : (Sq.W m).Carrier} (hp : p ∈ Bs.source 1)
    (hT : C.toChain.heightRatio p = 4 * EW.early.Δ) : p ∈ Bs.source 0 := by
  obtain ⟨h3, hβ2, hγ0, hγ34, hC⟩ := ea.f1_premises
  exact C.rim_mem_source_zero h3 hβ2 hγ0 hγ34 hval.c_two_lt_one_hundred_thousandth hC Bs hp hT

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.boundary_chain_row_ready
    (hval : Collapse.BoundaryChainChoiceValidity Ξ Γ Sg eg c cw cadj)
    (ea : Collapse.EarlyRowReady EW.early.toBoundaryEarlyOverX
      (100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0)))
    (rr : Collapse.RegisterRowReady R.toBoundaryRegisterOver (c 2))
    (hmem : Collapse.BoundaryMemberOutputWithChainScale Sq m R) {Bs : Collapse.Bases C.toChain}
    (WF : Collapse.BoundarySmoothWholeFiberSpec C.toChain Bs) :
    type_of% (C.boundaryBuffer_zeroDomains_cuspFront (rd := R.rd) ea.f1_premises.1 ea.f1_premises.2.1
      ea.f1_premises.2.2.1 ea.f1_premises.2.2.2.1 hval.c_two_lt_one_hundred_thousandth
      ea.f1_premises.2.2.2.2 ea.f3_premises.1 ea.f3_premises.2 R.rd_pos
      R.toBoundaryRegisterOver.rd_lt_ten_thousandth rr.rd_mul hmem.1.1.2 EW.θ_lt WF) :=
  C.boundaryBuffer_zeroDomains_cuspFront ea.f1_premises.1 ea.f1_premises.2.1 ea.f1_premises.2.2.1
    ea.f1_premises.2.2.2.1 hval.c_two_lt_one_hundred_thousandth ea.f1_premises.2.2.2.2
    ea.f3_premises.1 ea.f3_premises.2 R.rd_pos
    R.toBoundaryRegisterOver.rd_lt_ten_thousandth rr.rd_mul hmem.1.1.2 EW.θ_lt WF

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.exists_edgeParent_ready
    (hval : Collapse.BoundaryChainChoiceValidity Ξ Γ Sg eg c cw cadj)
    (ea : Collapse.EarlyRowReady EW.early.toBoundaryEarlyOverX
      (100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0)))
    (Bc : Collapse.BoundaryStageBasesCore C.toChain) (U : Set (Sq.W m).Carrier) (hU : IsOpen U)
    (hcut : Bc.source 1 = U ∩ {p | C.toChain.heightRatio p ≤ 4 * EW.early.Δ})
    (hsub : U ⊆ C.toChain.stageMap 1 ⁻¹' Bc.base 1)
    (hrk : ∀ p ∈ U, C.toChain.stageRank 1 p = 1) :
    Nonempty (Collapse.BoundaryEdgeParent C.toChain Bc.source Bc.base) := by
  obtain ⟨hε0, hε, hγc, hγc1, hβc1⟩ := EW.early.toBoundaryEarlyOver.edgeParent_numerics
  exact C.exists_edgeParent_of_core hval.c_two_lt_one_hundred_thousandth ea.hC hε0 hε hγc hγc1 hβc1 Bc U hU
    hcut hsub hrk

theorem _root_.DifferentialGeometry.Geometry.Collapse.BoundaryStageChainWithBounds.actualZeroDomain_cover_ready
    (ea : Collapse.EarlyRowReady EW.early.toBoundaryEarlyOverX
      (100 * (bder + 1) * (1 + bcut + cw 0 / Sg 0))) (k : S.ZeroIdx)
    (q : (Sq.W m).pieceInterior ⊤)
    (hq : (letI := inducedMetricSpace S.completion.metric; dist q k.1) <
      38 / 100 * S.zeroRadius k) :
    q.val ∈ interior (C.toChain.actualZeroDomain k) :=
  C.actualZeroDomain_cover ea.e_lt.le k q hq

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
