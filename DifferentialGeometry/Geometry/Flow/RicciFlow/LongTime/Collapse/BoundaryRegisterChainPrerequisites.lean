module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterChainThresholds
public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterRowBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryEarlyWithChoice
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryRegisterRowPrerequisites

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

attribute [local instance] interiorCharted interiorManifold

attribute [local instance] BoundaryStandingSequence.conn

theorem exists_earlyWithChoice_halved_ready (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) (eg : Fin 3 → ℝ)
    (χ : BoundaryChainThresholds) (hχeg : ∀ j, χ.eg j = eg j / 2) (Cρ : ℝ) :
    ∃ EW : BoundaryEarlyWithChoice K hK A hA (fun e : Fin 3 → ℝ => fun j => e j / 2),
      EW.choice = eg ∧ EW.χ = χ ∧ EarlyRowReady EW.early.toBoundaryEarlyOverX Cρ := by
  have hχeg' : χ.eg = (fun e : Fin 3 → ℝ => fun j => e j / 2) eg := funext hχeg
  have hθ0 : 0 < min (1 / 200 : ℝ) χ.ϑ₀ := lt_min (by norm_num) χ.ϑ₀_pos
  have hθ1 : min (1 / 200 : ℝ) χ.ϑ₀ < 1 / 100 := (min_le_left _ _).trans_lt (by norm_num)
  have hθ2 : min (1 / 200 : ℝ) χ.ϑ₀ ≤ χ.ϑ₀ := min_le_right _ _
  have hν0 : 0 < min χ.ν (1 / 2000000) := lt_min χ.ν_pos (by norm_num)
  have hν1 : min χ.ν (1 / 2000000) < 1 / 1000000 := (min_le_right _ _).trans_lt (by norm_num)
  have hν3 : 3 * min χ.ν (1 / 2000000) ≤ threeSplittingExclusionThreshold.{0, 0} := by
    linarith [χ.three_ν_le, min_le_left χ.ν (1 / 2000000)]
  obtain ⟨EW, hc, hχ, -, -, hea⟩ := exists_boundaryEarlyWithChoice_ready K hK A hA
    (fun e : Fin 3 → ℝ => fun j => e j / 2) eg χ hχeg' hθ0 hθ1 hθ2 hν0 hν1 hν3 Cρ
  exact ⟨EW, hc, hχ, hea⟩

theorem exists_boundaryChainE_register_stored_ready (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) (Kj : ℕ) {cadj : ℝ}
    (hcadj : 0 < cadj) :
    ∃ (Ξ Γ Sg eg c cw : Fin 3 → ℝ), BoundaryChainChoiceValidity Ξ Γ Sg eg c cw cadj ∧
      ∃ EW : BoundaryEarlyWithChoice K hK A hA (fun e : Fin 3 → ℝ => fun j => e j / 2),
        EW.choice = eg ∧
        EarlyRowReady EW.early.toBoundaryEarlyOverX
          (100 * (boundaryDerivBound + 1) *
            (1 + boundaryChainCutoffConst + cw 0 / Sg 0)) ∧
        ∀ Sq : BoundaryStandingSequence K A
            (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar,
          ∃ V : ℝ, ∃ R : BoundaryRegisterOverChainScale EW.early V,
            RegisterRowReady R.toBoundaryRegisterOver (c 2) ∧
            ∃ n₀ : ℕ, ∀ m, n₀ ≤ m → BoundaryMemberOutputWithChainScale Sq m R ∧
              MemberRowReady EW.early.toBoundaryEarlyOver m ∧
              ∀ oM : ManifoldOrientation 𝓘(ℝ, E3) ((Sq.W m).pieceInterior ⊤) 3,
                ∀ S : BoundarySupply K A EW.early.β R.βd R.εN EW.early.Λ EW.early.w EW.early.Δ
                    EW.early.σs EW.early.σc EW.early.μ EW.early.b EW.early.s EW.early.b' EW.early.s'
                    EW.early.ε EW.early.γc EW.early.βc R.Lmax EW.early.τ EW.early.γ R.δlocal
                    EW.early.εr EW.early.e EW.early.T V EW.early.vs EW.early.ζ EW.early.Λz EW.θ
                    (Sq.W m) (Sq.g m) (boundaryCounterexampleRatio Sq.δ₀ (m + 1)) (m + 1)
                    (Sq.B m) oM,
                  S.SeparatedCollarZero →
                  ∃ DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg,
                    ∃ C : BoundaryStageChainWithBounds DP Kj Ξ c cw boundaryChainCutoffConst
                        boundaryDerivBound cutoffKappa cadj,
                      ∀ st, ∃ O, C.toChain.slot st = .active O := by
  have hall := exists_boundaryChainE_register Kj hcadj
  obtain ⟨Ξ, Γ, Sg, eg, c, cw, χ, hval, hχeg, -, hmain⟩ := hall
  have hEW := exists_earlyWithChoice_halved_ready K hK A hA eg χ hχeg
    (100 * (boundaryDerivBound + 1) * (1 + boundaryChainCutoffConst + cw 0 / Sg 0))
  obtain ⟨EW, hc, hχ, hea⟩ := hEW
  subst hχ
  refine ⟨Ξ, Γ, Sg, eg, c, cw, hval, EW, hc, hea, fun Sq => ?_⟩
  have hreg := exists_register_ready EW Sq (c 2)
  obtain ⟨V, R, hrr, n₀, hR⟩ := hreg
  refine ⟨V, R, hrr, n₀, fun m hm => ⟨(hR m hm).1, (hR m hm).2, fun oM S hsep => ?_⟩⟩
  exact hmain EW.early.toBoundaryEarlyOverX R.toBoundaryRegisterOverX EW.θ_pos.le
    EW.θ_le S hsep

theorem exists_earlyWithChoice_halved (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) (eg : Fin 3 → ℝ)
    (χ : BoundaryChainThresholds) (hχeg : ∀ j, χ.eg j = eg j / 2) (Cρ : ℝ) :
    ∃ EW : BoundaryEarlyWithChoice K hK A hA (fun e : Fin 3 → ℝ => fun j => e j / 2),
      EW.choice = eg ∧ EW.χ = χ ∧ ∃ P : LocalChartFamilyParameters,
        EW.early.toBoundaryEarlyParams = P.toBdryParams ∧
          (bdryRowRequests Cρ).toStagedRequests.Meets P := by
  have hχeg' : χ.eg = (fun e : Fin 3 → ℝ => fun j => e j / 2) eg := funext hχeg
  have hθ0 : 0 < min (1 / 200 : ℝ) χ.ϑ₀ := lt_min (by norm_num) χ.ϑ₀_pos
  have hθ1 : min (1 / 200 : ℝ) χ.ϑ₀ < 1 / 100 := (min_le_left _ _).trans_lt (by norm_num)
  have hθ2 : min (1 / 200 : ℝ) χ.ϑ₀ ≤ χ.ϑ₀ := min_le_right _ _
  have hν0 : 0 < min χ.ν (1 / 2000000) := lt_min χ.ν_pos (by norm_num)
  have hν1 : min χ.ν (1 / 2000000) < 1 / 1000000 := (min_le_right _ _).trans_lt (by norm_num)
  have hν3 : 3 * min χ.ν (1 / 2000000) ≤ threeSplittingExclusionThreshold.{0, 0} := by
    linarith [χ.three_ν_le, min_le_left χ.ν (1 / 2000000)]
  obtain ⟨EW, hc, hχ, -, -, P, hM, hEP⟩ := exists_boundary_early_choice K hK A hA
    (fun e : Fin 3 → ℝ => fun j => e j / 2) eg χ hχeg' hθ0 hθ1 hθ2 hν0 hν1 hν3
    (bdryRowRequests Cρ)
  exact ⟨EW, hc, hχ, P, hEP, hM⟩

theorem exists_register_rdRequest {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w} {Ch : Type}
    {egOf : Ch → Fin 3 → ℝ} (EW : BoundaryEarlyWithChoice K hK A hA egOf)
    (Sq : BoundaryStandingSequence K A
      (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar) (c2 : ℝ) :
    ∃ V : ℝ, ∃ R : BoundaryRegisterOverChainScale EW.early V,
      R.rd ≤ (bdryRdRequest c2).rd V R.δlocal R.Lmax R.βd R.εN R.Hd ∧
      ∃ n₀ : ℕ, ∀ m, n₀ ≤ m → BoundaryMemberOutputWithChainScale Sq m R := by
  obtain ⟨V, -, R, -, -, -, -, hrd, n₀, hR⟩ :=
    exists_boundarySequenceAssignment_of_early_choice_satisfying_late_requests EW Sq (bdryRdRequest c2)
  exact ⟨V, R, hrd, n₀, hR⟩

theorem exists_boundaryChainE_register_stored (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) (Kj : ℕ) {cadj : ℝ}
    (hcadj : 0 < cadj) :
    ∃ (Ξ Γ Sg eg c cw : Fin 3 → ℝ), BoundaryChainChoiceValidity Ξ Γ Sg eg c cw cadj ∧
      ∃ EW : BoundaryEarlyWithChoice K hK A hA (fun e : Fin 3 → ℝ => fun j => e j / 2),
        EW.choice = eg ∧
        (∃ P : LocalChartFamilyParameters, EW.early.toBoundaryEarlyParams = P.toBdryParams ∧
          (bdryRowRequests (100 * (boundaryDerivBound + 1) *
            (1 + boundaryChainCutoffConst + cw 0 / Sg 0))).toStagedRequests.Meets P) ∧
        ∀ Sq : BoundaryStandingSequence K A
            (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar,
          ∃ V : ℝ, ∃ R : BoundaryRegisterOverChainScale EW.early V,
            R.rd ≤ (bdryRdRequest (c 2)).rd V R.δlocal R.Lmax R.βd R.εN R.Hd ∧
            ∃ n₀ : ℕ, ∀ m, n₀ ≤ m → BoundaryMemberOutputWithChainScale Sq m R ∧
              ∀ oM : ManifoldOrientation 𝓘(ℝ, E3) ((Sq.W m).pieceInterior ⊤) 3,
                ∀ S : BoundarySupply K A EW.early.β R.βd R.εN EW.early.Λ EW.early.w EW.early.Δ
                    EW.early.σs EW.early.σc EW.early.μ EW.early.b EW.early.s EW.early.b' EW.early.s'
                    EW.early.ε EW.early.γc EW.early.βc R.Lmax EW.early.τ EW.early.γ R.δlocal
                    EW.early.εr EW.early.e EW.early.T V EW.early.vs EW.early.ζ EW.early.Λz EW.θ
                    (Sq.W m) (Sq.g m) (boundaryCounterexampleRatio Sq.δ₀ (m + 1)) (m + 1)
                    (Sq.B m) oM,
                  S.SeparatedCollarZero →
                  ∃ DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg,
                    ∃ C : BoundaryStageChainWithBounds DP Kj Ξ c cw boundaryChainCutoffConst
                        boundaryDerivBound cutoffKappa cadj,
                      ∀ st, ∃ O, C.toChain.slot st = .active O := by
  have hall := exists_boundaryChainE_register Kj hcadj
  obtain ⟨Ξ, Γ, Sg, eg, c, cw, χ, hval, hχeg, -, hmain⟩ := hall
  have hEW := exists_earlyWithChoice_halved K hK A hA eg χ hχeg
    (100 * (boundaryDerivBound + 1) * (1 + boundaryChainCutoffConst + cw 0 / Sg 0))
  obtain ⟨EW, hc, hχ, P, hEP, hM⟩ := hEW
  subst hχ
  refine ⟨Ξ, Γ, Sg, eg, c, cw, hval, EW, hc, ⟨P, hEP, hM⟩, fun Sq => ?_⟩
  have hreg := exists_register_rdRequest EW Sq (c 2)
  obtain ⟨V, R, hrd, n₀, hR⟩ := hreg
  refine ⟨V, R, hrd, n₀, fun m hm => ⟨hR m hm, fun oM S hsep => ?_⟩⟩
  exact hmain EW.early.toBoundaryEarlyOverX R.toBoundaryRegisterOverX EW.θ_pos.le
    EW.θ_le S hsep


end DifferentialGeometry.Geometry.Collapse
