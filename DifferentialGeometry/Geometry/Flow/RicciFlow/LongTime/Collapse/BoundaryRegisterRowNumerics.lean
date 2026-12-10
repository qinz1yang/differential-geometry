module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterRowBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryEarlyWithChoice

public section

set_option autoImplicit false

noncomputable section

open Set Function Filter

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

namespace BoundaryRegisterOver

variable {Θ : Collapse.BoundaryParameterThresholds} {E : Collapse.BoundaryEarlyOver Θ} {V : ℝ}
  (R : Collapse.BoundaryRegisterOver E V)

end BoundaryRegisterOver

theorem exists_boundaryEarlyWithChoice_rows (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → 0 < A w) {Ch : Type}
    (egOf : Ch → Fin 3 → ℝ) (c : Ch) (χ : Collapse.BoundaryChainThresholds) (heg : χ.eg = egOf c)
    {θ νBA : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1 / 100) (hθχ : θ ≤ χ.ϑ₀) (hν : 0 < νBA)
    (hν1 : νBA < 1 / 1000000) (hν3 : 3 * νBA ≤ Collapse.threeSplittingExclusionThreshold.{0, 0})
    (Cρ : ℝ) :
    ∃ EW : BoundaryEarlyWithChoice K hK A hA egOf, EW.choice = c ∧ EW.χ = χ ∧ EW.θ = θ ∧
      EW.splittingMargin = νBA ∧ EW.early.e < 1 / 1000 ∧ Cρ * EW.early.Λ * EW.early.Δ < 1 / 1000000 := by
  refine (exists_boundary_early_choice K hK A hA egOf c χ heg hθ hθ1 hθχ
    hν hν1 hν3 (Collapse.bdryRowRequests Cρ)).imp ?_
  intro EW hEW
  rcases hEW with ⟨hc, hχ, hθ', hν', P, hM, hEP⟩
  refine ⟨hc, hχ, hθ', hν', ?_, ?_⟩
  · exact Collapse.e_lt_milli_of_prefix EW.early.toBoundaryEarlyOver hEP
  · exact Collapse.hC_of_early_request EW.early.toBoundaryEarlyOver hEP hM

namespace BoundaryEarlyOver

variable {Θ : Collapse.BoundaryParameterThresholds} (E : Collapse.BoundaryEarlyOver Θ)

end BoundaryEarlyOver

theorem exists_boundaryRegister_rowPremises {K : ℕ} {hK : 10 ≤ K} {A : ℝ → ℝ}
    {hA : ∀ w, 0 < w → w < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume → 0 < A w} {Ch : Type}
    {egOf : Ch → Fin 3 → ℝ} (EW : BoundaryEarlyWithChoice K hK A hA egOf)
    (Sq : Collapse.BoundaryStandingSequence K A
      (bdryThresholdsAugmented K hK A hA EW.θ EW.splittingMargin).δStar) (c2 : ℝ) :
    EW.θ < 1 / 100 ∧ ∃ V : ℝ, ∃ R : Collapse.BoundaryRegisterOverChainScale EW.early V,
      0 < R.rd ∧ R.rd < 1 / 10000 ∧ 20 * (c2 + 1) * R.rd < 1 / 1000000 ∧
      ∃ n₀ : ℕ, ∀ m, n₀ ≤ m → Collapse.BoundaryMemberOutputWithChainScale Sq m R ∧
        1000 * Collapse.boundaryCounterexampleRatio Sq.δ₀ (m + 1) ^ 2 <
          EW.early.w / (2 * (1 + 2 * EW.early.Λ⁻¹) ^ 3) * min (1 / 2) (R.rd / 4) ^ 2 := by
  obtain ⟨V, -, R, -, -, -, -, hrd, n₀, hR⟩ :=
    exists_boundarySequenceAssignment_of_early_choice_satisfying_late_requests EW Sq (Collapse.bdryRdRequest c2)
  refine ⟨EW.θ_lt, V, R, R.rd_pos, R.toBoundaryRegisterOver.rd_lt_ten_thousandth,
    R.toBoundaryRegisterOver.rd_mul_lt_of_request hrd, n₀, ?_⟩
  intro m hm
  exact ⟨hR m hm, (hR m hm).1.1.2⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
