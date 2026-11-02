import DifferentialGeometry.Geometry.Collapse.BoundaryEarlyWithChoice
import DifferentialGeometry.Geometry.Collapse.BoundaryEarlyBetaBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryEarlyThresholds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.BoundaryEarlyWithChoice

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem exists_boundaryEarlyWithChoice_of_three (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) {Ch : Type}
    (egOf : Ch → Fin 3 → ℝ) (c : Ch) (χ : BoundaryChainThresholds) (heg : χ.eg = egOf c)
    {θ νBA : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1 / 100) (hθχ : θ ≤ χ.ϑ₀) (hν : 0 < νBA)
    (hν1 : νBA < 1 / 1000000) (hν3 : 3 * νBA ≤ threeSplittingExclusionThreshold.{0, 0})
    (Rq : LocalChartFamilyCollarScaleToleranceBounds) :
    ∃ EW : BoundaryEarlyWithChoice K hK A hA egOf, EW.choice = c ∧ EW.χ = χ ∧ EW.θ = θ ∧
      EW.splittingMargin = νBA ∧ 3 * EW.early.βc ≤ EW.early.β₂ ∧ ∃ P : LocalChartFamilyParameters, Rq.toStagedRequests.Meets P ∧
        EW.early.toBoundaryEarlyParams = P.toBdryParams := by
  obtain ⟨E, hEϑ, P, hM, h3, hEP⟩ := exists_boundaryEarlyChainScale_of_requests_with_three_beta_c_le
    (bdryThresholdsAugmented K hK A hA θ νBA) hθ hθ1 hν3 χ hθχ Rq
  have eβc : E.βc = P.βc := congrArg (fun q : BoundaryEarlyParams => q.βc) hEP
  have eβ₂ : E.β₂ = P.β₂ := congrArg (fun q : BoundaryEarlyParams => q.β₂) hEP
  refine ⟨⟨c, χ, heg, θ, hθ, hθ1, hθχ, νBA, hν, hν1, E, hEϑ⟩, rfl, rfl, rfl, rfl, ?_, P, hM, hEP⟩
  change 3 * E.βc ≤ E.β₂
  rw [eβc, eβ₂, ← P.β_two]
  exact h3

theorem exists_boundaryEarlyWithChoice_three (K : ℕ) (hK : 10 ≤ K) (A : ℝ → ℝ)
    (hA : ∀ w, 0 < w → w < euclideanThreeUnitBallVolume → 0 < A w) {Ch : Type}
    (egOf : Ch → Fin 3 → ℝ) (c : Ch) (χ : BoundaryChainThresholds) (heg : χ.eg = egOf c) :
    ∃ EW : BoundaryEarlyWithChoice K hK A hA egOf, EW.choice = c ∧ EW.χ = χ ∧
      3 * EW.early.βc ≤ EW.early.β₂ := by
  have hν3 : 3 * min χ.ν (1 / 2000000) ≤ threeSplittingExclusionThreshold.{0, 0} := by
    linarith only [χ.three_ν_le, min_le_left χ.ν (1 / 2000000)]
  obtain ⟨EW, hc, hχ, -, -, h3, -⟩ := exists_boundaryEarlyWithChoice_of_three K hK A hA egOf c
    χ heg (θ := min (1 / 200) χ.ϑ₀) (νBA := min χ.ν (1 / 2000000))
    (lt_min (by norm_num) χ.ϑ₀_pos) ((min_le_left _ _).trans_lt (by norm_num)) (min_le_right _ _)
    (lt_min χ.ν_pos (by norm_num)) ((min_le_right _ _).trans_lt (by norm_num)) hν3
    LocalChartFamilyCollarScaleToleranceBounds.trivial
  exact ⟨EW, hc, hχ, h3⟩

end DifferentialGeometry.Geometry.Collapse
