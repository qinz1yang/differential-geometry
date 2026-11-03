module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterPartialRowsStrategy

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Collapse

def ClosedStaticThresholds.withFdcCaps {D : ClosedEarlyData} (U : ClosedStaticThresholds D)
    (Lcf η₀f w₀f : ℝ → ℝ → ℝ → ℝ) : ClosedStaticThresholds D :=
  { U with
    sectionUp := fun st ci ex co => min (U.sectionUp st ci ex co)
      (posOr (1 / (10 ^ 4 * ex.Δ)))
    sectionUp_pos := fun st ci ex co => lt_min (U.sectionUp_pos st ci ex co) (posOr_pos _)
    wUp := fun st ci ex er Λ => min (U.wUp st ci ex er Λ) (posOr (w₀f ex.Δ ex.β₂ Λ))
    wUp_pos := fun st ci ex er Λ => lt_min (U.wUp_pos st ci ex er Λ) (posOr_pos _)
    splitUp := fun st ci ex er sc => min (U.splitUp st ci ex er sc)
      (posOr (η₀f ex.Δ ex.β₂ sc.Λ))
    splitUp_pos := fun st ci ex er sc => lt_min (U.splitUp_pos st ci ex er sc) (posOr_pos _)
    β₁Up := fun st ci ex er sc b => min (U.β₁Up st ci ex er sc b)
      (posOr (η₀f ex.Δ ex.β₂ sc.Λ))
    β₁Up_pos := fun st ci ex er sc b => lt_min (U.β₁Up_pos st ci ex er sc b) (posOr_pos _)
    T₀Low := fun st ci ex er sc b β₁ => max (U.T₀Low st ci ex er sc b β₁)
      (Lcf ex.Δ ex.β₂ sc.Λ) }

theorem ClosedStaticThresholds.withFdcCaps_refines {D : ClosedEarlyData}
    (U : ClosedStaticThresholds D) (Lcf η₀f w₀f : ℝ → ℝ → ℝ → ℝ) :
    ClosedStaticStrategyRefines (U.withFdcCaps Lcf η₀f w₀f) U where
  Nb_eq := rfl
  cw_eq := rfl
  I₁_eq := rfl
  LmaxLow_eq := rfl
  endpointUp_eq := rfl
  circleUp_le := fun _ _ _ _ _ => le_rfl
  threshold_le_threeSplittingExclusionThreshold := le_rfl
  β₂Up_le := fun _ _ _ => le_rfl
  ΔLow_ge := fun _ _ _ _ => le_rfl
  errorsUp_le := fun _ _ _ => le_rfl
  sectionUp_le := fun _ _ _ _ => min_le_left _ _
  coarseBorderBound_le := fun _ _ _ _ _ => le_rfl
  σcolUp_le := fun _ _ _ _ _ _ _ => le_rfl
  scaleUp_le := fun _ _ _ _ => le_rfl
  wUp_le := fun _ _ _ _ _ => min_le_left _ _
  splitUp_le := fun _ _ _ _ _ => min_le_left _ _
  β₁Up_le := fun _ _ _ _ _ _ => min_le_left _ _
  T₀Low_ge := fun _ _ _ _ _ _ _ => le_max_left _ _
  tailLow_ge := fun _ _ _ _ _ _ _ => le_rfl

theorem ClosedStaticRegister.fdcCaps {D : ClosedEarlyData} {U T : ClosedStaticThresholds D}
    {Lcf η₀f w₀f : ℝ → ℝ → ℝ → ℝ}
    (h : ClosedStrategyBelow T (U.withFdcCaps Lcf η₀f w₀f)) (R : ClosedStaticRegister D T)
    (hη₀ : 0 < η₀f R.later.excl.Δ R.later.excl.β₂ R.later.scale.Λ)
    (hw₀ : 0 < w₀f R.later.excl.Δ R.later.excl.β₂ R.later.scale.Λ) :
    R.later.err.bd.μ * R.later.excl.Δ < 1 / 10 ^ 4 ∧
      R.later.scale.w < w₀f R.later.excl.Δ R.later.excl.β₂ R.later.scale.Λ ∧
      R.later.split.b < η₀f R.later.excl.Δ R.later.excl.β₂ R.later.scale.Λ ∧
      R.later.split.β₁ < η₀f R.later.excl.Δ R.later.excl.β₂ R.later.scale.Λ ∧
      Lcf R.later.excl.Δ R.later.excl.β₂ R.later.scale.Λ ≤ R.later.split.T₀ := by
  have hΔ := R.later.Δ_pos
  have hsu := h.sectionUp_le R.stage R.later.circle R.later.excl R.later.err.co
  change _ ≤ min _ (posOr _) at hsu
  rw [posOr_eq (div_pos zero_lt_one
    (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 10) 4) hΔ))] at hsu
  have hμ : R.later.err.bd.μ < 1 / (10 ^ 4 * R.later.excl.Δ) :=
    (R.later.μ_lt.trans_le (min_le_right _ _)).trans_le (hsu.trans (min_le_right _ _))
  have hμΔ : R.later.err.bd.μ * R.later.excl.Δ < 1 / 10 ^ 4 :=
    (lt_div_iff₀ hΔ).mp (by simpa only [div_mul_eq_div_div] using hμ)
  have hwu := h.wUp_le R.stage R.later.circle R.later.excl R.later.err R.later.scale.Λ
  change _ ≤ min _ (posOr _) at hwu
  rw [posOr_eq hw₀] at hwu
  have hpu := h.splitUp_le R.stage R.later.circle R.later.excl R.later.err R.later.scale
  change _ ≤ min _ (posOr _) at hpu
  rw [posOr_eq hη₀] at hpu
  have hqu := h.β₁Up_le R.stage R.later.circle R.later.excl R.later.err R.later.scale
    R.later.split.b
  change _ ≤ min _ (posOr _) at hqu
  rw [posOr_eq hη₀] at hqu
  have htu := h.T₀Low_ge R.stage R.later.circle R.later.excl R.later.err R.later.scale
    R.later.split.b R.later.split.β₁
  change max _ _ ≤ _ at htu
  have hT₀ : T.T₀Low R.stage R.later.circle R.later.excl R.later.err R.later.scale
      R.later.split.b R.later.split.β₁ ≤ R.later.split.T₀ := (le_max_right _ _).trans R.later.T₀_ge
  exact ⟨hμΔ, (R.later.w_lt.trans_le (min_le_left _ _)).trans_le (hwu.trans (min_le_right _ _)),
    (R.later.b_lt.trans_le (min_le_left _ _)).trans_le (hpu.trans (min_le_right _ _)),
    (R.later.β₁_lt.trans_le (min_le_left _ _)).trans_le (hqu.trans (min_le_right _ _)),
    ((le_max_right _ _).trans htu).trans hT₀⟩

end DifferentialGeometry.Geometry.Collapse
