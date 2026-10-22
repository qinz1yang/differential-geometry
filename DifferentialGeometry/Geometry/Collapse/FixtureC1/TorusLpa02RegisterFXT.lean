import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusLpa02WitnessFXT
import DifferentialGeometry.Geometry.Collapse.FixtureC1.TorusRegisterFamilyFXR

set_option autoImplicit false

noncomputable section

open Set Function Metric DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] torMS_FXC1

theorem torDiam_le_FXT (Λ : TorusPeriods_FXC1) :
    Metric.diam (univ : Set (Tor_FXC1 Λ)) ≤ 2 * (Λ.L 0 + Λ.L 1 + Λ.L 2) := by
  have hL : 0 ≤ Λ.L 0 + Λ.L 1 + Λ.L 2 := by
    have h0 := Λ.pos 0; have h1 := Λ.pos 1; have h2 := Λ.pos 2
    linarith only [h0, h1, h2]
  refine Metric.diam_le_of_forall_dist_le (by linarith only [hL]) fun x _ y _ => ?_
  obtain ⟨a, ha, rfl⟩ := torPi_surjective_FXC1 Λ x
  obtain ⟨y', rfl⟩ := torPi_surjective_FXC1 Λ y
  obtain ⟨a', ha', ha'e⟩ := exists_mem_closedBall_torPi_eq_FXC1 Λ a
  obtain ⟨b', hb', hb'e⟩ := exists_mem_closedBall_torPi_eq_FXC1 Λ y'
  rw [← ha'e, ← hb'e]
  refine (dist_le_of_edist_le_FXC1 Λ _ _ _ (norm_nonneg _) (edist_torPi_le_FXC1 Λ a' b')).trans ?_
  rw [mem_closedBall, dist_zero_right] at ha' hb'
  calc ‖a' - b'‖ ≤ ‖a'‖ + ‖b'‖ := norm_sub_le _ _
    _ ≤ 2 * (Λ.L 0 + Λ.L 1 + Λ.L 2) := by linarith only [ha', hb']

def torFibre_FXT (β₂ w : ℝ) : ℝ := min β₂ (w / 4)

def torDiam_FXT (β₂ w : ℝ) : ℝ := 2 * (2 * (torRegSide_OFC β₂ : ℝ) + torFibre_FXT β₂ w)

def torErr_FXT (ε₀ : ℝ) : ℝ := min (ε₀ / 2) (1 / 8)

def torCone_FXT (ε₀ : ℝ) : ℝ :=
  min (radialSmoothingConeError (torErr_FXT ε₀ / 4)) (1 / 2) / 2

def torLpa02V_FXT (β₂ w ε₀ T₀ : ℝ) : ℝ :=
  T₀ + |4 * T₀ * torDiam_FXT β₂ w / (torCone_FXT ε₀ ^ 2 * torFibre_FXT β₂ w)|

theorem torErr_pos_FXT {ε₀ : ℝ} (h : 0 < ε₀) : 0 < torErr_FXT ε₀ :=
  lt_min (half_pos h) (by norm_num)

theorem torCone_pos_FXT {ε₀ : ℝ} (h : 0 < ε₀) : 0 < torCone_FXT ε₀ := by
  have h1 := radialSmoothingConeError_pos (θ := torErr_FXT ε₀ / 4)
    (div_pos (torErr_pos_FXT h) (by norm_num))
  exact div_pos (lt_min h1 (by norm_num)) (by norm_num)

theorem torCone_lt_FXT {ε₀ : ℝ} (h : 0 < ε₀) :
    torCone_FXT ε₀ < radialSmoothingConeError (torErr_FXT ε₀ / 4) := by
  have h1 := radialSmoothingConeError_pos (θ := torErr_FXT ε₀ / 4)
    (div_pos (torErr_pos_FXT h) (by norm_num))
  have h2 := min_le_left (radialSmoothingConeError (torErr_FXT ε₀ / 4)) (1 / 2)
  unfold torCone_FXT
  linarith

theorem torErr_lt_one_FXT (ε₀ : ℝ) : torErr_FXT ε₀ < 1 :=
  (min_le_right _ _).trans_lt (by norm_num)

theorem torFibre_pos_FXT {β₂ w : ℝ} (hβ : 0 < β₂) (hw : 0 < w) : 0 < torFibre_FXT β₂ w :=
  lt_min hβ (div_pos hw (by norm_num))

theorem torDiam_nonneg_FXT {β₂ w : ℝ} (hβ : 0 < β₂) (hw : 0 < w) : 0 ≤ torDiam_FXT β₂ w := by
  have hf : (0 : ℝ) ≤ torFibre_FXT β₂ w := (torFibre_pos_FXT hβ hw).le
  unfold torDiam_FXT
  exact mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hf)

theorem torLpa02V_spec_FXT {β₂ w ε₀ T₀ : ℝ} (hβ : 0 < β₂) (hw : 0 < w) (hε : 0 < ε₀)
    (hT : 0 < T₀) :
    T₀ ≤ torLpa02V_FXT β₂ w ε₀ T₀ ∧
      4 * T₀ * torDiam_FXT β₂ w ≤
        torCone_FXT ε₀ ^ 2 * torFibre_FXT β₂ w * torLpa02V_FXT β₂ w ε₀ T₀ := by
  have hf := torFibre_pos_FXT hβ hw
  have hδ := torCone_pos_FXT hε
  have hD := torDiam_nonneg_FXT hβ hw
  have hq : 0 < torCone_FXT ε₀ ^ 2 * torFibre_FXT β₂ w := mul_pos (pow_pos hδ 2) hf
  have hA : 0 ≤ 4 * T₀ * torDiam_FXT β₂ w / (torCone_FXT ε₀ ^ 2 * torFibre_FXT β₂ w) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hT.le) hD) hq.le
  have hnonneg : 0 ≤ torCone_FXT ε₀ ^ 2 * torFibre_FXT β₂ w * T₀ :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hf.le) hT.le
  refine ⟨le_add_of_nonneg_right (abs_nonneg _), ?_⟩
  unfold torLpa02V_FXT
  rw [abs_of_nonneg hA]
  have hcancel : torCone_FXT ε₀ ^ 2 * torFibre_FXT β₂ w *
      (4 * T₀ * torDiam_FXT β₂ w / (torCone_FXT ε₀ ^ 2 * torFibre_FXT β₂ w)) =
      4 * T₀ * torDiam_FXT β₂ w := mul_div_cancel₀ _ hq.ne'
  calc 4 * T₀ * torDiam_FXT β₂ w
      ≤ torCone_FXT ε₀ ^ 2 * torFibre_FXT β₂ w * T₀ + 4 * T₀ * torDiam_FXT β₂ w := by
        linarith only [hnonneg]
    _ = torCone_FXT ε₀ ^ 2 * torFibre_FXT β₂ w *
          (T₀ + 4 * T₀ * torDiam_FXT β₂ w / (torCone_FXT ε₀ ^ 2 * torFibre_FXT β₂ w)) := by
        rw [mul_add, hcancel]

private theorem torRegDiam_eq_FXT {β₂ w : ℝ} (hβ : 0 < β₂) (hw : 0 < w) :
    2 * ((torRegPeriodsF_RHB β₂ w hβ hw).L 0 + (torRegPeriodsF_RHB β₂ w hβ hw).L 1 +
      (torRegPeriodsF_RHB β₂ w hβ hw).L 2) = torDiam_FXT β₂ w := by
  simp only [torRegPeriodsF_L0_RHB, torRegPeriodsF_L1_RHB, torRegPeriodsF_L2_eq_RHB,
    torDiam_FXT, torFibre_FXT]
  ring

def ClosedThresholdsV4.withTorusV_FXT {D : ClosedEarlyData} (T : ClosedThresholdsV4 D) :
    ClosedThresholdsV4 D :=
  { T with
    lpa02V := fun _ _ ex er sc _ _ T₀ => torLpa02V_FXT ex.β₂ sc.w er.co.ε₀ T₀
    T₀_le_lpa02V := fun _ _ _ _ _ _ _ _ => le_add_of_nonneg_right (abs_nonneg _) }

theorem ClosedThresholdsV4.withTorusV_below_FXT {D : ClosedEarlyData}
    {T U : ClosedThresholdsV4 D} (h : ClosedStrategyBelowV4 T U) :
    ClosedStrategyBelowV4 T.withTorusV_FXT U := by
  exact ⟨h.lc18_le, h.circleUp_le, h.β₂Up_le, h.ΔLow_ge, h.errorsUp_le, h.sectionUp_le,
    h.lfr29W_le, h.endpointUp_le, h.σcolUp_le, h.scaleUp_le, h.wUp_le, h.splitUp_le,
    h.β₁Up_le, h.T₀Low_ge, h.LmaxLow_ge, h.tailLow_ge⟩

section Register

variable {D : ClosedEarlyData} {T : ClosedThresholdsV4 D}
  (R : ClosedRegisterV4 D T.withTorusV_FXT)

theorem ClosedRegisterV4.V_eq_FXT :
    R.later.split.V = torLpa02V_FXT R.later.excl.β₂ R.later.scale.w R.later.err.co.ε₀
      R.later.split.T₀ :=
  R.later.V_eq

theorem ClosedRegisterV4.torPeriods_lower_FXT :
    ∀ i, torFibre_FXT R.later.excl.β₂ R.later.scale.w ≤ (torRegPeriodsR_RHB R).L i := by
  have hβ := R.later.β₂_pos
  have hβ1 : R.later.excl.β₂ < 1 :=
    R.later.β₂_lt.trans_le ((min_le_right _ _).trans (by norm_num))
  have hN : 8 / R.later.excl.β₂ ≤ (torRegSide_OFC R.later.excl.β₂ : ℝ) := Nat.le_ceil _
  have h8 : 1 ≤ 8 / R.later.excl.β₂ := by rw [le_div_iff₀ hβ]; linarith
  have hf : torFibre_FXT R.later.excl.β₂ R.later.scale.w ≤ 1 :=
    (min_le_left _ _).trans hβ1.le
  have hNle : torFibre_FXT R.later.excl.β₂ R.later.scale.w ≤
      (torRegSide_OFC R.later.excl.β₂ : ℝ) := hf.trans (h8.trans hN)
  intro i
  fin_cases i
  · simpa [torRegPeriodsR_RHB, torRegPeriodsF_RHB] using hNle
  · simpa [torRegPeriodsR_RHB, torRegPeriodsF_RHB] using hNle
  · exact le_of_eq (show torFibre_FXT R.later.excl.β₂ R.later.scale.w =
        (torRegPeriodsR_RHB R).L 2 from by
      simp only [torRegPeriodsR_RHB, torRegPeriodsF_L2_eq_RHB, torFibre_FXT])

theorem ClosedRegisterV4.torRegLpa02Witness_FXT (Kf : ℕ) :
    Lpa02WitnessV2 (torRegModelF_FXR R).gX Kf R.later.scale.Λ R.later.scale.w
      (torErr_FXT R.later.err.co.ε₀) R.later.err.co.e₀ R.later.split.T₀ R.later.split.V
      (torCone_FXT R.later.err.co.ε₀) := by
  have hβ := R.later.β₂_pos
  have hw := R.later.w_pos
  have hε := R.later.ε₀_pos
  have hspec := torLpa02V_spec_FXT hβ hw hε R.later.T₀_pos_VAL6
  rw [← ClosedRegisterV4.V_eq_FXT R] at hspec
  refine torLpa02Witness_FXT (torRegPeriodsR_RHB R)
    (D := torDiam_FXT R.later.excl.β₂ R.later.scale.w) (torFibre_pos_FXT hβ hw)
    (ClosedRegisterV4.torPeriods_lower_FXT R) ?_ Kf (torErr_pos_FXT hε) (torErr_lt_one_FXT _)
    R.later.e₀_pos R.later.e₀_lt_VAL6 (torCone_pos_FXT hε) (torCone_lt_FXT hε)
    R.later.T₀_pos_VAL6 R.later.T₀_le_V_VAL6 ?_
  · refine (torDiam_le_FXT (torRegPeriodsR_RHB R)).trans_eq ?_
    exact torRegDiam_eq_FXT R.later.β₂_pos R.later.w_pos
  · exact hspec.2

end Register

end DifferentialGeometry.Geometry.Collapse
