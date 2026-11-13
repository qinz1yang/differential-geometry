module

public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusConeWitness
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusClosedRegisterFamily
public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function _root_.Metric DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

theorem torDiam_le (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) :
    Metric.diam (univ : Set (DifferentialGeometry.FlatTorus.Tor Λ)) ≤ 2 * (Λ.L 0 + Λ.L 1 + Λ.L 2) := by
  have h := DifferentialGeometry.FlatTorus.diam_le_sum_periods
    (ι := Fin 3) (X := DifferentialGeometry.FlatTorus.Tor Λ) (L := Λ.L) Λ.pos (DifferentialGeometry.FlatTorus.torPi Λ)
    (fun x y => DifferentialGeometry.FlatTorus.dist_le_of_edist_le Λ _ _ ‖x - y‖ (norm_nonneg _)
      (DifferentialGeometry.FlatTorus.edist_torPi_le Λ x y))
    (fun x => by
      obtain ⟨a, rfl⟩ := DifferentialGeometry.FlatTorus.torPi_surjective Λ x
      obtain ⟨y, hy, hya⟩ := DifferentialGeometry.FlatTorus.exists_mem_closedBall_torPi_eq Λ a
      exact ⟨y, by simpa [mem_closedBall, Fin.sum_univ_three] using hy, hya⟩)
  simpa [Fin.sum_univ_three] using h

def torFibre (β₂ w : ℝ) : ℝ := min β₂ (w / 4)

def torDiam (β₂ w : ℝ) : ℝ := 2 * (2 * (torRegSide β₂ : ℝ) + torFibre β₂ w)

def torErr (ε₀ : ℝ) : ℝ := min (ε₀ / 2) (1 / 8)

def torCone (ε₀ : ℝ) : ℝ :=
  min (radialSmoothingConeError (torErr ε₀ / 4)) (1 / 2) / 2

def torusConeScale (β₂ w ε₀ T₀ : ℝ) : ℝ :=
  T₀ + |4 * T₀ * torDiam β₂ w / (torCone ε₀ ^ 2 * torFibre β₂ w)|

theorem torErr_pos {ε₀ : ℝ} (h : 0 < ε₀) : 0 < torErr ε₀ :=
  lt_min (half_pos h) (by norm_num)

theorem torCone_pos {ε₀ : ℝ} (h : 0 < ε₀) : 0 < torCone ε₀ := by
  have h1 := radialSmoothingConeError_pos (θ := torErr ε₀ / 4)
    (div_pos (torErr_pos h) (by norm_num))
  exact div_pos (lt_min h1 (by norm_num)) (by norm_num)

theorem torCone_lt {ε₀ : ℝ} (h : 0 < ε₀) :
    torCone ε₀ < radialSmoothingConeError (torErr ε₀ / 4) := by
  have h1 := radialSmoothingConeError_pos (θ := torErr ε₀ / 4)
    (div_pos (torErr_pos h) (by norm_num))
  have h2 := min_le_left (radialSmoothingConeError (torErr ε₀ / 4)) (1 / 2)
  unfold torCone
  linarith

theorem torErr_lt_one (ε₀ : ℝ) : torErr ε₀ < 1 :=
  (min_le_right _ _).trans_lt (by norm_num)

theorem torFibre_pos {β₂ w : ℝ} (hβ : 0 < β₂) (hw : 0 < w) : 0 < torFibre β₂ w :=
  lt_min hβ (div_pos hw (by norm_num))

theorem torDiam_nonneg {β₂ w : ℝ} (hβ : 0 < β₂) (hw : 0 < w) : 0 ≤ torDiam β₂ w := by
  have hf : (0 : ℝ) ≤ torFibre β₂ w := (torFibre_pos hβ hw).le
  unfold torDiam
  exact mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hf)

theorem torusConeScale_spec {β₂ w ε₀ T₀ : ℝ} (hβ : 0 < β₂) (hw : 0 < w) (hε : 0 < ε₀)
    (hT : 0 < T₀) :
    T₀ ≤ torusConeScale β₂ w ε₀ T₀ ∧
      4 * T₀ * torDiam β₂ w ≤
        torCone ε₀ ^ 2 * torFibre β₂ w * torusConeScale β₂ w ε₀ T₀ := by
  have hf := torFibre_pos hβ hw
  have hδ := torCone_pos hε
  have hD := torDiam_nonneg hβ hw
  have hq : 0 < torCone ε₀ ^ 2 * torFibre β₂ w := mul_pos (pow_pos hδ 2) hf
  have hA : 0 ≤ 4 * T₀ * torDiam β₂ w / (torCone ε₀ ^ 2 * torFibre β₂ w) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hT.le) hD) hq.le
  have hnonneg : 0 ≤ torCone ε₀ ^ 2 * torFibre β₂ w * T₀ :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hf.le) hT.le
  refine ⟨le_add_of_nonneg_right (abs_nonneg _), ?_⟩
  unfold torusConeScale
  rw [abs_of_nonneg hA]
  have hcancel : torCone ε₀ ^ 2 * torFibre β₂ w *
      (4 * T₀ * torDiam β₂ w / (torCone ε₀ ^ 2 * torFibre β₂ w)) =
      4 * T₀ * torDiam β₂ w := mul_div_cancel₀ _ hq.ne'
  calc 4 * T₀ * torDiam β₂ w
      ≤ torCone ε₀ ^ 2 * torFibre β₂ w * T₀ + 4 * T₀ * torDiam β₂ w := by
        linarith only [hnonneg]
    _ = torCone ε₀ ^ 2 * torFibre β₂ w *
          (T₀ + 4 * T₀ * torDiam β₂ w / (torCone ε₀ ^ 2 * torFibre β₂ w)) := by
        rw [mul_add, hcancel]

private theorem torRegDiam_eq_FXT {β₂ w : ℝ} (hβ : 0 < β₂) (hw : 0 < w) :
    2 * ((torusRegularWindowPeriods β₂ w hβ hw).L 0 + (torusRegularWindowPeriods β₂ w hβ hw).L 1 +
      (torusRegularWindowPeriods β₂ w hβ hw).L 2) = torDiam β₂ w := by
  simp only [torRegPeriodsF, torus_window_periods_second_axis_eq_side_length, torRegPeriodsF_L2_eq,
    torDiam, torFibre]
  ring

def ClosedStaticThresholds.withTorusV {D : ClosedEarlyData} (T : ClosedStaticThresholds D) :
    ClosedStaticThresholds D :=
  { T with
    volumeScale := fun _ _ ex er sc _ _ T₀ => torusConeScale ex.β₂ sc.w er.co.ε₀ T₀
    T₀_le_lpa02V := fun _ _ _ _ _ _ _ _ => le_add_of_nonneg_right (abs_nonneg _) }

theorem ClosedStaticThresholds.withTorusV_below {D : ClosedEarlyData}
    {T U : ClosedStaticThresholds D} (h : ClosedStrategyBelow T U) :
    ClosedStrategyBelow T.withTorusV U := by
  exact ⟨h.threshold_le_threeSplittingExclusionThreshold, h.circleUp_le, h.β₂Up_le, h.ΔLow_ge, h.errorsUp_le, h.sectionUp_le,
    h.coarseBorderScale_le, h.endpointUp_le, h.σcolUp_le, h.scaleUp_le, h.wUp_le, h.splitUp_le,
    h.β₁Up_le, h.T₀Low_ge, h.LmaxLow_ge, h.tailLow_ge⟩

section Register

variable {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
  (R : ClosedStaticRegister D T.withTorusV)

theorem ClosedStaticRegister.V_eq :
    R.later.split.V = torusConeScale R.later.excl.β₂ R.later.scale.w R.later.err.co.ε₀
      R.later.split.T₀ :=
  R.later.V_eq

theorem ClosedStaticRegister.torPeriods_lower :
    ∀ i, torFibre R.later.excl.β₂ R.later.scale.w ≤ (torRegPeriodsR R).L i := by
  have hβ := R.later.β₂_pos
  have hβ1 : R.later.excl.β₂ < 1 :=
    R.later.β₂_lt.trans_le ((min_le_right _ _).trans (by norm_num))
  have hN : 8 / R.later.excl.β₂ ≤ (torRegSide R.later.excl.β₂ : ℝ) := Nat.le_ceil _
  have h8 : 1 ≤ 8 / R.later.excl.β₂ := by rw [le_div_iff₀ hβ]; linarith
  have hf : torFibre R.later.excl.β₂ R.later.scale.w ≤ 1 :=
    (min_le_left _ _).trans hβ1.le
  have hNle : torFibre R.later.excl.β₂ R.later.scale.w ≤
      (torRegSide R.later.excl.β₂ : ℝ) := hf.trans (h8.trans hN)
  intro i
  fin_cases i
  · simpa [torRegPeriodsR, torusRegularWindowPeriods] using hNle
  · simpa [torRegPeriodsR, torusRegularWindowPeriods] using hNle
  · exact le_of_eq (show torFibre R.later.excl.β₂ R.later.scale.w =
        (torRegPeriodsR R).L 2 from by
      simp only [torRegPeriodsR, torRegPeriodsF_L2_eq, torFibre])

theorem ClosedStaticRegister.torusRegularModel_radialConeWitness (Kf : ℕ) :
    radialConeWitness (torRegModelF R).gX Kf R.later.scale.Λ R.later.scale.w
      (torErr R.later.err.co.ε₀) R.later.err.co.e₀ R.later.split.T₀ R.later.split.V
      (torCone R.later.err.co.ε₀) := by
  have hβ := R.later.β₂_pos
  have hw := R.later.w_pos
  have hε := R.later.ε₀_pos
  have hspec := torusConeScale_spec hβ hw hε R.later.T₀_pos
  rw [← ClosedStaticRegister.V_eq R] at hspec
  refine torusMetric_radialConeWitness (torRegPeriodsR R)
    (D := torDiam R.later.excl.β₂ R.later.scale.w) (torFibre_pos hβ hw)
    (ClosedStaticRegister.torPeriods_lower R) ?_ Kf (torErr_pos hε) (torErr_lt_one _)
    R.later.e₀_pos R.later.e₀_lt_fortieth (torCone_pos hε) (torCone_lt hε)
    R.later.T₀_pos R.later.T₀_le_V ?_
  · refine (torDiam_le (torRegPeriodsR R)).trans_eq ?_
    exact torRegDiam_eq_FXT R.later.β₂_pos R.later.w_pos
  · exact hspec.2

end Register

end DifferentialGeometry.Geometry.Collapse
