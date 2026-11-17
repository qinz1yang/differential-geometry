module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Metric.FlatTorus.BallVolume
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusRegularChartFamily
public import DifferentialGeometry.Geometry.Collapse.VolumeScaleWindow
public import DifferentialGeometry.Geometry.Collapse.SmallVolumeScaleRegister

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function _root_.Metric
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

theorem torWindowOne_of_numbers (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {w w' : ℝ} (hw : 0 < w)
    (hwc : w < 4 * Real.pi / 3) (hw' : 0 < w') (hw'1 : w' < 729 / 1000)
    (hw'f : w' < Λ.L 2) (hN0 : 1 ≤ Λ.L 0) (hN1 : 1 ≤ Λ.L 1) (hvol : 4 * Λ.L 2 ≤ w)
    (p : DifferentialGeometry.FlatTorus.Tor Λ) :
    firstVolumeScale (DifferentialGeometry.FlatTorus.torMetric Λ) p w / 2 < 1 ∧
      1 < 2 * firstVolumeScale (DifferentialGeometry.FlatTorus.torMetric Λ) p w' := by
  have hw'c : w' < 4 * Real.pi / 3 := by
    have := Real.pi_gt_three
    linarith
  obtain ⟨x, rfl⟩ := DifferentialGeometry.FlatTorus.torPi_surjective Λ p
  have hf := Λ.pos 2
  refine (firstVolumeScale_window_one_iff (g := DifferentialGeometry.FlatTorus.torMetric Λ) (p := DifferentialGeometry.FlatTorus.torPi Λ x)
    finrank_euclideanSpace_fin hw hwc hw' hw'c).mpr ⟨⟨1, one_pos, by norm_num, ?_⟩, ?_⟩
  · have h := DifferentialGeometry.FlatTorus.ballVolume_torMetric_toReal_le_slab Λ (DifferentialGeometry.FlatTorus.torPi Λ x) one_pos
    nlinarith
  · intro r hr hr2
    by_cases hrf : r ≤ Λ.L 2
    · have h := DifferentialGeometry.FlatTorus.ballVolume_torMetric_ge Λ x hr hr le_rfl (by linarith) (by linarith)
        (by linarith)
      have hr3 : 0 < r ^ 3 := by positivity
      nlinarith
    · have hrf' : Λ.L 2 ≤ r := (not_le.mp hrf).le
      have h := DifferentialGeometry.FlatTorus.ballVolume_torMetric_ge Λ x hr hf hrf' (by linarith) (by linarith)
        (by linarith)
      have hr2' : 0 < r ^ 2 := by positivity
      have h1 : w' * r ≤ w' * (1 / 2) := mul_le_mul_of_nonneg_left hr2 hw'.le
      have h2 : w' * r < 729 / 1000 * Λ.L 2 := by linarith
      calc w' * r ^ 3 = (w' * r) * r ^ 2 := by ring
        _ < 729 / 1000 * Λ.L 2 * r ^ 2 := mul_lt_mul_of_pos_right h2 hr2'
        _ ≤ _ := h

theorem torWindow_right_fibre (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {w' : ℝ} (hw' : 0 < w')
    (hw'c : w' < 4 * Real.pi / 3) (p : DifferentialGeometry.FlatTorus.Tor Λ)
    (hwin : 1 < 2 * firstVolumeScale (DifferentialGeometry.FlatTorus.torMetric Λ) p w') : w' / 8 < Λ.L 2 := by
  have h1 := (lt_firstVolumeScale_iff (g := DifferentialGeometry.FlatTorus.torMetric Λ) (p := p) (c := 1 / 2)
    finrank_euclideanSpace_fin hw' hw'c).mp (by linarith) (1 / 2) (by norm_num) le_rfl
  have h2 := DifferentialGeometry.FlatTorus.ballVolume_torMetric_toReal_le_slab Λ p (r := 1 / 2) (by norm_num)
  nlinarith

theorem torWindow_left_fails (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {w : ℝ} (hw : 0 < w)
    (hwc : w < 4 * Real.pi / 3) (hw7 : w ≤ 7 / 10) (hN0 : 2 ≤ Λ.L 0) (hN1 : 2 ≤ Λ.L 1)
    (hf : 11 / 4 * w ≤ Λ.L 2) (p : DifferentialGeometry.FlatTorus.Tor Λ) :
    ¬ (firstVolumeScale (DifferentialGeometry.FlatTorus.torMetric Λ) p w / 2 < 1) := by
  obtain ⟨x, rfl⟩ := DifferentialGeometry.FlatTorus.torPi_surjective Λ p
  have hf0 := Λ.pos 2
  have hlt := (lt_firstVolumeScale_iff (g := DifferentialGeometry.FlatTorus.torMetric Λ) (p := DifferentialGeometry.FlatTorus.torPi Λ x)
    (c := 2) finrank_euclideanSpace_fin hw hwc).mpr ?_
  · intro h
    linarith
  · intro r hr hr2
    by_cases hrf : r ≤ Λ.L 2
    · have h := DifferentialGeometry.FlatTorus.ballVolume_torMetric_ge Λ x hr hr le_rfl (by linarith) (by linarith)
        (by linarith)
      have hr3 : 0 < r ^ 3 := by positivity
      nlinarith
    · have hrf' : Λ.L 2 ≤ r := (not_le.mp hrf).le
      have h := DifferentialGeometry.FlatTorus.ballVolume_torMetric_ge Λ x hr hf0 hrf' (by linarith) (by linarith)
        (by linarith)
      have hr2' : 0 < r ^ 2 := by positivity
      have h1 : w * r ≤ w * 2 := mul_le_mul_of_nonneg_left hr2 hw.le
      have h2 : w * r < 729 / 1000 * Λ.L 2 := by linarith
      calc w * r ^ 3 = (w * r) * r ^ 2 := by ring
        _ < 729 / 1000 * Λ.L 2 * r ^ 2 := mul_lt_mul_of_pos_right h2 hr2'
        _ ≤ _ := h

section Register

variable {D : ClosedEarlyData} {T : ClosedStaticThresholds D} {st : ClosedStage D}
  (L : ClosedStaticChoices D T st)

def torusRegularWindowPeriods (β₂ w : ℝ) (hβ₂ : 0 < β₂) (hw : 0 < w) : DifferentialGeometry.FlatTorus.LatticePeriods where
  L := ![(torRegSide β₂ : ℝ), (torRegSide β₂ : ℝ), min β₂ (w / 4)]
  pos := by
    have hN : (0 : ℝ) < torRegSide β₂ := Nat.cast_pos.mpr (torRegSide_pos hβ₂)
    intro i
    fin_cases i
    · exact hN
    · exact hN
    · exact lt_min hβ₂ (by positivity)

section Periods

variable {β₂ w : ℝ} (hβ₂ : 0 < β₂) (hw : 0 < w)

theorem torRegPeriodsF :
    (torusRegularWindowPeriods β₂ w hβ₂ hw).L 0 = (torRegSide β₂ : ℝ) * 1 := by
  simp [torusRegularWindowPeriods]

theorem torus_window_periods_second_axis_eq_side_length :
    (torusRegularWindowPeriods β₂ w hβ₂ hw).L 1 = (torRegSide β₂ : ℝ) * 1 := by
  simp [torusRegularWindowPeriods]

theorem torus_window_periods_third_axis_le_beta_two : (torusRegularWindowPeriods β₂ w hβ₂ hw).L 2 ≤ 1 * β₂ := by
  simp [torusRegularWindowPeriods]

theorem torRegPeriodsF_L2_eq :
    (torusRegularWindowPeriods β₂ w hβ₂ hw).L 2 = min β₂ (w / 4) := by
  simp [torusRegularWindowPeriods]

theorem torRegPeriodsF_plane :
    8 * 1 / β₂ ≤ FlatTorus.planePeriod (torusRegularWindowPeriods β₂ w hβ₂ hw) := by
  simp only [FlatTorus.planePeriod, torusRegularWindowPeriods, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, min_self, mul_one]
  exact Nat.le_ceil _

end Periods

theorem ClosedStaticChoices.torWindowF (p : DifferentialGeometry.FlatTorus.Tor (torusRegularWindowPeriods L.excl.β₂ L.scale.w
    L.β₂_pos L.w_pos)) :
    firstVolumeScale (DifferentialGeometry.FlatTorus.torMetric (torusRegularWindowPeriods L.excl.β₂ L.scale.w L.β₂_pos L.w_pos))
        p L.scale.w / 2 < 1 ∧
      1 < 2 * firstVolumeScale
        (DifferentialGeometry.FlatTorus.torMetric (torusRegularWindowPeriods L.excl.β₂ L.scale.w L.β₂_pos L.w_pos)) p
        (closedWPrime L.scale) := by
  have hβ := L.β₂_pos
  have hβ1 : L.excl.β₂ < 1 := L.β₂_lt.trans_le ((min_le_right _ _).trans (by norm_num))
  have hw := L.w_pos
  have hwp := closedWPrime_pos L.scale L.Λ_pos hw
  have hsharp := L.wPrime_lt_w_beta2_cube
  have hcube := L.wPrime_lt_beta2_cube
  have hb3 : L.excl.β₂ ^ 3 < 1 := pow_lt_one₀ hβ.le hβ1 (by norm_num)
  have hf1 : closedWPrime L.scale < L.excl.β₂ := by
    have : L.excl.β₂ ^ 3 ≤ L.excl.β₂ := by nlinarith [sq_nonneg L.excl.β₂, mul_pos hβ hβ]
    have h36 : L.excl.β₂ ^ 3 / 10 ^ 36 ≤ L.excl.β₂ ^ 3 := by
      have : 0 ≤ L.excl.β₂ ^ 3 := by positivity
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hf2 : closedWPrime L.scale < L.scale.w / 4 := by
    have h1 : L.scale.w * L.excl.β₂ ^ 3 / 10 ^ 36 ≤ L.scale.w / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hw (show 0 < L.excl.β₂ ^ 3 by positivity)]
    linarith
  have hN : (1 : ℝ) ≤ (torRegSide L.excl.β₂ : ℝ) := by
    have h8 : 8 / L.excl.β₂ ≤ (torRegSide L.excl.β₂ : ℝ) := Nat.le_ceil _
    have : 1 ≤ 8 / L.excl.β₂ := by
      rw [le_div_iff₀ hβ]; linarith
    linarith
  refine torWindowOne_of_numbers _ hw L.w_lt_unitBall hwp ?_ ?_ ?_ ?_ ?_ p
  · linarith
  · rw [torRegPeriodsF_L2_eq]
    exact lt_min hf1 hf2
  · rw [torRegPeriodsF]; linarith
  · rw [torus_window_periods_second_axis_eq_side_length]; linarith
  · rw [torRegPeriodsF_L2_eq]
    have := min_le_right L.excl.β₂ (L.scale.w / 4)
    linarith

theorem ClosedStaticChoices.torWindowOld_holds (hw4 : 4 * L.excl.β₂ ≤ L.scale.w)
    (p : DifferentialGeometry.FlatTorus.Tor (torusRegularPeriods L.excl.β₂ L.β₂_pos)) :
    firstVolumeScale (DifferentialGeometry.FlatTorus.torMetric (torusRegularPeriods L.excl.β₂ L.β₂_pos)) p L.scale.w / 2
        < 1 ∧
      1 < 2 * firstVolumeScale (DifferentialGeometry.FlatTorus.torMetric (torusRegularPeriods L.excl.β₂ L.β₂_pos)) p
        (closedWPrime L.scale) := by
  have hβ := L.β₂_pos
  have hβ1 : L.excl.β₂ < 1 := L.β₂_lt.trans_le ((min_le_right _ _).trans (by norm_num))
  have hw := L.w_pos
  have hwp := closedWPrime_pos L.scale L.Λ_pos hw
  have hcube := L.wPrime_lt_beta2_cube
  have hb3 : L.excl.β₂ ^ 3 < 1 := pow_lt_one₀ hβ.le hβ1 (by norm_num)
  have hf1 : closedWPrime L.scale < L.excl.β₂ := by
    have : L.excl.β₂ ^ 3 ≤ L.excl.β₂ := by nlinarith [sq_nonneg L.excl.β₂, mul_pos hβ hβ]
    have h36 : L.excl.β₂ ^ 3 / 10 ^ 36 ≤ L.excl.β₂ ^ 3 := by
      have : 0 ≤ L.excl.β₂ ^ 3 := by positivity
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hN : (1 : ℝ) ≤ (torRegSide L.excl.β₂ : ℝ) := by
    have h8 : 8 / L.excl.β₂ ≤ (torRegSide L.excl.β₂ : ℝ) := Nat.le_ceil _
    have : 1 ≤ 8 / L.excl.β₂ := by
      rw [le_div_iff₀ hβ]; linarith
    linarith
  refine torWindowOne_of_numbers _ hw L.w_lt_unitBall hwp ?_ ?_ ?_ ?_ ?_ p
  · linarith
  · simpa [torusRegularPeriods] using hf1
  · simpa [torusRegularPeriods] using hN
  · simpa [torusRegularPeriods] using hN
  · simpa [torusRegularPeriods] using hw4

theorem ClosedStaticChoices.torWindowOld_fails (hw3 : L.scale.w ≤ 3 / 10 * L.excl.β₂)
    (p : DifferentialGeometry.FlatTorus.Tor (torusRegularPeriods L.excl.β₂ L.β₂_pos)) :
    ¬ (firstVolumeScale (DifferentialGeometry.FlatTorus.torMetric (torusRegularPeriods L.excl.β₂ L.β₂_pos)) p L.scale.w / 2
        < 1) := by
  have hβ := L.β₂_pos
  have hβ6 : L.excl.β₂ < 1 / 10 ^ 6 := L.β₂_lt.trans_le (min_le_right _ _)
  have hN : (2 : ℝ) ≤ (torRegSide L.excl.β₂ : ℝ) := by
    have h8 : 8 / L.excl.β₂ ≤ (torRegSide L.excl.β₂ : ℝ) := Nat.le_ceil _
    have : 2 ≤ 8 / L.excl.β₂ := by
      rw [le_div_iff₀ hβ]
      linarith only [hβ6]
    exact this.trans h8
  refine torWindow_left_fails _ L.w_pos L.w_lt_unitBall
    (by linarith only [hw3, hβ6]) ?_ ?_ ?_ p
  · change (2 : ℝ) ≤ (torRegSide L.excl.β₂ : ℝ)
    exact hN
  · change (2 : ℝ) ≤ (torRegSide L.excl.β₂ : ℝ)
    exact hN
  · simp only [torusRegularPeriods, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith only [hw3, hβ]

end Register

section Packets

variable {D : ClosedEarlyData} {T : ClosedStaticThresholds D} (R : ClosedStaticRegister D T)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC D))
  (hlc : T.threeSplittingExclusionBound ≤ threeSplittingExclusionThreshold.{0, 0})

abbrev torRegPeriodsR : DifferentialGeometry.FlatTorus.LatticePeriods :=
  torusRegularWindowPeriods R.later.excl.β₂ R.later.scale.w R.later.β₂_pos R.later.w_pos

abbrev torRegTorusF : Type :=
  DifferentialGeometry.FlatTorus.Tor (torRegPeriodsR R)

def torusRegularWindowChartFamily (Kf : ℕ) (δ εr Λz : ℝ) :
    LocalChartFamilyWithZeroCurvatureAndEdgeSections (torRegTorusF R)
      (DifferentialGeometry.FlatTorus.torMetric (torRegPeriodsR R))
      (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist (torRegPeriodsR R))
      (fun _ => (1 : ℝ)) (fun _ => one_pos) R.later.scale.Λ R.β R.later.excl.Δ
      R.later.err.co.qs Kf R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc
      R.later.circle.βc R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr
      R.later.err.co.e₀ R.later.split.T₀ R.later.split.V R.later.err.co.ve R.later.err.co.ζ
      Λz :=
  torusLocalChartFamily (torRegPeriodsR R) (R := 1) one_pos
    (R.torus_numbers hT hlc).1 (R.torus_numbers hT hlc).2.1
    (by rw [R.β_two]; exact torus_window_periods_third_axis_le_beta_two R.later.β₂_pos R.later.w_pos)
    (by rw [R.β_two]; exact torRegPeriodsF_plane R.later.β₂_pos R.later.w_pos)
    (torRegSide R.later.excl.β₂) (torRegPeriodsF R.later.β₂_pos R.later.w_pos)
    (torus_window_periods_second_axis_eq_side_length R.later.β₂_pos R.later.w_pos) (R.torus_numbers hT hlc).2.2.1
    (R.torus_numbers hT hlc).2.2.2.1 (R.torus_numbers hT hlc).2.2.2.2.1
    (R.torus_numbers hT hlc).2.2.2.2.2.1 (R.torus_numbers hT hlc).2.2.2.2.2.2

include hT hlc in
theorem torusRegularWindow_volumeScale_and_nonempty_chartFamily (Kf : ℕ) (δ εr Λz : ℝ) :
    (∀ p : torRegTorusF R,
      firstVolumeScale (DifferentialGeometry.FlatTorus.torMetric (torRegPeriodsR R)) p R.later.scale.w / 2 < 1 ∧
        1 < 2 * firstVolumeScale (DifferentialGeometry.FlatTorus.torMetric (torRegPeriodsR R)) p
          (closedWPrime R.later.scale)) ∧
      Nonempty (LocalChartFamilyWithZeroCurvatureAndEdgeSections (torRegTorusF R)
        (DifferentialGeometry.FlatTorus.torMetric (torRegPeriodsR R))
        (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist (torRegPeriodsR R))
        (fun _ => (1 : ℝ)) (fun _ => one_pos) R.later.scale.Λ R.β R.later.excl.Δ
        R.later.err.co.qs Kf R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
        R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc
        R.later.circle.βc R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr
        R.later.err.co.e₀ R.later.split.T₀ R.later.split.V R.later.err.co.ve R.later.err.co.ζ
        Λz) :=
  ⟨fun p => R.later.torWindowF p, ⟨torusRegularWindowChartFamily R hT hlc Kf δ εr Λz⟩⟩

end Packets

theorem exists_register_torWindowOld_fails (D : ClosedEarlyData) (T : ClosedStaticThresholds D) :
    ∃ R : ClosedStaticRegister D T, ∀ p : DifferentialGeometry.FlatTorus.Tor (torusRegularPeriods R.later.excl.β₂ R.later.β₂_pos),
      ¬ (firstVolumeScale (DifferentialGeometry.FlatTorus.torMetric (torusRegularPeriods R.later.excl.β₂ R.later.β₂_pos)) p
        R.later.scale.w / 2 < 1) := by
  obtain ⟨st⟩ := exists_closedStage D
  obtain ⟨la, hla⟩ := exists_closedLater_smallW D T st
  exact ⟨⟨st, la⟩, fun p => la.torWindowOld_fails hla p⟩

end DifferentialGeometry.Geometry.Collapse
