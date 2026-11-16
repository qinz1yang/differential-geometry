module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Collapse.TorusModel.TorusChartFamily
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterComplete

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function _root_.Metric Bundle DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

def ClosedStaticThresholds.withTorusCap {D : ClosedEarlyData} (U : ClosedStaticThresholds D) :
    ClosedStaticThresholds D :=
  { U with
    threeSplittingExclusionBound := min U.threeSplittingExclusionBound threeSplittingExclusionThreshold.{0, 0}
    threeSplittingExclusionBound_pos := lt_min U.threeSplittingExclusionBound_pos threeSplittingExclusionThreshold_pos }

theorem ClosedStaticThresholds.withTorusCap_below {D : ClosedEarlyData}
    (U : ClosedStaticThresholds D) : ClosedStrategyBelow U.withTorusCap U where
  threshold_le_threeSplittingExclusionThreshold := min_le_left _ _
  circleUp_le := fun _ _ _ _ _ => le_rfl
  β₂Up_le := fun _ _ _ => le_rfl
  ΔLow_ge := fun _ _ _ _ => le_rfl
  errorsUp_le := fun _ _ _ => le_rfl
  sectionUp_le := fun _ _ _ _ => le_rfl
  coarseBorderScale_le := fun _ _ _ _ _ => le_rfl
  endpointUp_le := fun _ _ _ _ _ _ => le_rfl
  σcolUp_le := fun _ _ _ _ _ _ _ => le_rfl
  scaleUp_le := fun _ _ _ _ => le_rfl
  wUp_le := fun _ _ _ _ _ => le_rfl
  splitUp_le := fun _ _ _ _ _ => le_rfl
  β₁Up_le := fun _ _ _ _ _ _ => le_rfl
  T₀Low_ge := fun _ _ _ _ _ _ _ => le_rfl
  LmaxLow_ge := fun _ _ _ _ _ _ => le_rfl
  tailLow_ge := fun _ _ _ _ _ _ _ => le_rfl

theorem ClosedStaticThresholds.withTorusCap_threeSplittingExclusionBound_le {D : ClosedEarlyData}
    (U : ClosedStaticThresholds D) :
    U.withTorusCap.threeSplittingExclusionBound ≤ threeSplittingExclusionThreshold.{0, 0} :=
  min_le_right _ _

theorem ClosedStaticRegister.torus_numbers {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
    (R : ClosedStaticRegister D T) (hT : ClosedStrategyBelow T (closedStrategyCompleteC D))
    (hlc : T.threeSplittingExclusionBound ≤ threeSplittingExclusionThreshold.{0, 0}) :
    0 < R.β 2 ∧ R.β 2 ≤ 1 / 10 ^ 7 ∧ R.β 3 ≤ 3 / 20 ∧ 0 < R.later.circle.γ ∧
      R.later.split.b ≤ 1 / 6 ∧ R.later.err.s ≤ 1 / 7 ∧
      R.later.split.b + R.later.err.s ≤ 1 / 100 := by
  obtain ⟨hγ, -, -, hβ2⟩ := R.gram_request_of_below hT.complete_caps.2.2.1
  have hb := R.later.b_lt_audit
  have hs := R.later.s_lt_b'
  have hb' := R.later.b'_lt_hundred_millionth
  have h3 : R.later.excl.β₃ < 1 / 10 :=
    (R.later.β₃_lt.trans_le hlc).trans threeSplittingExclusionThreshold_lt
  have h2 := R.later.β₂_pos
  rw [R.β_two] at hβ2
  rw [R.β_two, R.β_three]
  refine ⟨h2, hβ2, by linarith, hγ, by linarith, by linarith, by linarith⟩

def torRegSide (β₂ : ℝ) : ℕ := ⌈8 / β₂⌉₊

theorem torRegSide_pos {β₂ : ℝ} (hβ₂ : 0 < β₂) : 0 < torRegSide β₂ :=
  Nat.ceil_pos.mpr (by positivity)

def torusRegularPeriods (β₂ : ℝ) (hβ₂ : 0 < β₂) : DifferentialGeometry.FlatTorus.LatticePeriods where
  L := ![(torRegSide β₂ : ℝ), (torRegSide β₂ : ℝ), β₂]
  pos := by
    have hN : (0 : ℝ) < torRegSide β₂ := Nat.cast_pos.mpr (torRegSide_pos hβ₂)
    intro i
    fin_cases i
    · exact hN
    · exact hN
    · exact hβ₂

section Periods

variable {β₂ : ℝ} (hβ₂ : 0 < β₂)

theorem torRegPeriods :
    (torusRegularPeriods β₂ hβ₂).L 0 = (torRegSide β₂ : ℝ) * 1 := by
  simp [torusRegularPeriods]

theorem torus_regular_periods_second_axis_eq_side_length :
    (torusRegularPeriods β₂ hβ₂).L 1 = (torRegSide β₂ : ℝ) * 1 := by
  simp [torusRegularPeriods]

theorem torus_regular_periods_third_axis_le_beta_two : (torusRegularPeriods β₂ hβ₂).L 2 ≤ 1 * β₂ := by
  simp [torusRegularPeriods]

theorem torRegPeriods_plane : 8 * 1 / β₂ ≤ FlatTorus.planePeriod (torusRegularPeriods β₂ hβ₂) := by
  simp only [FlatTorus.planePeriod, torusRegularPeriods, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_zero, min_self, mul_one]
  exact Nat.le_ceil _

end Periods

section Packet

variable {D : ClosedEarlyData} {T : ClosedStaticThresholds D} (R : ClosedStaticRegister D T)
  (hT : ClosedStrategyBelow T (closedStrategyCompleteC D))
  (hlc : T.threeSplittingExclusionBound ≤ threeSplittingExclusionThreshold.{0, 0})

abbrev torRegTorus : Type := DifferentialGeometry.FlatTorus.Tor (torusRegularPeriods R.later.excl.β₂ R.later.β₂_pos)

def torusRegularChartFamily (Kf : ℕ) (δ εr Λz : ℝ) :
    LocalChartFamilyWithZeroCurvatureAndEdgeSections (torRegTorus R)
      (DifferentialGeometry.FlatTorus.torMetric (torusRegularPeriods R.later.excl.β₂ R.later.β₂_pos))
      (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist (torusRegularPeriods R.later.excl.β₂ R.later.β₂_pos))
      (fun _ => (1 : ℝ)) (fun _ => one_pos) R.later.scale.Λ R.β R.later.excl.Δ
      R.later.err.co.qs Kf R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc
      R.later.circle.βc R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr
      R.later.err.co.e₀ R.later.split.T₀ R.later.split.V R.later.err.co.ve R.later.err.co.ζ
      Λz :=
  torusLocalChartFamily (torusRegularPeriods R.later.excl.β₂ R.later.β₂_pos) (R := 1) one_pos
    (R.torus_numbers hT hlc).1 (R.torus_numbers hT hlc).2.1
    (by rw [R.β_two]; exact torus_regular_periods_third_axis_le_beta_two R.later.β₂_pos)
    (by rw [R.β_two]; exact torRegPeriods_plane R.later.β₂_pos)
    (torRegSide R.later.excl.β₂) (torRegPeriods R.later.β₂_pos)
    (torus_regular_periods_second_axis_eq_side_length R.later.β₂_pos) (R.torus_numbers hT hlc).2.2.1
    (R.torus_numbers hT hlc).2.2.2.1 (R.torus_numbers hT hlc).2.2.2.2.1
    (R.torus_numbers hT hlc).2.2.2.2.2.1 (R.torus_numbers hT hlc).2.2.2.2.2.2

def torusRegularChartFamilyWithZeroSublevelTypes (Kf : ℕ) (δ εr Λz : ℝ)
    (oM : ManifoldOrientation 𝓘(ℝ, E3) (torRegTorus R) 3) :
    LocalChartFamilyWithZeroSublevelTypes (torRegTorus R)
      (DifferentialGeometry.FlatTorus.torMetric (torusRegularPeriods R.later.excl.β₂ R.later.β₂_pos))
      (DifferentialGeometry.FlatTorus.torusMetricSpace_riemannianEDist_eq_dist (torusRegularPeriods R.later.excl.β₂ R.later.β₂_pos))
      (fun _ => (1 : ℝ)) (fun _ => one_pos) R.later.scale.Λ R.β R.later.excl.Δ
      R.later.err.co.qs Kf R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc
      R.later.circle.βc R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr
      R.later.err.co.e₀ R.later.split.T₀ R.later.split.V R.later.err.co.ve R.later.err.co.ζ
      Λz oM where
  toLocalChartFamilyWithZeroCurvatureAndEdgeSections := torusRegularChartFamily R hT hlc Kf δ εr Λz
  weak_edge_density := fun p hp => absurd hp
    (torNotMemStratum (torusRegularPeriods R.later.excl.β₂ R.later.β₂_pos) one_pos
      (R.torus_numbers hT hlc).1 (R.torus_numbers hT hlc).2.1
      (by rw [R.β_two]; exact torus_regular_periods_third_axis_le_beta_two R.later.β₂_pos)
      (by rw [R.β_two]; exact torRegPeriods_plane R.later.β₂_pos)
      (R.torus_numbers hT hlc).2.2.1 (by decide) p)
  zero_sublevel_types := fun c hc => absurd hc (notMem_empty c)

theorem torusRegularChartFamilyWithZeroSublevelTypes_to_local_chart_family {Kf : ℕ} {δ εr Λz : ℝ}
    (oM : ManifoldOrientation 𝓘(ℝ, E3) (torRegTorus R) 3) :
    (torusRegularChartFamilyWithZeroSublevelTypes R hT hlc Kf δ εr Λz oM).toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections =
      torusRegularChartFamily R hT hlc Kf δ εr Λz :=
  rfl

def torRegOrigin : torRegTorus R :=
  DifferentialGeometry.FlatTorus.torPi (torusRegularPeriods R.later.excl.β₂ R.later.β₂_pos) (FlatTorus.torNode 1 0 0)

variable {Kf : ℕ} {δ εr Λz : ℝ}

theorem torusRegularChartFamily_origin_mem_circle :
    torRegOrigin R ∈ (torusRegularChartFamily R hT hlc Kf δ εr Λz).circle.centres := by
  have hN : (0 : ℤ) < (torRegSide R.later.excl.β₂ : ℤ) :=
    Int.natCast_pos.mpr (torRegSide_pos R.later.β₂_pos)
  exact ⟨(0, 0), ⟨⟨le_rfl, hN⟩, ⟨le_rfl, hN⟩⟩, by simp [torRegOrigin]⟩

theorem torusRegularChartFamily_origin_coord :
    cgpCircleCoord (torusRegularChartFamily R hT hlc Kf δ εr Λz).toLocalChartFamily
      (torRegOrigin R) (torusRegularChartFamily_origin_mem_circle R hT hlc) (torRegOrigin R) = 0 := by
  change torEta _ 1 _ _ = 0
  exact torEta_center _ _ _

end Packet

end DifferentialGeometry.Geometry.Collapse
