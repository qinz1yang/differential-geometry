import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.BlockStepDefs
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialStatePort
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem canonicalRadius_explicit {R q : ℝ} (hR : 0 < R) (hq : 0 < q) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ q ≤ (ρ ^ 2)⁻¹ ∧ min R (Real.sqrt q⁻¹) ≤ ρ := by
  let ρ := min R (Real.sqrt q⁻¹)
  have hρ : 0 < ρ := lt_min hR (Real.sqrt_pos.mpr (inv_pos.mpr hq))
  have hsq : ρ ^ 2 ≤ q⁻¹ := by
    calc
      ρ ^ 2 ≤ (Real.sqrt q⁻¹) ^ 2 :=
        pow_le_pow_left₀ hρ.le (min_le_right _ _) 2
      _ = q⁻¹ := Real.sq_sqrt (inv_pos.mpr hq).le
  refine ⟨ρ, hρ, min_le_left _ _, ?_, le_rfl⟩
  simpa only [inv_inv] using inv_anti₀ (sq_pos_of_pos hρ) hsq

theorem rNext_lower_of_explicit {R q cMax rSupply : ℝ}
    (hsupply : min R (Real.sqrt q⁻¹) ≤ rSupply) :
    min R (min 1 (100 * cMax) / Real.sqrt q) ≤ min rSupply (100 * cMax / Real.sqrt q) := by
  have hs : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  refine le_min ?_ ?_
  · refine le_trans ?_ hsupply
    refine min_le_min le_rfl ?_
    rw [Real.sqrt_inv, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (min_le_left _ _) hs
  · exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) hs)

theorem le_mul_of_min_lower {rad r c q K : ℝ} (hrad : 0 < rad) (hc : 0 < c) (hq : 0 < q)
    (hlower : min rad (c / Real.sqrt q) ≤ r) (hscaled : q * rad ^ 2 ≤ K) :
    rad ≤ max 1 (Real.sqrt K / c) * r := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hcq : 0 < c / Real.sqrt q := div_pos hc hsq
  have hr : 0 < r := (lt_min hrad hcq).trans_le hlower
  rcases le_total rad (c / Real.sqrt q) with h | h
  · rw [min_eq_left h] at hlower
    calc rad ≤ r := hlower
      _ = 1 * r := (one_mul r).symm
      _ ≤ max 1 (Real.sqrt K / c) * r := mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le
  · rw [min_eq_right h] at hlower
    have hroot : Real.sqrt q * rad ≤ Real.sqrt K := by
      have h1 : Real.sqrt (q * rad ^ 2) = Real.sqrt q * rad := by
        rw [Real.sqrt_mul hq.le, Real.sqrt_sq hrad.le]
      rw [← h1]
      exact Real.sqrt_le_sqrt hscaled
    have hrad' : rad ≤ Real.sqrt K / c * (c / Real.sqrt q) := by
      rw [div_mul_div_comm, mul_comm (Real.sqrt K) c, mul_div_mul_left _ _ hc.ne']
      exact (le_div_iff₀ hsq).mpr (by linarith [mul_comm (Real.sqrt q) rad])
    calc rad ≤ Real.sqrt K / c * (c / Real.sqrt q) := hrad'
      _ ≤ Real.sqrt K / c * r :=
        mul_le_mul_of_nonneg_left hlower (div_nonneg (Real.sqrt_nonneg K) hc.le)
      _ ≤ max 1 (Real.sqrt K / c) * r := mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le

variable {pBase : CutoffParameters} {C : ClosedBirthConstants}
  {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem qzero_le_qall {Q : OrientedThreeStage.{u}} {h : Q.Metric} {B : ℝ}
    (K : ClosedBirthPreparedClass pBase C Q h B) : K.Qzero ≤ K.Qall := by
  rw [K.Qall_eq]
  exact le_max_right _ _

theorem scalar_lt_qall {Q : OrientedThreeStage.{u}} {h : Q.Metric} {B : ℝ}
    (K : ClosedBirthPreparedClass pBase C Q h B) (y : Q.Carrier) :
    metricScalarAt h y < K.Qall :=
  (K.zero_bound _ (InitialIdentification.atZero Q h) y).trans_le (qzero_le_qall K)

theorem native_scalar_lt_radius {E B : ℝ} (L : PreparedSpatialState pBase C P g E B)
    (y : L.nativeStage.Carrier) : metricScalarAt L.nativeMetric y < (L.radius ^ 2)⁻¹ :=
  (scalar_lt_qall L.prepared y).trans_le L.threshold_le

theorem restart_scalar_lt_rNext {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ} {j : ℕ}
    {X : BlockState pBase C P g j} {ℓ : BlockLookahead X}
    (hℓ : LookaheadReady Cdist cMax Dstar εReserve X ℓ)
    (y : (X.native.stage (Fin.last X.native.eventCount)).Carrier) :
    metricScalarAt (X.native.initialMetric (Fin.last X.native.eventCount)) y <
      (ℓ.rNext ^ 2)⁻¹ :=
  (scalar_lt_qall ℓ.nextClass y).trans_le hℓ.threshold

theorem qallScaled_of_hlook {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    (T : BlockTower pBase C P g Cdist cMax Dstar εReserve)
    (hlook : ∃ C' : ℝ, ∃ k₀ : ℕ, ∀ j : ℕ, k₀ ≤ j →
      (T.block j).radius ≤ C' * (T.lookahead j).rNext) :
    ∃ K : ℝ, ∃ k₀ : ℕ, ∀ j : ℕ, k₀ ≤ j →
      (T.lookahead j).nextClass.Qall * (T.block j).radius ^ 2 ≤ K := by
  obtain ⟨C', k₀, hC⟩ := hlook
  refine ⟨C' ^ 2, k₀, fun j hj => ?_⟩
  have hready := (T.ready j).lookahead
  have hr : 0 < (T.lookahead j).rNext := hready.rNext_pos
  have hQ : 0 < (T.lookahead j).nextClass.Qall := (T.lookahead j).nextClass.Qall_pos
  have hsq : (T.block j).radius ^ 2 ≤ (C' * (T.lookahead j).rNext) ^ 2 :=
    pow_le_pow_left₀ (T.block j).radius_pos.le (hC j hj) 2
  have hone : (T.lookahead j).nextClass.Qall * (T.lookahead j).rNext ^ 2 ≤ 1 := by
    calc (T.lookahead j).nextClass.Qall * (T.lookahead j).rNext ^ 2
        ≤ ((T.lookahead j).rNext ^ 2)⁻¹ * (T.lookahead j).rNext ^ 2 :=
          mul_le_mul_of_nonneg_right hready.threshold (sq_nonneg _)
      _ = 1 := inv_mul_cancel₀ (pow_pos hr 2).ne'
  calc (T.lookahead j).nextClass.Qall * (T.block j).radius ^ 2
      ≤ (T.lookahead j).nextClass.Qall * (C' * (T.lookahead j).rNext) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hQ.le
    _ = ((T.lookahead j).nextClass.Qall * (T.lookahead j).rNext ^ 2) * C' ^ 2 := by ring
    _ ≤ 1 * C' ^ 2 := mul_le_mul_of_nonneg_right hone (sq_nonneg _)
    _ = C' ^ 2 := one_mul _

theorem restartScalar_of_hlook {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    (T : BlockTower pBase C P g Cdist cMax Dstar εReserve)
    (hlook : ∃ C' : ℝ, ∃ k₀ : ℕ, ∀ j : ℕ, k₀ ≤ j →
      (T.block j).radius ≤ C' * (T.lookahead j).rNext) :
    ∃ K : ℝ, ∃ k₀ : ℕ, ∀ j : ℕ, k₀ ≤ j →
      ∀ y : ((T.block j).native.stage (Fin.last (T.block j).native.eventCount)).Carrier,
        (T.block j).radius ^ 2 * metricScalarAt
          ((T.block j).native.initialMetric (Fin.last (T.block j).native.eventCount)) y < K := by
  obtain ⟨K, k₀, hK⟩ := qallScaled_of_hlook T hlook
  refine ⟨K, k₀, fun j hj y => ?_⟩
  calc (T.block j).radius ^ 2 * metricScalarAt
        ((T.block j).native.initialMetric (Fin.last (T.block j).native.eventCount)) y
      < (T.block j).radius ^ 2 * (T.lookahead j).nextClass.Qall :=
        mul_lt_mul_of_pos_left (scalar_lt_qall (T.lookahead j).nextClass y)
          (pow_pos (T.block j).radius_pos 2)
    _ = (T.lookahead j).nextClass.Qall * (T.block j).radius ^ 2 := mul_comm _ _
    _ ≤ K := hK j hj

theorem hlook_of_qallScaled {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    (T : BlockTower pBase C P g Cdist cMax Dstar εReserve) {c : ℝ} (hc : 0 < c)
    (hlower : ∀ j : ℕ, min (T.block j).radius
      (c / Real.sqrt (T.lookahead j).nextClass.Qall) ≤ (T.lookahead j).rNext)
    (hscaled : ∃ K : ℝ, ∃ k₀ : ℕ, ∀ j : ℕ, k₀ ≤ j →
      (T.lookahead j).nextClass.Qall * (T.block j).radius ^ 2 ≤ K) :
    ∃ C' : ℝ, ∃ k₀ : ℕ, ∀ j : ℕ, k₀ ≤ j →
      (T.block j).radius ≤ C' * (T.lookahead j).rNext := by
  obtain ⟨K, k₀, hK⟩ := hscaled
  exact ⟨max 1 (Real.sqrt K / c), k₀, fun j hj =>
    le_mul_of_min_lower (T.block j).radius_pos hc (T.lookahead j).nextClass.Qall_pos
      (hlower j) (hK j hj)⟩

theorem hlook_iff_qallScaled {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    {T : BlockTower pBase C P g Cdist cMax Dstar εReserve} {c : ℝ} (hc : 0 < c)
    (hlower : ∀ j : ℕ, min (T.block j).radius
      (c / Real.sqrt (T.lookahead j).nextClass.Qall) ≤ (T.lookahead j).rNext) :
    (∃ C' : ℝ, ∃ k₀ : ℕ, ∀ j : ℕ, k₀ ≤ j →
      (T.block j).radius ≤ C' * (T.lookahead j).rNext) ↔
    ∃ K : ℝ, ∃ k₀ : ℕ, ∀ j : ℕ, k₀ ≤ j →
      (T.lookahead j).nextClass.Qall * (T.block j).radius ^ 2 ≤ K :=
  ⟨qallScaled_of_hlook T, hlook_of_qallScaled T hc hlower⟩

theorem seedScale_of_one_le {nr : ℝ → ℝ} (hle : ∀ s : ℝ, 0 ≤ s → nr s ≤ 1)
    {Tn r : ℕ → ℝ} (hT : ∀ n, 2 * r n ^ 2 < Tn n) (hr : ∀ᶠ n in atTop, 1 ≤ r n) :
    ∀ᶠ n in atTop, ∀ v : ℝ, Tn n - r n ^ 2 / 2 ≤ v → v ≤ Tn n → nr v ≤ r n := by
  filter_upwards [hr] with n hn
  intro v hv _
  have hv0 : 0 ≤ v := by nlinarith [hT n, sq_nonneg (r n)]
  exact (hle v hv0).trans hn

end DifferentialGeometry.RicciFlow.LongTime
