module

public import Mathlib.Order.Filter.AtTopBot.Field
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PreparedEarlyScalarBound

public section

section

set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem seed_bad_times_tendsto_atTop
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {pBase : CutoffParameters} {C : ClosedBirthConstants}
    (S : History.PreparedSpatialChain pBase C P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (hTower : F.tower = S.tower) (A : ℝ) (hA : 0 < A)
    (idx : ℕ → ℕ)
    (t : ∀ i, Icc (0 : ℝ) (F.tower.history (idx i)).horizon)
    (p x : ∀ i, ((F.tower.history (idx i)).toHistory.stageAt (t i)).Carrier)
    (r : ℕ → ℝ)
    (hsmall : ∀ i, hasSmallParabolicCurvature (F.tower.history (idx i)).toHistory
      (t i) (p i) (r i))
    (hx : ∀ i, x i ∈ riemannianBallOf
      ((F.tower.history (idx i)).toHistory.stageMetric
        ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) (p i) (A * r i))
    (hscale : ∀ i, r i ≤ Real.sqrt (t i : ℝ) / ((i : ℝ) + 1))
    (hbad : Tendsto (fun i =>
      let H := (F.tower.history (idx i)).toHistory
      metricScalarAt (H.stageMetric (H.activeStage (t i)) (t i)) (x i) * (r i) ^ 2)
      atTop atTop) :
    Tendsto (fun i => (t i : ℝ)) atTop atTop := by
  have hinv : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  apply tendsto_atTop.mpr
  intro B
  let N : ℕ := max 1 ⌈B⌉₊
  have hN : 1 ≤ N := le_max_left _ _
  have hBN : B ≤ (N : ℝ) := (Nat.le_ceil B).trans (by
    exact_mod_cast (le_max_right (1 : ℕ) ⌈B⌉₊))
  obtain ⟨rbar, K, hrbar, _hK, hearly⟩ := exists_prepared_early_scalar_bound
    S F hTower N hN A hA
  have hfrac : ∀ᶠ i : ℕ in atTop, 1 / ((i : ℝ) + 1) < rbar :=
    hinv.eventually (Iio_mem_nhds hrbar)
  filter_upwards [hfrac, hbad.eventually_gt_atTop K] with i hi hRi
  by_contra hnot
  have htiB : (t i : ℝ) ≤ B := (lt_of_not_ge hnot).le
  have hri : r i ≤ rbar * Real.sqrt (t i : ℝ) := calc
    r i ≤ Real.sqrt (t i : ℝ) / ((i : ℝ) + 1) := hscale i
    _ = (1 / ((i : ℝ) + 1)) * Real.sqrt (t i : ℝ) := by ring
    _ ≤ rbar * Real.sqrt (t i : ℝ) :=
      mul_le_mul_of_nonneg_right hi.le (Real.sqrt_nonneg _)
  have hbound := hearly (idx i) (t i) (p i) (r i) (htiB.trans hBN) hri
    (hsmall i) (x i) (hx i)
  have hr : 0 < r i := (hsmall i).1
  have hmul := mul_le_mul_of_nonneg_right hbound (sq_nonneg (r i))
  rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne'), mul_one] at hmul
  exact (not_lt_of_ge hmul) hRi

end DifferentialGeometry.RicciFlow.LongTime
end
end

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_scalar_bad_sequence_of_not_larger_ball
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {delta : ℝ → ℝ} {alpha : ℝ → ℝ → ℝ} {A : ℝ}
    (hnot : ¬ LargerBallScalarAt F delta alpha A) :
    ∃ (idx : ℕ → ℕ)
      (t : ∀ i, Icc (0 : ℝ) (F.tower.history (idx i)).horizon)
      (p x : ∀ i, ((F.tower.history (idx i)).toHistory.stageAt (t i)).Carrier)
      (r : ℕ → ℝ),
      let R := fun i => metricScalarAt
        ((F.tower.history (idx i)).toHistory.stageMetric
          ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) (x i)
      (∀ i, 0 < r i) ∧ (∀ i, 0 < (t i : ℝ)) ∧
      (∀ i, 2 * r i ^ 2 < (t i : ℝ)) ∧
      (∀ i, ∀ s ∈ Icc ((t i : ℝ) / 2) (t i), delta s < alpha A s) ∧
      (∀ i, hasSmallParabolicCurvature (F.tower.history (idx i)).toHistory
        (t i) (p i) (r i)) ∧
      (∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume
        ((F.tower.history (idx i)).toHistory.stageMetric
          ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) (p i) (r i)) ∧
      (∀ i, r i ≤ Real.sqrt (t i : ℝ) / ((i : ℝ) + 1)) ∧
      (∀ i, x i ∈ riemannianBallOf
        ((F.tower.history (idx i)).toHistory.stageMetric
          ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) (p i) (A * r i)) ∧
      (∀ i : ℕ, (i : ℝ) + 1 < R i * r i ^ 2) ∧
      Tendsto (fun i => r i / Real.sqrt (t i : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun i => R i * r i ^ 2) atTop atTop := by
  classical
  have hcounter (i : ℕ) :
      ∃ (n : ℕ) (t : Icc (0 : ℝ) (F.tower.history n).horizon)
        (p : ((F.tower.history n).toHistory.stageAt t).Carrier) (r : ℝ)
        (x : ((F.tower.history n).toHistory.stageAt t).Carrier),
        2 * r ^ 2 < (t : ℝ) ∧
        (∀ s ∈ Icc ((t : ℝ) / 2) t, delta s < alpha A s) ∧
        hasSmallParabolicCurvature (F.tower.history n).toHistory t p r ∧
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume
          ((F.tower.history n).toHistory.stageMetric
            ((F.tower.history n).toHistory.activeStage t) t) p r ∧
        r ≤ Real.sqrt (t : ℝ) / ((i : ℝ) + 1) ∧
        x ∈ riemannianBallOf ((F.tower.history n).toHistory.stageMetric
          ((F.tower.history n).toHistory.activeStage t) t) p (A * r) ∧
        (i : ℝ) + 1 < metricScalarAt ((F.tower.history n).toHistory.stageMetric
          ((F.tower.history n).toHistory.activeStage t) t) x * r ^ 2 := by
    by_contra hcounter
    apply hnot
    refine ⟨1 / ((i : ℝ) + 1), (i : ℝ) + 1, by positivity, by positivity, ?_⟩
    intro n H t p r htime hacc hsmall hvol hscale x hx
    by_contra hbound
    have hhigh := mul_lt_mul_of_pos_right (lt_of_not_ge hbound)
      (sq_pos_of_pos hsmall.1)
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hsmall.1.ne'), mul_one] at hhigh
    apply hcounter
    refine ⟨n, t, p, r, x, htime, hacc, hsmall, hvol, ?_, hx, hhigh⟩
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hscale
  choose idx t p r x htime hacc hsmall hvol hscale hx hbad using hcounter
  let R := fun i => metricScalarAt
    ((F.tower.history (idx i)).toHistory.stageMetric
      ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) (x i)
  have hr (i : ℕ) : 0 < r i := (hsmall i).1
  have ht (i : ℕ) : 0 < (t i : ℝ) :=
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg (r i))).trans_lt (htime i)
  have hnat : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnat
  have hratio : Tendsto (fun i => r i / Real.sqrt (t i : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero (fun i => div_nonneg (hr i).le (Real.sqrt_nonneg _)) ?_ hinv
    intro i
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (ht i))).mpr
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hscale i
  have hescape : Tendsto (fun i => R i * r i ^ 2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    filter_upwards [hnat.eventually_ge_atTop B] with i hi
    exact hi.trans (hbad i).le
  exact ⟨idx, t, p, x, r, hr, ht, htime, hacc, hsmall, hvol, hscale,
    hx, hbad, hratio, hescape⟩

theorem exists_prepared_scalar_bad_sequence
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {pBase : CutoffParameters} {C : ClosedBirthConstants}
    (S : History.PreparedSpatialChain pBase C P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (hTower : F.tower = S.tower) {delta : ℝ → ℝ} {alpha : ℝ → ℝ → ℝ}
    {A : ℝ} (hA : 0 < A) (hnot : ¬ LargerBallScalarAt F delta alpha A) :
    ∃ (idx : ℕ → ℕ)
      (t : ∀ i, Icc (0 : ℝ) (F.tower.history (idx i)).horizon)
      (p x : ∀ i, ((F.tower.history (idx i)).toHistory.stageAt (t i)).Carrier)
      (r : ℕ → ℝ),
      let R := fun i => metricScalarAt
        ((F.tower.history (idx i)).toHistory.stageMetric
          ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) (x i)
      (∀ i, 0 < r i) ∧ (∀ i, 0 < (t i : ℝ)) ∧
      (∀ i, 2 * r i ^ 2 < (t i : ℝ)) ∧
      (∀ i, ∀ s ∈ Icc ((t i : ℝ) / 2) (t i), delta s < alpha A s) ∧
      (∀ i, hasSmallParabolicCurvature (F.tower.history (idx i)).toHistory
        (t i) (p i) (r i)) ∧
      (∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume
        ((F.tower.history (idx i)).toHistory.stageMetric
          ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) (p i) (r i)) ∧
      (∀ i, r i ≤ Real.sqrt (t i : ℝ) / ((i : ℝ) + 1)) ∧
      (∀ i, x i ∈ riemannianBallOf
        ((F.tower.history (idx i)).toHistory.stageMetric
          ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) (p i) (A * r i)) ∧
      (∀ i : ℕ, (i : ℝ) + 1 < R i * r i ^ 2) ∧
      Tendsto (fun i => r i / Real.sqrt (t i : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun i => R i * r i ^ 2) atTop atTop ∧
      Tendsto (fun i => (t i : ℝ)) atTop atTop := by
  obtain ⟨idx, t, p, x, r, hr, ht, htime, hacc, hsmall, hvol, hscale,
    hx, hbad, hratio, hescape⟩ := exists_scalar_bad_sequence_of_not_larger_ball hnot
  refine ⟨idx, t, p, x, r, hr, ht, htime, hacc, hsmall, hvol, hscale,
    hx, hbad, hratio, hescape, ?_⟩
  exact seed_bad_times_tendsto_atTop S F hTower A hA
    idx t p x r hsmall hx hscale hescape

end DifferentialGeometry.RicciFlow.LongTime

end
