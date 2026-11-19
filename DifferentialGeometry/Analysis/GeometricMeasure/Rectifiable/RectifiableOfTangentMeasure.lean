/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

open Filter MeasureTheory Module Set
open scoped CompactlySupported ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

def HasApproxTangentPlaneWithMultiplicity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (n : ℕ) (μ : Measure E) (x : E) (P : Submodule ℝ E) (θ : ℝ) : Prop :=
  finrank ℝ P = n ∧
    ∀ f : C_c(E, ℝ), Tendsto (fun r : ℝ ↦ (r ^ n)⁻¹ * ∫ y, f (blowUp x r y) ∂μ) (𝓝[>] 0)
      (𝓝 (θ * ∫ y in (P : Set E), f y ∂μHE[n]))

private theorem HasApproxTangentPlaneWithMultiplicity.eventually_lower_density : ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (θ : ℝ), (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → μ K < ∞) →
    0 < θ → HasApproxTangentPlaneWithMultiplicity n μ x P θ → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ENNReal.ofReal (c * ρ ^ n) ≤ μ (Metric.ball x ρ) := by
  intro N n μ x P θ hfin hθ hP
  have : IsFiniteMeasureOnCompacts μ := ⟨hfin⟩
  obtain ⟨hdim, hlim⟩ := hP
  let g0 : EuclideanSpace ℝ (Fin N) → ℝ := fun w => max 0 (1 - ‖w‖)
  have g0_cont : Continuous g0 := continuous_const.max (continuous_const.sub continuous_norm)
  have g0_supp : HasCompactSupport g0 := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)
    intro w hw
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hw
    exact max_eq_left (by linarith)
  let g : C_c(EuclideanSpace ℝ (Fin N), ℝ) := ⟨⟨g0, g0_cont⟩, g0_supp⟩
  have hg : ∀ w, g w = g0 w := fun w => rfl
  have g0_nonneg : ∀ w, 0 ≤ g0 w := fun w => le_max_left _ _
  have g0_le_one : ∀ w, g0 w ≤ 1 := fun w => max_le zero_le_one (by linarith [norm_nonneg w])
  have hreg := regular_euclideanHausdorffMeasure_restrict_submodule
    (E := EuclideanSpace ℝ (Fin N)) hdim
  have hint_pos : 0 < ∫ y in (P : Set (EuclideanSpace ℝ (Fin N))), g y ∂μHE[n] := by
    have hgi : Integrable (fun y => g y) ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (P : Set (EuclideanSpace ℝ (Fin N)))) :=
      g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
    rw [integral_pos_iff_support_of_nonneg (f := fun y => g y) (fun y => g0_nonneg y) hgi]
    have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1 ⊆ Function.support (fun y => g y) := by
      intro w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      simp only [Function.mem_support, hg, g0]
      apply ne_of_gt
      exact lt_max_of_lt_right (by linarith)
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    have h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ ((μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (P : Set (EuclideanSpace ℝ (Fin N)))).support := by
      rw [support_euclideanHausdorffMeasure_restrict_submodule hdim]
      exact P.zero_mem
    exact (Measure.mem_support_iff_forall _).mp h0 _ (Metric.ball_mem_nhds 0 one_pos)
  set L := θ * ∫ y in (P : Set (EuclideanSpace ℝ (Fin N))), g y ∂μHE[n] with hLdef
  have hL : 0 < L := mul_pos hθ hint_pos
  refine ⟨L / 2, half_pos hL, ?_⟩
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), L / 2 < (r ^ n)⁻¹ * ∫ y, g (blowUp x r y) ∂μ :=
    (hlim g).eventually (lt_mem_nhds (half_lt_self hL))
  filter_upwards [hev, self_mem_nhdsWithin] with ρ hρ hρpos
  have hρpos' : (0 : ℝ) < ρ := hρpos
  have hρn : 0 < ρ ^ n := pow_pos hρpos' n
  have h1 : L / 2 * ρ ^ n < ∫ y, g (blowUp x ρ y) ∂μ := by
    have := mul_lt_mul_of_pos_left hρ hρn
    rwa [← mul_assoc, mul_inv_cancel₀ hρn.ne', one_mul, mul_comm] at this
  have hball : μ (Metric.ball x ρ) < ∞ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall x ρ).measure_lt_top
  have hpt : ∀ y, g (blowUp x ρ y) ≤ (Metric.ball x ρ).indicator 1 y := by
    intro y
    by_cases hy : y ∈ Metric.ball x ρ
    · rw [Set.indicator_of_mem hy]; exact g0_le_one _
    · rw [Set.indicator_of_notMem hy]
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hy
      have h1' : 1 ≤ ‖blowUp x ρ y‖ := by
        simp only [blowUp, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρpos']
        rw [le_inv_mul_iff₀ hρpos']; linarith
      change g0 _ ≤ 0
      exact le_of_eq (max_eq_left (by linarith))
  have h2 : ∫ y, g (blowUp x ρ y) ∂μ ≤ μ.real (Metric.ball x ρ) := by
    rw [← integral_indicator_one measurableSet_ball]
    apply integral_mono_of_nonneg
    · exact Eventually.of_forall fun y => g0_nonneg _
    · exact (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const hball.ne)
    · exact Eventually.of_forall hpt
  calc ENNReal.ofReal (L / 2 * ρ ^ n) ≤ ENNReal.ofReal (μ.real (Metric.ball x ρ)) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = μ (Metric.ball x ρ) := ENNReal.ofReal_toReal hball.ne

private theorem HasApproxTangentPlaneWithMultiplicity.eventually_cone_measure_le : ∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) (P : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (θ : ℝ), (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → μ K < ∞) →
    0 < n → HasApproxTangentPlaneWithMultiplicity n μ x P θ → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), μ ({z | ‖P.starProjection (z - x)‖ ≤ ‖z - x‖ / 2} ∩ Metric.ball x ρ) ≤
        ENNReal.ofReal (ε * ρ ^ n) := by
  intro N n μ x P θ hfin hn hP ε hε
  have : IsFiniteMeasureOnCompacts μ := ⟨hfin⟩
  obtain ⟨hdim, hlim⟩ := hP
  have hreg := regular_euclideanHausdorffMeasure_restrict_submodule
    (E := EuclideanSpace ℝ (Fin N)) hdim
  set ν : Measure (EuclideanSpace ℝ (Fin N)) := (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (P : Set (EuclideanSpace ℝ (Fin N))) with hν
  have hν0 : ν {0} = 0 := by
    rw [hν, Measure.restrict_apply (measurableSet_singleton 0)]
    apply measure_mono_null Set.inter_subset_left
    rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
    have := Measure.nullSingletonClass_hausdorff (X := EuclideanSpace ℝ (Fin N)) (d := (n : ℝ))
      (by exact_mod_cast hn)
    simp [measure_singleton]
  have hinter : (⋂ k : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (1 / ((k : ℝ) + 1))) = {0} := by
    ext y
    simp only [Set.mem_iInter, Metric.mem_closedBall, Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hne
      have hpos : 0 < dist y 0 := dist_pos.mpr hne
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      exact absurd (h k) (not_le.mpr hk)
    · rintro rfl k
      simp only [dist_self]
      positivity
  have htend : Tendsto (fun k : ℕ => ν (Metric.closedBall 0 (1 / ((k : ℝ) + 1)))) atTop
      (𝓝 (ν {0})) := by
    rw [← hinter]
    apply tendsto_measure_iInter_atTop
    · exact fun k => measurableSet_closedBall.nullMeasurableSet
    · intro k l hkl
      apply Metric.closedBall_subset_closedBall
      gcongr
    · exact ⟨0, (isCompact_closedBall _ _).measure_lt_top.ne⟩
  rw [hν0] at htend
  have htend' : Tendsto (fun k : ℕ => |θ| * (ν (Metric.closedBall 0 (1 / ((k : ℝ) + 1)))).toReal)
      atTop (𝓝 0) := by
    have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend).const_mul |θ|
    simpa using this
  obtain ⟨k, hk⟩ := (htend'.eventually (gt_mem_nhds (half_pos hε))).exists
  set r : ℝ := 1 / (3 * ((k : ℝ) + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hr3 : 3 * r = 1 / ((k : ℝ) + 1) := by rw [hr]; field_simp
  set q := P.starProjection
  set S : Set (EuclideanSpace ℝ (Fin N)) := {w | ‖q w‖ ≤ ‖w‖ / 2} ∩ Metric.closedBall 0 1
  have hS0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ S := ⟨by simp, by simp⟩
  have hSne : S.Nonempty := ⟨0, hS0⟩
  let f0 : EuclideanSpace ℝ (Fin N) → ℝ := fun w => max 0 (1 - Metric.infDist w S / r)
  have f0_cont : Continuous f0 :=
    continuous_const.max (continuous_const.sub ((Metric.continuous_infDist_pt S).div_const r))
  have f0_nonneg : ∀ w, 0 ≤ f0 w := fun w => le_max_left _ _
  have f0_zero : ∀ w, r ≤ Metric.infDist w S → f0 w = 0 := by
    intro w hw
    apply max_eq_left
    have : 1 ≤ Metric.infDist w S / r := by rw [le_div_iff₀ hr0]; linarith
    linarith
  have f0_out : ∀ w, 1 + r < ‖w‖ → f0 w = 0 := by
    intro w hw
    refine f0_zero w (not_lt.mp fun hlt => ?_)
    obtain ⟨s, hs, hws⟩ := (Metric.infDist_lt_iff hSne).mp hlt
    have hs1 : ‖s‖ ≤ 1 := by simpa using hs.2
    rw [dist_eq_norm] at hws
    have : ‖w‖ ≤ ‖w - s‖ + ‖s‖ := by
      calc ‖w‖ = ‖(w - s) + s‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith
  have f0_supp : HasCompactSupport f0 := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) (1 + r))
    intro w hw
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hw
    exact f0_out w hw
  let f : C_c(EuclideanSpace ℝ (Fin N), ℝ) := ⟨⟨f0, f0_cont⟩, f0_supp⟩
  have hf : ∀ w, f w = f0 w := fun w => rfl
  have hloc : ∀ w ∈ (P : Set (EuclideanSpace ℝ (Fin N))), f0 w ≠ 0 → ‖w‖ < 3 * r := by
    intro w hwP hw
    have hlt : Metric.infDist w S < r := not_le.mp fun h => hw (f0_zero w h)
    obtain ⟨s, hs, hws⟩ := (Metric.infDist_lt_iff hSne).mp hlt
    rw [dist_eq_norm] at hws
    have hqw : q w = w := P.starProjection_eq_self_iff.mpr hwP
    have h1 : ‖w‖ ≤ ‖q s‖ + ‖w - s‖ := by
      calc ‖w‖ = ‖q w‖ := by rw [hqw]
        _ = ‖q s + q (w - s)‖ := by rw [← map_add]; congr 2; abel
        _ ≤ ‖q s‖ + ‖q (w - s)‖ := norm_add_le _ _
        _ ≤ ‖q s‖ + ‖w - s‖ := by gcongr; exact P.norm_starProjection_apply_le _
    have h2 : ‖q s‖ ≤ ‖s‖ / 2 := hs.1
    have h3 : ‖s‖ ≤ ‖w‖ + ‖w - s‖ := by
      calc ‖s‖ = ‖w - (w - s)‖ := by congr 1; abel
        _ ≤ ‖w‖ + ‖w - s‖ := norm_sub_le _ _
    linarith
  have hplane : ∫ y in (P : Set (EuclideanSpace ℝ (Fin N))), f y ∂μHE[n] ≤
      (ν (Metric.closedBall 0 (3 * r))).toReal := by
    change ∫ y, f y ∂ν ≤ _
    rw [← measureReal_def, ← integral_indicator_one measurableSet_closedBall]
    apply integral_mono_of_nonneg
    · exact Eventually.of_forall fun y => f0_nonneg _
    · exact (integrable_indicator_iff measurableSet_closedBall).mpr
        (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
    · rw [hν]
      filter_upwards [ae_restrict_mem P.closed_of_finiteDimensional.measurableSet] with y hyP
      by_cases hy0 : f0 y = 0
      · rw [hf, hy0]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
      · have hyb : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (3 * r) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (hloc y hyP hy0).le
        rw [Set.indicator_of_mem hyb, hf]
        exact max_le zero_le_one (by
          have := Metric.infDist_nonneg (x := y) (s := S)
          have : 0 ≤ Metric.infDist y S / r := div_nonneg this hr0.le
          simp only [Pi.one_apply]; linarith)
  have hlimlt : θ * ∫ y in (P : Set (EuclideanSpace ℝ (Fin N))), f y ∂μHE[n] < ε := by
    have hint_nonneg : 0 ≤ ∫ y in (P : Set (EuclideanSpace ℝ (Fin N))), f y ∂μHE[n] :=
      integral_nonneg fun y => f0_nonneg y
    calc θ * ∫ y in (P : Set (EuclideanSpace ℝ (Fin N))), f y ∂μHE[n]
        ≤ |θ| * ∫ y in (P : Set (EuclideanSpace ℝ (Fin N))), f y ∂μHE[n] :=
          mul_le_mul_of_nonneg_right (le_abs_self θ) hint_nonneg
      _ ≤ |θ| * (ν (Metric.closedBall 0 (3 * r))).toReal :=
          mul_le_mul_of_nonneg_left hplane (abs_nonneg θ)
      _ < ε / 2 := by rw [hr3]; exact hk
      _ < ε := half_lt_self hε
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (ρ ^ n)⁻¹ * ∫ y, f (blowUp x ρ y) ∂μ < ε :=
    (hlim f).eventually (gt_mem_nhds hlimlt)
  filter_upwards [hev, self_mem_nhdsWithin] with ρ hρ hρpos
  have hρpos' : (0 : ℝ) < ρ := hρpos
  have hρn : 0 < ρ ^ n := pow_pos hρpos' n
  have hJ : ∫ y, f (blowUp x ρ y) ∂μ < ε * ρ ^ n := by
    have := mul_lt_mul_of_pos_left hρ hρn
    rwa [← mul_assoc, mul_inv_cancel₀ hρn.ne', one_mul, mul_comm] at this
  set T := {z | ‖q (z - x)‖ ≤ ‖z - x‖ / 2} ∩ Metric.ball x ρ
  have hTm : MeasurableSet T := by
    refine (isClosed_le ?_ ?_).measurableSet.inter measurableSet_ball
    · exact (q.continuous.comp (continuous_id.sub continuous_const)).norm
    · exact (continuous_id.sub continuous_const).norm.div_const 2
  have hTfin : μ T < ∞ :=
    (measure_mono (Set.inter_subset_right.trans Metric.ball_subset_closedBall)).trans_lt
      (isCompact_closedBall x ρ).measure_lt_top
  have hblow : ∀ y, blowUp x ρ y = ρ⁻¹ • (y - x) := fun y => rfl
  have hpt : ∀ y, T.indicator 1 y ≤ f (blowUp x ρ y) := by
    intro y
    by_cases hy : y ∈ T
    · rw [Set.indicator_of_mem hy]
      have hw : blowUp x ρ y ∈ S := by
        obtain ⟨hy1, hy2⟩ := hy
        rw [Metric.mem_ball, dist_eq_norm] at hy2
        simp only [Set.mem_ofPred_eq] at hy1
        refine ⟨?_, ?_⟩
        · change ‖q (blowUp x ρ y)‖ ≤ ‖blowUp x ρ y‖ / 2
          rw [hblow, map_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos hρpos']
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hy1 (inv_nonneg.mpr hρpos'.le)
        · rw [Metric.mem_closedBall, dist_zero_right, hblow, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos hρpos', inv_mul_le_iff₀ hρpos']
          linarith
      rw [hf]
      change (1 : ℝ) ≤ max 0 (1 - Metric.infDist (blowUp x ρ y) S / r)
      rw [Metric.infDist_zero_of_mem hw]
      simp
    · rw [Set.indicator_of_notMem hy]
      exact f0_nonneg _
  have hηc : Continuous (blowUp x ρ) := by
    change Continuous fun y : EuclideanSpace ℝ (Fin N) => ρ⁻¹ • (y - x)
    fun_prop
  have hcont : Continuous (fun y => f (blowUp x ρ y)) := f.continuous.comp hηc
  have hcs : HasCompactSupport (fun y => f (blowUp x ρ y)) := by
    apply HasCompactSupport.intro (isCompact_closedBall x (ρ * (1 + r)))
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hy
    rw [hf]
    apply f0_out
    rw [hblow, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρpos', lt_inv_mul_iff₀ hρpos']
    linarith
  have hfi : Integrable (fun y => f (blowUp x ρ y)) μ :=
    hcont.integrable_of_hasCompactSupport hcs
  have hmono : μ.real T ≤ ∫ y, f (blowUp x ρ y) ∂μ := by
    rw [← integral_indicator_one hTm]
    exact integral_mono_of_nonneg
      (Eventually.of_forall fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) _) hfi
      (Eventually.of_forall hpt)
  calc μ T = ENNReal.ofReal (μ.real T) := (ENNReal.ofReal_toReal hTfin.ne).symm
    _ ≤ ENNReal.ofReal (ε * ρ ^ n) := ENNReal.ofReal_le_ofReal (by linarith)

private theorem exists_countable_net_starProjection : ∀ (N n : ℕ) (ε : ℝ), n ≤ N → 0 < ε → ∃ Q : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin N)), (∀ j, finrank ℝ (Q j) = n) ∧ ∀ P : Submodule ℝ (EuclideanSpace ℝ (Fin N)), finrank ℝ P = n → ∃ j, ‖P.starProjection - (Q j).starProjection‖ < ε := by
  intro N n ε hnN hε
  let S : Set (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    (fun P : Submodule ℝ (EuclideanSpace ℝ (Fin N)) ↦ P.starProjection) '' {P | finrank ℝ P = n}
  obtain ⟨D, hDS, hDc, hSD⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace S).exists_countable_dense_subset
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank (R := ℝ) (M := EuclideanSpace ℝ (Fin N)) (n := n)
    (by rwa [finrank_euclideanSpace_fin])
  obtain ⟨T, hT⟩ : S.Nonempty :=
    ⟨_, Submodule.span ℝ (Set.range f), (finrank_span_eq_card hf).trans (Fintype.card_fin n), rfl⟩
  obtain ⟨e, rfl⟩ := hDc.exists_eq_range (closure_nonempty_iff.mp ⟨T, hSD hT⟩)
  have he : ∀ j, ∃ Q : Submodule ℝ (EuclideanSpace ℝ (Fin N)), finrank ℝ Q = n ∧ Q.starProjection = e j :=
    fun j ↦ hDS (Set.mem_range_self j)
  choose Q hQ hQe using he
  refine ⟨Q, hQ, fun P hP ↦ ?_⟩
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.mp (hSD ⟨P, hP, rfl⟩) ε hε
  refine ⟨j, ?_⟩
  rw [hQe j, ← dist_eq_norm]
  exact hj

private theorem norm_sub_le_four_mul_starProjection_of_cone_bounds : (∀ (N n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (E : Set (EuclideanSpace ℝ (Fin N))) (a b δ : ℝ), 0 < a → 32 ^ n * b < a → (∀ x ∈ E, ∀ ρ ∈ Set.Ioo 0 δ, ENNReal.ofReal (a * ρ ^ n) ≤ μ (Metric.ball x ρ) ∧ μ ({z | ‖Q.starProjection (z - x)‖ ≤ ‖z - x‖ / 3} ∩ Metric.ball x ρ) ≤ ENNReal.ofReal (b * ρ ^ n)) → ∀ x ∈ E, ∀ y ∈ E, ‖y - x‖ < δ / 2 → ‖y - x‖ ≤ 4 * ‖Q.starProjection (y - x)‖) := by
  intro N n μ Q E a b δ ha hab hE x hx y hy hxy
  by_contra hcon
  replace hcon : 4 * ‖Q.starProjection (y - x)‖ < ‖y - x‖ := not_le.mp hcon
  set ρ := ‖y - x‖ with hρdef
  have hρ : 0 < ρ := by
    have := norm_nonneg (Q.starProjection (y - x))
    linarith
  have hsub : Metric.ball y (ρ / 16) ⊆
      {z | ‖Q.starProjection (z - x)‖ ≤ ‖z - x‖ / 3} ∩ Metric.ball x (2 * ρ) := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 : ‖z - x‖ ≤ ‖z - y‖ + ‖y - x‖ := by
      calc ‖z - x‖ = ‖(z - y) + (y - x)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have h2 : ‖y - x‖ ≤ ‖z - x‖ + ‖z - y‖ := by
      calc ‖y - x‖ = ‖(z - x) - (z - y)‖ := by congr 1; abel
        _ ≤ ‖z - x‖ + ‖z - y‖ := norm_sub_le _ _
    have h3 : ‖Q.starProjection (z - x)‖ ≤ ‖Q.starProjection (y - x)‖ + ‖z - y‖ := by
      calc ‖Q.starProjection (z - x)‖
          = ‖Q.starProjection (y - x) + Q.starProjection (z - y)‖ := by
            rw [← map_add]; congr 2; abel
        _ ≤ ‖Q.starProjection (y - x)‖ + ‖Q.starProjection (z - y)‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact Q.norm_starProjection_apply_le _
    refine ⟨?_, ?_⟩
    · change ‖Q.starProjection (z - x)‖ ≤ ‖z - x‖ / 3
      linarith
    · rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hy1 := (hE y hy (ρ / 16) ⟨by positivity, by linarith⟩).1
  have hx2 := (hE x hx (2 * ρ) ⟨by positivity, by linarith⟩).2
  have hchain : ENNReal.ofReal (a * (ρ / 16) ^ n) ≤ ENNReal.ofReal (b * (2 * ρ) ^ n) :=
    hy1.trans ((measure_mono hsub).trans hx2)
  have hpos : 0 < a * (ρ / 16) ^ n := by positivity
  rcases (ENNReal.ofReal_le_ofReal_iff').mp hchain with h | h
  · have h32 : (2 * ρ) ^ n = 32 ^ n * (ρ / 16) ^ n := by rw [← mul_pow]; ring_nf
    rw [h32] at h
    have hp : 0 < (ρ / 16) ^ n := by positivity
    nlinarith
  · linarith

private theorem exists_lipschitz_cover_of_starProjection_bound : (∀ (N n : ℕ) (Q : Submodule ℝ (EuclideanSpace ℝ (Fin N))) (E : Set (EuclideanSpace ℝ (Fin N))) (C δ : ℝ), finrank ℝ Q = n → 0 < δ → (∀ x ∈ E, ∀ y ∈ E, ‖y - x‖ < δ → ‖y - x‖ ≤ C * ‖Q.starProjection (y - x)‖) → ∃ F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N), (∀ i, ∃ K : ℝ≥0, LipschitzWith K (F i)) ∧ E ⊆ ⋃ i, Set.range (F i)) := by
  intro N n Q E C δ hQ hδ hE
  classical
  let ι : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] Q := ((stdOrthonormalBasis ℝ Q).reindex (finCongr hQ)).repr.symm
  let p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n) := fun y => ι.symm (Q.orthogonalProjectionOnto y)
  have hp : ∀ y y', ‖p y - p y'‖ = ‖Q.starProjection (y - y')‖ := by
    intro y y'
    simp only [p, ← map_sub, LinearIsometryEquiv.norm_map]
    rw [Q.starProjection_apply]
    rfl
  set C' : ℝ := max C 0
  have hE' : ∀ x ∈ E, ∀ y ∈ E, ‖y - x‖ < δ → ‖y - x‖ ≤ C' * ‖p y - p x‖ := by
    intro x hx y hy hxy
    rw [hp]
    exact (hE x hx y hy hxy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin N))
  have hDne : D.Nonempty := hDd.nonempty
  obtain ⟨e, he⟩ := hDc.exists_eq_range hDne
  have hpiece : ∀ d : EuclideanSpace ℝ (Fin N), ∃ F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N), (∃ K : ℝ≥0, LipschitzWith K F) ∧
      E ∩ Metric.ball d (δ / 2) ⊆ Set.range F := by
    intro d
    set S := E ∩ Metric.ball d (δ / 2)
    have hS : ∀ y ∈ S, ∀ y' ∈ S, ‖y - y'‖ ≤ C' * ‖p y - p y'‖ := by
      intro y hy y' hy'
      apply hE' y' hy'.1 y hy.1
      have h1 := hy.2
      have h2 := hy'.2
      rw [Metric.mem_ball] at h1 h2
      calc ‖y - y'‖ = dist y y' := (dist_eq_norm _ _).symm
        _ ≤ dist y d + dist d y' := dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := by rw [dist_comm d y']; linarith
        _ = δ := by ring
    let h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) := Function.invFunOn p S
    have hlip : LipschitzOnWith (Real.toNNReal C') h (p '' S) := by
      apply LipschitzOnWith.of_dist_le_mul
      rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
      have hm : h (p y) ∈ S := Function.invFunOn_mem ⟨y, hy, rfl⟩
      have hm' : h (p y') ∈ S := Function.invFunOn_mem ⟨y', hy', rfl⟩
      have he1 : p (h (p y)) = p y := Function.invFunOn_eq ⟨y, hy, rfl⟩
      have he2 : p (h (p y')) = p y' := Function.invFunOn_eq ⟨y', hy', rfl⟩
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_right _ _)]
      have := hS _ hm _ hm'
      rwa [he1, he2] at this
    obtain ⟨F, hF, hFeq⟩ := hlip.extend_finite_dimension
    refine ⟨F, ⟨_, hF⟩, ?_⟩
    intro y hy
    refine ⟨p y, ?_⟩
    rw [← hFeq ⟨y, hy, rfl⟩]
    have hm : h (p y) ∈ S := Function.invFunOn_mem ⟨y, hy, rfl⟩
    have he1 : p (h (p y)) = p y := Function.invFunOn_eq ⟨y, hy, rfl⟩
    have := hS _ hm _ hy
    rw [he1, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  choose F hFlip hFcov using hpiece
  refine ⟨fun i => F (e i), fun i => hFlip (e i), ?_⟩
  intro x hx
  obtain ⟨d, hdD, hxd⟩ := hDd.exists_dist_lt x (half_pos hδ)
  rw [he] at hdD
  obtain ⟨i, rfl⟩ := hdD
  exact Set.mem_iUnion.mpr ⟨i, hFcov (e i) ⟨hx, by rw [Metric.mem_ball]; exact hxd⟩⟩

private theorem exists_countablyRectifiable_zero_carrier_of_lower_density : ∀ (N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin N))),
    (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → μ K < ∞) →
      (∀ᵐ x ∂μ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ENNReal.ofReal c ≤ μ (Metric.ball x ρ)) →
        ∃ R : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet R ∧ CountablyRectifiable 0 R ∧ μ Rᶜ = 0 := by
  intro N μ hfin hae
  have : IsFiniteMeasureOnCompacts μ := ⟨hfin⟩
  have hatom : ∀ᵐ x ∂μ, 0 < μ {x} := by
    filter_upwards [hae] with x ⟨c, hc, hev⟩
    obtain ⟨ρ₀, hρ₀, hρ₀'⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hev
    have hall : ∀ r : ℝ, 0 < r → ENNReal.ofReal c ≤ μ (Metric.ball x r) := by
      intro r hr
      have hmin : min (r / 2) (ρ₀ / 2) ∈ Ioo 0 ρ₀ :=
        ⟨by positivity, (min_le_right _ _).trans_lt (half_lt_self hρ₀)⟩
      exact (hρ₀' hmin).trans
        (measure_mono (Metric.ball_subset_ball ((min_le_left _ _).trans (half_le_self hr.le))))
    have hanti : Antitone fun k : ℕ ↦ Metric.ball x (1 / ((k : ℝ) + 1)) := by
      intro k l hkl
      apply Metric.ball_subset_ball
      gcongr
    have hinter : ⋂ k : ℕ, Metric.ball x (1 / ((k : ℝ) + 1)) = {x} := by
      ext y
      simp only [mem_iInter, Metric.mem_ball, mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun h k ↦ by rw [h, dist_self]; positivity⟩
      by_contra hne
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
      exact (h k).not_gt hk
    have hlim : μ {x} = ⨅ k : ℕ, μ (Metric.ball x (1 / ((k : ℝ) + 1))) := by
      rw [← hinter]
      exact hanti.measure_iInter (fun k ↦ Metric.isOpen_ball.measurableSet.nullMeasurableSet)
        ⟨0, ((measure_mono Metric.ball_subset_closedBall).trans_lt
          (isCompact_closedBall x _).measure_lt_top).ne⟩
    rw [hlim]
    exact (ENNReal.ofReal_pos.mpr hc).trans_le (le_iInf fun k ↦ hall _ (by positivity))
  set R := {x : EuclideanSpace ℝ (Fin N) | 0 < μ {x}}
  have hRc : R.Countable := by
    simpa using Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ)
      (As := fun x : EuclideanSpace ℝ (Fin N) ↦ ({x} : Set (EuclideanSpace ℝ (Fin N)))) measurableSet_singleton
      fun x y hxy ↦ disjoint_singleton.mpr hxy
  obtain ⟨e, he⟩ := countable_iff_exists_subset_range.mp hRc
  refine ⟨R, hRc.measurableSet, ⟨∅, measure_empty, fun j _ ↦ e j,
    fun j ↦ ⟨0, LipschitzWith.const (e j)⟩, fun x hx ↦ ?_⟩, ae_iff.mp hatom⟩
  obtain ⟨j, rfl⟩ := he hx
  exact Or.inr (mem_iUnion.mpr ⟨j, 0, rfl⟩)

theorem exists_countablyRectifiable_carrier_of_ae_approxTangentPlane : (∀ (n ℓ : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))), (∀ K : Set (EuclideanSpace ℝ (Fin (n + ℓ))), IsCompact K → μ K < ∞) → (∀ᵐ x ∂μ, ∃ (P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))) (θ : ℝ), 0 < θ ∧ HasApproxTangentPlaneWithMultiplicity n μ x P θ) → ∃ R : Set (EuclideanSpace ℝ (Fin (n + ℓ))), MeasurableSet R ∧ CountablyRectifiable n R ∧ μ Rᶜ = 0) := by
  intro n ℓ μ hfin hae
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · apply exists_countablyRectifiable_zero_carrier_of_lower_density (0 + ℓ) μ hfin
    filter_upwards [hae] with x hx
    obtain ⟨P, θ, hθ, hxP⟩ := hx
    obtain ⟨c, hc, hev⟩ :=
      HasApproxTangentPlaneWithMultiplicity.eventually_lower_density (0 + ℓ) 0 μ x P θ hfin hθ hxP
    exact ⟨c, hc, by simpa using hev⟩
  · obtain ⟨Q, hQdim, hQnet⟩ :=
      exists_countable_net_starProjection (n + ℓ) n (1 / 16) (by omega) (by norm_num)
    let a : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
    let b : ℕ → ℝ := fun m => a m / (2 * 32 ^ n)
    let δ : ℕ → ℝ := fun i => 1 / ((i : ℝ) + 1)
    let E : ℕ → ℕ → ℕ → Set (EuclideanSpace ℝ (Fin (n + ℓ))) := fun j m i =>
      {x | ∀ ρ ∈ Set.Ioo 0 (δ i), ENNReal.ofReal (a m * ρ ^ n) ≤ μ (Metric.ball x ρ) ∧
        μ ({z | ‖(Q j).starProjection (z - x)‖ ≤ ‖z - x‖ / 3} ∩ Metric.ball x ρ) ≤
          ENNReal.ofReal (b m * ρ ^ n)}
    have ha : ∀ m, 0 < a m := fun m => by positivity
    have hb : ∀ m, 0 < b m := fun m => by have := ha m; positivity
    have hab : ∀ m, 32 ^ n * b m < a m := by
      intro m
      have h32 : (0 : ℝ) < 32 ^ n := by positivity
      have hb' : 32 ^ n * b m = a m / 2 := by
        simp only [b]
        field_simp
      rw [hb']
      linarith [ha m]
    have hcover : ∀ j m i, ∃ F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ)),
        (∀ t, ∃ K : ℝ≥0, LipschitzWith K (F t)) ∧ E j m i ⊆ ⋃ t, Set.range (F t) := by
      intro j m i
      have hD := norm_sub_le_four_mul_starProjection_of_cone_bounds (n + ℓ) n μ (Q j) (E j m i)
        (a m) (b m) (δ i) (ha m) (hab m) (fun x hx => hx)
      exact exists_lipschitz_cover_of_starProjection_bound (n + ℓ) n (Q j)
        (E j m i) 4 (δ i / 2) (hQdim j) (by positivity) (fun x hx y hy hxy => hD x hx y hy hxy)
    choose F hFlip hFcov using hcover
    have hmem : ∀ᵐ x ∂μ, ∃ j m i, x ∈ E j m i := by
      filter_upwards [hae] with x hx
      obtain ⟨P, θ, hθ, hxP⟩ := hx
      obtain ⟨c, hc, hlow⟩ :=
        HasApproxTangentPlaneWithMultiplicity.eventually_lower_density (n + ℓ) n μ x P θ hfin hθ hxP
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hc
      obtain ⟨j, hj⟩ := hQnet P hxP.1
      have hcone := HasApproxTangentPlaneWithMultiplicity.eventually_cone_measure_le (n + ℓ) n μ x P θ hfin hn hxP
        (b m) (hb m)
      have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ENNReal.ofReal (a m * ρ ^ n) ≤ μ (Metric.ball x ρ) ∧
          μ ({z | ‖(Q j).starProjection (z - x)‖ ≤ ‖z - x‖ / 3} ∩ Metric.ball x ρ) ≤
            ENNReal.ofReal (b m * ρ ^ n) := by
        filter_upwards [hlow, hcone, self_mem_nhdsWithin] with ρ h1 h2 hρ
        refine ⟨le_trans (ENNReal.ofReal_le_ofReal ?_) h1, le_trans (measure_mono ?_) h2⟩
        · exact mul_le_mul_of_nonneg_right hm.le (pow_nonneg (le_of_lt hρ) n)
        · rintro z ⟨hz1, hz2⟩
          refine ⟨?_, hz2⟩
          simp only [Set.mem_ofPred_eq] at hz1 ⊢
          have h1 : ‖P.starProjection (z - x)‖ ≤ ‖(Q j).starProjection (z - x)‖ +
              ‖(P.starProjection - (Q j).starProjection) (z - x)‖ := by
            calc ‖P.starProjection (z - x)‖
                = ‖(Q j).starProjection (z - x) +
                    (P.starProjection - (Q j).starProjection) (z - x)‖ := by
                  simp
              _ ≤ _ := norm_add_le _ _
          have h2 : ‖(P.starProjection - (Q j).starProjection) (z - x)‖ ≤ 1 / 16 * ‖z - x‖ :=
            le_trans (ContinuousLinearMap.le_opNorm _ _)
              (mul_le_mul_of_nonneg_right hj.le (norm_nonneg _))
          nlinarith [norm_nonneg (z - x)]
      obtain ⟨δ₀, hδ₀, hδ₀'⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hev
      obtain ⟨i, hi⟩ := exists_nat_one_div_lt hδ₀
      exact ⟨j, m, i, fun ρ hρ => hδ₀' ⟨hρ.1, lt_trans hρ.2 hi⟩⟩
    refine ⟨⋃ j, ⋃ m, ⋃ i, ⋃ t, Set.range (F j m i t), ?_, ?_, ?_⟩
    · refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun m =>
        MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun t => ?_
      obtain ⟨K, hK⟩ := hFlip j m i t
      obtain ⟨S, hSc, hSU⟩ := isSigmaCompact_range hK.continuous
      rw [← hSU]
      exact MeasurableSet.iUnion fun k => (hSc k).measurableSet
    · refine countablyRectifiable_iUnion _ fun j =>
        countablyRectifiable_iUnion _ fun m =>
        countablyRectifiable_iUnion _ fun i =>
        countablyRectifiable_iUnion _ fun t => ?_
      obtain ⟨K, hK⟩ := hFlip j m i t
      exact countablyRectifiable_range hK
    · rw [ae_iff] at hmem
      refine measure_mono_null ?_ hmem
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hx
      simp only [Set.mem_ofPred_eq, not_exists]
      intro j m i hxE
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hFcov j m i hxE)
      exact hx j m i t ht

end DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
