module

public import Mathlib.Analysis.Real.Pi.Bounds
public import DifferentialGeometry.Analysis.Integration.Measure.CubeMeasureBound
public import DifferentialGeometry.Geometry.Comparison.ArbitraryQualityPairedAngles
public import DifferentialGeometry.Geometry.Comparison.CurvatureWeakening
public import DifferentialGeometry.Geometry.Comparison.PairedAngleAnchors
public import DifferentialGeometry.Geometry.Comparison.UniformPairedLift
public import DifferentialGeometry.Geometry.Metric.Approximation.MidpointTransfer

public section

set_option autoImplicit false

open Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges

universe u v

variable {X : ℕ → Type u} {Y : Type v}
variable [∀ i, MetricSpace (X i)] [∀ i, CompleteSpace (X i)]
variable [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] [MetricSpace Y]
variable {p : ∀ i, X i} {q : Y}

private theorem exists_rank_packet_near_of_dimH_gt
    {Z : Type*} [MetricSpace Z] [CompleteSpace Z]
    (hcurves : ∀ a b : Z, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → Z, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + η))
    (hcomp : Comparison.fourPointComparison 0 (univ : Set Z))
    {n : ℕ} (hdimlo : (n : ℝ≥0∞) < dimH (univ : Set Z))
    (hdimhi : dimH (univ : Set Z) ≤ n + 1)
    (x : Z) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ z ∈ ball x r, ∃ a b : Fin (n + 1) → Z, Comparison.PairedAngleComparison ε {z} a b := by
  classical
  have : Nontrivial Z := by
    by_contra h
    have : Subsingleton Z := not_nontrivial_iff_subsingleton.mp h
    have hz : dimH (univ : Set Z) = 0 := (Set.subsingleton_univ).dimH_zero
    rw [hz] at hdimlo
    exact (not_lt_of_ge (by positivity : (0 : ℝ≥0∞) ≤ n)) hdimlo
  have hlocal : ∀ z : Z, ∃ Ω : Set Z, IsOpen Ω ∧ Comparison.fourPointComparison 1 Ω ∧ z ∈ Ω :=
    fun _ => ⟨univ, isOpen_univ, hcomp.of_zero (by norm_num), mem_univ _⟩
  obtain ⟨m, _hm, hd, _, hp⟩ :=
    Comparison.exists_global_rank_paired_angle_comparison_of_local_comparison_and_dimH
      hcurves (n := n + 1) (by simpa only [Nat.cast_add, Nat.cast_one] using hdimhi) hlocal
  have hmlo : n < m := by
    rw [hd] at hdimlo
    exact_mod_cast hdimlo
  have hmhi : m ≤ n + 1 := by
    rw [hd] at hdimhi
    exact_mod_cast hdimhi
  have hmeq : m = n + 1 := by omega
  subst m
  obtain ⟨z, hz, Ω, _, _, _, a, b, _, hab⟩ :=
    hp ε hε (ball x r) isOpen_ball ⟨x, mem_ball_self hr⟩
  exact ⟨z, hz, a, b, hab⟩

private theorem eventually_normalizedHausdorffMeasure_ball_lower_bound_of_dimH
    {Z : ℕ → Type u} [∀ i, MetricSpace (Z i)] [∀ i, CompleteSpace (Z i)]
    [∀ i, MeasurableSpace (Z i)] [∀ i, BorelSpace (Z i)]
    {p : ∀ i, Z i} {x : Y} (hconv : PointedGHConverges p x)
    (hcurves : ∀ i, ∀ a b : Z i, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → Z i, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + η))
    (hcomp : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop, Comparison.fourPointComparison 1 (ball (p i) R))
    (hcompX : Comparison.fourPointComparison 0 (univ : Set Y))
    {n : ℕ} (hdimlo : (n : ℝ≥0∞) < dimH (univ : Set Y))
    (hdimhi : dimH (univ : Set Y) ≤ n + 1) :
    ∃ v : ℝ, 0 < v ∧ ∀ᶠ i in atTop,
      ENNReal.ofReal v ≤ normalizedHausdorffMeasure (n + 1) (ball (p i) 2) := by
  have : CompleteSpace Y := hconv.complete_space
  let m : ℕ := n + 1
  let δ : ℝ := 1 / (1000 * (m : ℝ))
  have hmpos : 0 < m := by dsimp [m]; omega
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδm : δ ≤ 1 / (100 * (m : ℝ)) := by
    dsimp [δ]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hδcard : δ ≤ 1 / (100 * (Fintype.card (Fin m) : ℝ)) := by
    simpa only [Fintype.card_fin] using hδm
  have hδone : δ < 1 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
    dsimp [δ]
    rw [div_lt_one₀ (by positivity)]
    nlinarith
  have hδpi : δ / 2 < Real.pi / 2 := by
    have hpi : (1 / 2 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    exact (div_lt_div_of_pos_right hδone (by norm_num)).trans hpi
  obtain ⟨z, hz, a, b, hpacket⟩ :=
    exists_rank_packet_near_of_dimH_gt
      (hconv.arbitrarily_short_curves hcurves) hcompX hdimlo hdimhi x
      (r := 1 / 4) (ε := δ / 2) (by norm_num) (by positivity)
  obtain ⟨a₀, A, ha₀, _, habounds⟩ :=
    hpacket.exists_positive_anchor_bounds (by positivity : 0 < δ / 2) hδpi
  obtain ⟨r, R, hr, _hrquarter, _hR, htail⟩ :=
    hpacket.eventually_uniform_lift hconv hcomp
      (τ := δ / 2) (δ := δ) (a₀ := a₀) (A := A)
      (by linarith) ha₀ habounds (mem_ball.mp hz)
  let μ : ℝ := 1 - 3 * δ ^ 2 - 6 * (m - 1 : ℝ) * δ
  let C : ℝ := 4 * Real.cosh ((A + 1) + 1) / Real.sinh (a₀ / 2)
  let e : ℝ := min 1 (min ((a₀ / 2) / 2) (min (δ ^ 2 / C) (μ * r / 2)))
  have hμ : 0 < μ := by
    have hc := paired_correction_constants (m := m) hmpos hδ hδm
    dsimp [μ]
    linarith [hc.1]
  have hC : 0 < C := by
    dsimp [C]
    exact div_pos (mul_pos (by norm_num) (Real.cosh_pos _))
      (Real.sinh_pos_iff.mpr (half_pos ha₀))
  have he : 0 < e := by
    dsimp [e]
    exact lt_min zero_lt_one
      (lt_min (half_pos (half_pos ha₀))
        (lt_min (div_pos (sq_pos_of_pos hδ) hC) (by positivity)))
  let v : ℝ := (e / (2 * (m : ℝ))) ^ m /
    (Real.sqrt (Fintype.card (Fin (n + 1)) : ℝ)) ^ m
  refine ⟨v, ?_, ?_⟩
  · have hcard : (0 : ℝ) < (Fintype.card (Fin (n + 1)) : ℝ) := by positivity
    have hsqrtcard : (0 : ℝ) < Real.sqrt (Fintype.card (Fin (n + 1)) : ℝ) :=
      Real.sqrt_pos.mpr hcard
    dsimp [v]
    exact div_pos (pow_pos (by positivity) m) (pow_pos hsqrtcard m)
  · filter_upwards [htail] with i hi
    obtain ⟨y, c, d, hy, hci, hanc, hbuf, hp, hcomplete, hb⟩ := hi
    have hgeneric := hp.ball_subset_distanceCoordinates_image
      (hcurves i) hci hbuf hanc
      (by positivity : 0 < a₀ / 2) hδ hδcard hr hcomplete (subset_refl _) hb
    have hsub : ball (distanceCoordinates 1 c y) e ⊆
        distanceCoordinates 1 c '' ball y r := by
      simpa only [e, μ, C, Fintype.card_fin] using hgeneric.2
    have hcube : {w : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j,
        |w j - dist y (c j)| ≤ e / (4 * (m : ℝ))} ⊆
        (fun z => distanceCoordinates 2 c z) '' ball y r := by
      intro w hw
      let v1 : PiLp 1 (fun _ : Fin (n + 1) => ℝ) := distanceCoordinates 1 c y
      let w1 : PiLp 1 (fun _ : Fin (n + 1) => ℝ) := WithLp.toLp 1 (fun j => w j)
      have hw1 : w1 ∈ ball v1 e := by
        rw [mem_ball, dist_comm]
        have hi (j : Fin (n + 1)) : dist (v1 j) (w1 j) ≤ e / (4 * (m : ℝ)) := by
          simpa only [v1, w1, distanceCoordinates_apply, PiLp.toLp_apply,
            Real.dist_eq, abs_sub_comm] using hw j
        have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hi j)
        have hsum : dist v1 w1 ≤ (m : ℝ) * (e / (4 * (m : ℝ))) := by
          simpa only [PiLp.dist_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal),
            ENNReal.toReal_one, Real.rpow_one, one_div_one, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, m] using hh
        have hlt : (m : ℝ) * (e / (4 * (m : ℝ))) < e := by
          field_simp [hmreal.ne']
          nlinarith
        exact hsum.trans_lt hlt
      obtain ⟨z, hz, hzc⟩ := hsub hw1
      refine ⟨z, hz, ?_⟩
      apply PiLp.ext
      intro j
      have hcoord : dist z (c j) = w j := by
        have hj := congrArg (fun u : PiLp 1 (fun _ : Fin (n + 1) => ℝ) => u j) hzc
        simpa only [distanceCoordinates_apply, w1, PiLp.toLp_apply] using hj
      simp only [distanceCoordinates_apply, hcoord]
    have hlip : LipschitzWith (NNReal.sqrt (Fintype.card (Fin (n + 1))))
        (distanceCoordinates 2 c) :=
      lipschitzWith_distanceCoordinates_two c
    have hKpos : (0 : ℝ≥0) < NNReal.sqrt (Fintype.card (Fin (n + 1))) := by
      exact NNReal.sqrt_pos_of_pos (by simp)
    have hvol := (cube_le_normalizedHausdorffMeasure (n := n + 1)
      (K := NNReal.sqrt (Fintype.card (Fin (n + 1))))
      hlip.lipschitzOnWith hKpos (v := distanceCoordinates 2 c y) hcube)
    have hsqrt : (0 : ℝ) < Real.sqrt (Fintype.card (Fin (n + 1)) : ℝ) :=
      Real.sqrt_pos.mpr (by positivity)
    have hKcoe : ((NNReal.sqrt (Fintype.card (Fin (n + 1))) : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (Real.sqrt (Fintype.card (Fin (n + 1)) : ℝ)) := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt]
      norm_num
    have hscale : 2 * (e / (4 * (m : ℝ))) = e / (2 * (m : ℝ)) := by
      field_simp [hmreal.ne']
      ring
    rw [hscale, hKcoe, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_pow hsqrt.le, ← ENNReal.ofReal_div_of_pos (pow_pos hsqrt m)] at hvol
    have hmono : normalizedHausdorffMeasure m (ball y r) ≤
        normalizedHausdorffMeasure (n + 1) (ball (p i) 2) := by
      apply measure_mono
      intro w hw
      have hw' := mem_ball.mp hw
      rw [mem_ball]
      have ht := dist_triangle w y (p i)
      linarith
    exact hvol.trans (by simpa only [m] using hmono)

theorem dimH_le_of_vanishing_normalizedHausdorffMeasure {n : ℕ}
    (h : PointedGHConverges p q)
    (hcurves : ∀ i, ∀ a b : X i, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X i, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + η))
    (hcompare : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop, Comparison.fourPointComparison 1 (ball (p i) R))
    (hcomp : Comparison.fourPointComparison 0 (univ : Set Y))
    (hdim : dimH (univ : Set Y) ≤ n + 1)
    (hvolume : Tendsto (fun i => normalizedHausdorffMeasure (n + 1) (ball (p i) 2)) atTop (𝓝 0)) :
    dimH (univ : Set Y) ≤ n := by
  by_contra hfail
  obtain ⟨v, hv, hbound⟩ := eventually_normalizedHausdorffMeasure_ball_lower_bound_of_dimH
    h hcurves hcompare hcomp (lt_of_not_ge hfail) hdim
  have hsmall := hvolume.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hv))
  obtain ⟨i, hi, hj⟩ := (hbound.and hsmall).exists
  exact (not_lt_of_ge hi) hj

theorem dimH_le_two_of_vanishing_normalizedHausdorffMeasure
    (h : PointedGHConverges p q)
    (hcurves : ∀ i, ∀ a b : X i, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X i, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + η))
    (hcompare : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop, Comparison.fourPointComparison 1 (ball (p i) R))
    (hcomp : Comparison.fourPointComparison 0 (univ : Set Y))
    (hdim : dimH (univ : Set Y) ≤ 3)
    (hvolume : Tendsto (fun i => normalizedHausdorffMeasure 3 (ball (p i) 2)) atTop (𝓝 0)) :
    dimH (univ : Set Y) ≤ 2 := by
  have hdim' : dimH (univ : Set Y) ≤ (2 : ℕ) + 1 := by
    norm_num
    exact hdim
  have hvolume' : Tendsto (fun i => normalizedHausdorffMeasure ((2 : ℕ) + 1) (ball (p i) 2))
      atTop (𝓝 0) := by
    simpa only [show (2 : ℕ) + 1 = 3 by norm_num] using hvolume
  exact dimH_le_of_vanishing_normalizedHausdorffMeasure (n := 2)
    h hcurves hcompare hcomp hdim' hvolume'

end DifferentialGeometry.Geometry.Metric.Approximation.PointedGHConverges
