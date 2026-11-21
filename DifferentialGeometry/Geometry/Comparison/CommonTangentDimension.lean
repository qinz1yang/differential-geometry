module

public import DifferentialGeometry.Geometry.Comparison.CenteredPairedChart
public import DifferentialGeometry.Geometry.Comparison.IntrinsicLocalComparison
public import DifferentialGeometry.Geometry.Comparison.IntrinsicLogDimension
public import DifferentialGeometry.Geometry.Comparison.TangentDimension
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import all DifferentialGeometry.Geometry.Comparison.EightRadialContraction
import all DifferentialGeometry.Geometry.Comparison.IntrinsicLogDimension

@[expose] public section

set_option autoImplicit false

open Set Metric

section
set_option autoImplicit false

open Set Metric Real

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X : Type*} [MetricSpace X] [CompleteSpace X]
variable (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
  ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
    eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
variable (p : X) {R : ℝ} (hR : 0 < R)
variable [LocallyCompactSpace (ball p (8 * R))]

include hcurves hR

theorem dimH_closedBall_le_dimH_ball_of_intrinsic_8_buffer
    (hlocal : ∀ z : ball p (8 * R), ∃ Ω : Set (ball p (8 * R)),
  @IsOpen (ball p (8 * R))
    (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)).toUniformSpace.toTopologicalSpace Ω ∧
  @fourPointComparison (ball p (8 * R))
    (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)) 1 Ω ∧ z ∈ Ω)
    {q : X} (hq : q ∈ ball p (R / 2)) {r : ℝ} (hr : 0 < r) :
    dimH (closedBall p R) ≤ dimH (ball q r) := by
  let δ : ℝ := min R r / 2
  have hδpos : 0 < δ := half_pos (lt_min hR hr)
  have hδR : δ < R := (div_le_div_of_nonneg_right (min_le_left R r) (by norm_num)).trans_lt
    (half_lt_self hR)
  have hδr : δ ≤ r := (div_le_div_of_nonneg_right (min_le_right R r) (by norm_num)).trans
    (half_le_self hr.le)
  obtain ⟨f, hfball, hfd⟩ := exists_radial_contraction_of_intrinsic_8_buffer
    hcurves p hR hlocal hq ⟨hδpos, hδR⟩
  have hsinh : 0 < sinh (2 * R) := sinh_pos_iff.mpr (by positivity)
  have hanti : AntilipschitzWith (NNReal.mk (sinh (2 * R) / δ) (by positivity)) f := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    change dist x.val y.val ≤ (sinh (2 * R) / δ) * dist (f x) (f y)
    have h := mul_le_mul_of_nonneg_left (hfd x y)
      (div_nonneg hsinh.le hδpos.le)
    have he : (sinh (2 * R) / δ) * ((δ / sinh (2 * R)) * dist x.val y.val) =
        dist x.val y.val := by field_simp
    rwa [he] at h
  have himage : f '' (univ : Set (closedBall p R)) ⊆ ball q r := by
    rintro _ ⟨x, _, rfl⟩
    exact (hfball x).trans_le hδr
  have h := (hanti.le_dimH_image (univ : Set (closedBall p R))).trans (dimH_mono himage)
  rw [← isometry_subtype_coe.dimH_image (univ : Set (closedBall p R))] at h
  simpa only [image_univ, Subtype.range_coe_subtype, ofPred_mem_eq] using h

end DifferentialGeometry.Geometry.Comparison.Toponogov
end

section
set_option autoImplicit false

open Set Metric Real
open scoped NNReal Topology

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_ball_dimH_eq_nat_near_of_local_comparison
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nontrivial X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    {U : Set X} (hU : IsOpen U) {n : ℕ} (hn : 1 ≤ n) (hdim : dimH U ≤ n)
    {p : X} (hp : p ∈ U)
    (hlocal : ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison 1 Ω ∧ p ∈ Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ ∃ q ∈ U ∩ ball p ε,
      ∃ r : ℝ, 0 < r ∧ ball q r ⊆ U ∩ ball p ε ∧ dimH (ball q r) = m := by
  obtain ⟨Ω, hΩ, hcomp, hpΩ⟩ := hlocal
  let V := Ω ∩ (U ∩ ball p ε)
  have hV : IsOpen V := hΩ.inter (hU.inter isOpen_ball)
  have hVsub : V ⊆ U ∩ ball p ε := inter_subset_right
  have hcompV : fourPointComparison 1 V := hcomp.mono inter_subset_left
  have hpV : p ∈ V := ⟨hpΩ, hp, mem_ball_self hε⟩
  have hdimV : dimH V ≤ n := (dimH_mono (hVsub.trans inter_subset_left)).trans hdim
  obtain ⟨m, hm1, hmn, q, hq, a, _, r, hr, hBr, W, hW, e, _, _, hlo, hhi⟩ :=
    exists_centered_distance_chart_in_open_set hcurves hcompV (Subset.refl V) hV ⟨p, hpV⟩
      (fun z _ => ⟨1, zero_lt_one, isClosed_closedBall.isComplete⟩) hn hdimV
  let F : ball q r → PiLp 2 (fun _ : Fin m => ℝ) := fun z => (e z).val
  let D : ℝ≥0 := ⟨pairedChartDistortion n, (pairedChartDistortion_pos n).le⟩
  have hLip : LipschitzWith D F := LipschitzWith.of_dist_le_mul hhi
  have hAnti : AntilipschitzWith D F := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    change dist x y ≤ pairedChartDistortion n * dist (e x) (e y)
    have hh := mul_le_mul_of_nonneg_left (hlo x y) (pairedChartDistortion_pos n).le
    simpa only [F, D, NNReal.coe_mk, Subtype.dist_eq, ← mul_assoc,
      mul_inv_cancel₀ (pairedChartDistortion_pos n).ne', one_mul] using hh
  have himage : F '' (univ : Set (ball q r)) = W := by
    rw [image_univ]
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact (e x).property
    · intro hz
      obtain ⟨x, hx⟩ := e.surjective ⟨z, hz⟩
      exact ⟨x, congrArg Subtype.val hx⟩
  have hsource : dimH (univ : Set (ball q r)) = dimH (ball q r) := by
    simpa only [image_univ, Subtype.range_coe] using
      (isometry_subtype_coe.dimH_image (univ : Set (ball q r))).symm
  have heq : dimH (ball q r) = dimH W := by
    apply le_antisymm
    · simpa only [himage, hsource] using hAnti.le_dimH_image (univ : Set (ball q r))
    · simpa only [himage, hsource] using hLip.dimH_image_le (univ : Set (ball q r))
  refine ⟨m, hm1, hmn, q, hVsub hq, r, hr, hBr.trans hVsub, heq.trans ?_⟩
  have hdW := Real.dimH_of_mem_nhds (hW.mem_nhds (e ⟨q, mem_ball_self hr⟩).property)
  simpa using hdW

theorem exists_ball_dimH_eq_nat_near_of_intrinsic_local_comparison
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nontrivial X]
    (hcurves : ∀ a b : X, ∀ η : ℝ, 0 < η →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + η))
    (o : X) {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    {n : ℕ} (hn : 1 ≤ n) (hdim : dimH (ball o L) ≤ n)
    (hlocal : ∃ Ω : Set (ball o L),
      @IsOpen (ball o L) (intrinsicBallMetricSpace hcurves o hL).toUniformSpace.toTopologicalSpace Ω ∧
      @fourPointComparison (ball o L) (intrinsicBallMetricSpace hcurves o hL) 1 Ω ∧
      (⟨o, mem_ball_self hL⟩ : ball o L) ∈ Ω) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ ∃ q ∈ ball o L ∩ ball o ε,
      ∃ r : ℝ, 0 < r ∧ ball q r ⊆ ball o L ∩ ball o ε ∧ dimH (ball q r) = m := by
  exact exists_ball_dimH_eq_nat_near_of_local_comparison hcurves isOpen_ball hn hdim
    (mem_ball_self hL)
    ((exists_local_fourPointComparison_intrinsicBall_iff hcurves o hL
      ⟨o, mem_ball_self hL⟩).mp hlocal) hε

end DifferentialGeometry.Geometry.Comparison.Toponogov
end

section
set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_local_integer_dimH_of_intrinsic_eight_comparison_and_dimH
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (p : X) {R : ℝ} (hR : 0 < R) {n : ℕ}
    (hdim : dimH (ball p (8 * R)) ≤ n)
    (hlocal : ∀ z : ball p (8 * R), ∃ Ω : Set (ball p (8 * R)),
      @IsOpen (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)).toUniformSpace.toTopologicalSpace Ω ∧
      @fourPointComparison (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)) 1 Ω ∧ z ∈ Ω) :
    ∃ m : ℕ, m ≤ n ∧ dimH (closedBall p R) = m ∧
      ∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ ball p (R / 2) → dimH V = m := by
  rcases subsingleton_or_nontrivial X with hsub | hnontrivial
  · have hz (V : Set X) : dimH V = 0 :=
      Set.Subsingleton.dimH_zero (fun _ _ _ _ => Subsingleton.elim _ _)
    refine ⟨0, Nat.zero_le n, by simpa only [Nat.cast_zero] using hz _, ?_⟩
    intro V _ _ _
    simpa only [Nat.cast_zero] using hz V
  · let : LocallyCompactSpace (ball p (8 * R)) :=
      locallyCompactSpace_ball_of_intrinsic_local_comparison_and_dimH hcurves p
        (by positivity : 0 < 8 * R) hdim hlocal
    have hdim' : dimH (ball p (8 * R)) ≤ n + 1 :=
      hdim.trans (by exact_mod_cast Nat.le_succ n)
    obtain ⟨m, _, _, q, hq, r, hr, hBr, hchart⟩ :=
      exists_ball_dimH_eq_nat_near_of_intrinsic_local_comparison hcurves p
        (L := 8 * R) (ε := R / 2) (by positivity) (half_pos hR)
        (n := n + 1) (by omega) (by simpa only [Nat.cast_add, Nat.cast_one] using hdim')
        (hlocal ⟨p, mem_ball_self (by positivity)⟩)
    have hhalf : ball p (R / 2) ⊆ closedBall p R := by
      intro x hx
      change dist x p ≤ R
      have hh : dist x p < R / 2 := hx
      linarith
    have hupper : dimH (closedBall p R) ≤ m :=
      (dimH_closedBall_le_dimH_ball_of_intrinsic_8_buffer
        hcurves p hR hlocal hq.2 hr).trans_eq hchart
    have hlower : (m : ENNReal) ≤ dimH (closedBall p R) := by
      rw [← hchart]
      exact dimH_mono (hBr.trans (inter_subset_right.trans hhalf))
    have heq : dimH (closedBall p R) = m := le_antisymm hupper hlower
    have hm : m ≤ n := by
      have houter : closedBall p R ⊆ ball p (8 * R) := by
        intro x hx
        change dist x p < 8 * R
        have hh : dist x p ≤ R := hx
        linarith
      have hbound := (dimH_mono houter).trans hdim
      rw [heq] at hbound
      exact_mod_cast hbound
    refine ⟨m, hm, heq, ?_⟩
    intro V hV hVne hVhalf
    obtain ⟨z, hz⟩ := hVne
    obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hV z hz
    apply le_antisymm
    · exact (dimH_mono (hVhalf.trans hhalf)).trans_eq heq
    · rw [← heq]
      exact (dimH_closedBall_le_dimH_ball_of_intrinsic_8_buffer
        hcurves p hR hlocal (hVhalf hz) hs).trans (dimH_mono hsub)

end DifferentialGeometry.Geometry.Comparison.Toponogov
end

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

theorem exists_common_tangent_dimH_of_intrinsic_eight_comparison_and_dimH
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hcurves : ∀ a b : X, ∀ ε : ℝ, 0 < ε →
      ∃ c : unitInterval → X, Continuous c ∧ c 0 = a ∧ c 1 = b ∧
        eVariationOn c univ < ENNReal.ofReal (dist a b + ε))
    (p : X) {R : ℝ} (hR : 0 < R) {n : ℕ}
    (hdim : dimH (ball p (8 * R)) ≤ n)
    (hlocal : ∀ z : ball p (8 * R), ∃ Ω : Set (ball p (8 * R)),
      @IsOpen (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)).toUniformSpace.toTopologicalSpace Ω ∧
      @fourPointComparison (ball p (8 * R))
        (intrinsicBallMetricSpace hcurves p (by positivity : 0 < 8 * R)) 1 Ω ∧ z ∈ Ω) :
    ∃ m : ℕ, m ≤ n ∧ dimH (closedBall p R) = m ∧
      (∀ V : Set X, IsOpen V → V.Nonempty → V ⊆ ball p (R / 2) → dimH V = m) ∧
      ∀ (q : X) (hq : q ∈ ball p (R / 2)),
        letI : HasAnglesAt q := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
          (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal
          (by change dist q p < 8 * R; have hh : dist q p < R / 2 := hq; linarith)
        dimH (univ : Set (TangentCone q)) = m := by
  obtain ⟨m, hmn, hclosed, hopen⟩ :=
    exists_local_integer_dimH_of_intrinsic_eight_comparison_and_dimH hcurves p hR hdim hlocal
  refine ⟨m, hmn, hclosed, hopen, ?_⟩
  intro q hq
  let : HasAnglesAt q := hasAnglesAt_of_intrinsic_ball_local_comparison hcurves p
    (by positivity : 0 < 8 * R) (by norm_num : (0 : ℝ) ≤ 1) hlocal
    (by change dist q p < 8 * R; have hh : dist q p < R / 2 := hq; linarith)
  have hhalf : dimH (ball p (R / 2)) = m :=
    hopen _ isOpen_ball ⟨p, mem_ball_self (half_pos hR)⟩ (Subset.refl _)
  have hlocalHalf : ∀ z ∈ ball p (R / 2),
      ∃ Ω : Set X, IsOpen Ω ∧ fourPointComparison 1 Ω ∧ z ∈ Ω := by
    intro z hz
    have hz8 : z ∈ ball p (8 * R) := by
      change dist z p < 8 * R
      have hh : dist z p < R / 2 := hz
      linarith
    exact (exists_local_fourPointComparison_intrinsicBall_iff hcurves p
      (by positivity : 0 < 8 * R) ⟨z, hz8⟩).mp (hlocal ⟨z, hz8⟩)
  apply le_antisymm
  · exact tangent_dimH_le_of_local_comparison_and_dimH hcurves isOpen_ball
      hhalf.le hlocalHalf hq
  · let : LocallyCompactSpace (ball p (8 * R)) :=
      locallyCompactSpace_ball_of_intrinsic_local_comparison_and_dimH hcurves p
        (by positivity : 0 < 8 * R) hdim hlocal
    rw [← hclosed]
    exact dimH_closedBall_le_tangent_of_intrinsic_8_buffer hcurves p hR hlocal hq

end DifferentialGeometry.Geometry.Comparison.Toponogov
