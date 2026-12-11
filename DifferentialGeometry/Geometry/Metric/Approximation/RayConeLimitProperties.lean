module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import DifferentialGeometry.Geometry.Metric.Approximation.RayConeAtInfinity
public import DifferentialGeometry.Geometry.Metric.Approximation.RayConeAtInfinityApplications
public import DifferentialGeometry.Geometry.Metric.Approximation.ScaledSplittingRankBounds
public import DifferentialGeometry.Topology.MetricSpace.GeodesicMidpoint

public section

set_option autoImplicit false

noncomputable section

open Set Filter Metric
open scoped NNReal Topology

namespace DifferentialGeometry.Geometry.Metric.Approximation

open DifferentialGeometry.Geometry.Comparison.Toponogov

universe u

theorem fourPointComparison_zero_of_tendsto_mul_dist {ι Z X C : Type*} [MetricSpace X]
    [MetricSpace C] {l : Filter ι} [l.NeBot] (hX : Comparison.fourPointComparison 0 (univ : Set X))
    {π : Z → C} (hπ : Function.Surjective π) (P : ι → Z → X) {lam : ι → ℝ}
    (hlam : ∀ i, 0 < lam i)
    (hlim : ∀ z w, Tendsto (fun i => lam i * dist (P i z) (P i w)) l (𝓝 (dist (π z) (π w)))) :
    Comparison.fourPointComparison 0 (univ : Set C) := by
  intro x _ a _ b _ c _ hax hbx hcx
  obtain ⟨zx, rfl⟩ := hπ x
  obtain ⟨za, rfl⟩ := hπ a
  obtain ⟨zb, rfl⟩ := hπ b
  obtain ⟨zc, rfl⟩ := hπ c
  have hxa := dist_pos.mpr hax.symm
  have hxb := dist_pos.mpr hbx.symm
  have hxc := dist_pos.mpr hcx.symm
  have hev : ∀ᶠ i in l,
      comparisonAngle (lam i * dist (P i zx) (P i za)) (lam i * dist (P i zx) (P i zb))
          (lam i * dist (P i za) (P i zb)) +
        comparisonAngle (lam i * dist (P i zx) (P i zb)) (lam i * dist (P i zx) (P i zc))
          (lam i * dist (P i zb) (P i zc)) +
        comparisonAngle (lam i * dist (P i zx) (P i zc)) (lam i * dist (P i zx) (P i za))
          (lam i * dist (P i zc) (P i za)) ≤ 2 * Real.pi := by
    filter_upwards [(hlim zx za).eventually (Ioi_mem_nhds hxa),
      (hlim zx zb).eventually (Ioi_mem_nhds hxb),
      (hlim zx zc).eventually (Ioi_mem_nhds hxc)] with i h1 h2 h3
    have hne (w : Z) (hw : 0 < lam i * dist (P i zx) (P i w)) : P i w ≠ P i zx := by
      intro h
      rw [h, dist_self, mul_zero] at hw
      exact lt_irrefl 0 hw
    have h := hX (P i zx) (mem_univ _) (P i za) (mem_univ _) (P i zb) (mem_univ _) (P i zc)
      (mem_univ _) (hne za h1) (hne zb h2) (hne zc h3)
    simp only [Comparison.comparisonAngleNegCurvature_zero] at h
    rw [comparisonAngle_scale _ _ _ (hlam i), comparisonAngle_scale _ _ _ (hlam i),
      comparisonAngle_scale _ _ _ (hlam i)]
    exact h
  have hang (v w : Z) (hv : 0 < dist (π zx) (π v)) (hw : 0 < dist (π zx) (π w)) :
      Tendsto (fun i => comparisonAngle (lam i * dist (P i zx) (P i v))
          (lam i * dist (P i zx) (P i w)) (lam i * dist (P i v) (P i w))) l
        (𝓝 (comparisonAngle (dist (π zx) (π v)) (dist (π zx) (π w)) (dist (π v) (π w)))) := by
    have h := Comparison.tendsto_comparisonAngleNegCurvature_zero (κ := fun _ => (0 : ℝ)) tendsto_const_nhds
      (hlim zx v) (hlim zx w) (hlim v w) (Eventually.of_forall fun _ => le_refl 0) hv hw
    simpa only [Comparison.comparisonAngleNegCurvature_zero] using h
  have hsum := ((hang za zb hxa hxb).add (hang zb zc hxb hxc)).add (hang zc za hxc hxa)
  simp only [Comparison.comparisonAngleNegCurvature_zero]
  exact le_of_tendsto hsum hev

variable {Y : Type u} [mY : MetricSpace Y]

theorem fourPointComparison_rayCone (hcomp : Comparison.fourPointComparison 0 (univ : Set Y)) (q : Y) :
    Comparison.fourPointComparison 0 (univ : Set (RayCone hcomp q)) :=
  fourPointComparison_zero_of_tendsto_mul_dist (l := atTop) hcomp (RayCone.surjective_mk hcomp q)
    (fun (n : ℕ) (z : RayConeCarrier q) => z.ray (z.radius * ((n : ℝ≥0) + 1)))
    (lam := fun n : ℕ => ((n : ℝ) + 1)⁻¹) (fun n => by positivity)
    (fun z w => (tendsto_rayConeApprox_dist hcomp q z w).congr fun n => by
      rw [rayConeApprox_dist, div_eq_inv_mul])

theorem rayConeProj_one_surjective (hcomp : Comparison.fourPointComparison 0 (univ : Set Y)) (q : Y) :
    Function.Surjective (rayConeProj hcomp 1 (q := q)) := by
  intro z
  obtain ⟨⟨σ, hσ, b⟩, rfl⟩ := RayCone.surjective_mk hcomp q z
  exact ⟨⟨σ b, mem_rayUnion hσ b⟩, by rw [rayConeProj_mk_of_ray, one_mul]⟩

theorem lipschitzWith_rayConeProj (hcomp : Comparison.fourPointComparison 0 (univ : Set Y)) (q : Y)
    (c : ℝ≥0) : LipschitzWith c (rayConeProj hcomp c (q := q)) :=
  LipschitzWith.of_dist_le_mul fun x y => dist_rayConeProj_le hcomp c x y

theorem dimH_univ_rayCone_le_rayUnion (hcomp : Comparison.fourPointComparison 0 (univ : Set Y)) (q : Y) :
    dimH (univ : Set (RayCone hcomp q)) ≤ dimH (rayUnion q) := by
  rw [← (rayConeProj_one_surjective hcomp q).range_eq]
  calc dimH (range (rayConeProj hcomp 1 (q := q))) ≤ dimH (univ : Set (rayUnion q)) :=
        (lipschitzWith_rayConeProj hcomp q 1).dimH_range_le
    _ = dimH (rayUnion q) := by
        rw [← isometry_subtype_coe.dimH_image, image_univ, Subtype.range_coe]

theorem dimH_univ_rayCone_le (hcomp : Comparison.fourPointComparison 0 (univ : Set Y)) (q : Y) :
    dimH (univ : Set (RayCone hcomp q)) ≤ dimH (univ : Set Y) :=
  (dimH_univ_rayCone_le_rayUnion hcomp q).trans (dimH_mono (subset_univ _))

theorem _root_.DifferentialGeometry.Geometry.Metric.RayCone.exists_approx_midpoint (hcomp : Comparison.fourPointComparison 0 (univ : Set Y))
    [ProperSpace Y]
    (hsegments : ∀ a b : Y, ∃ f : Icc (0 : ℝ) 1 → Y, Continuous f ∧
      f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t)
    (q : Y) (x y : RayCone hcomp q) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : RayCone hcomp q, dist x z ≤ dist x y / 2 + ε ∧ dist y z ≤ dist x y / 2 + ε := by
  obtain ⟨⟨γ, hγ, a⟩, rfl⟩ := RayCone.surjective_mk hcomp q x
  obtain ⟨⟨σ, hσ, b⟩, rfl⟩ := RayCone.surjective_mk hcomp q y
  set D : ℝ := dist (RayCone.mk hcomp ⟨γ, hγ, a⟩) (RayCone.mk hcomp ⟨σ, hσ, b⟩) with hD
  have hD0 : 0 ≤ D := dist_nonneg
  have ha0 : (0 : ℝ) ≤ a := a.2
  have hb0 : (0 : ℝ) ≤ b := b.2
  set K : ℝ := a + b + D + ε with hK
  have hKpos : 0 < K := by rw [hK]; linarith
  set η : ℝ := ε / (2 * K) with hη
  have hηpos : 0 < η := by rw [hη]; positivity
  have hηK : η * K = ε / 2 := by rw [hη]; field_simp
  obtain ⟨r₀, hr₀⟩ := Comparison.exists_ray_near hcomp hsegments q hηpos
  set r : ℝ := max r₀ 0 with hr
  have hr0 : 0 ≤ r := le_max_right _ _
  have hr₀r : r₀ ≤ r := le_max_left _ _
  have hlim : Tendsto (fun t : ℝ≥0 => dist (γ (a * t)) (σ (b * t)) / (t : ℝ)) atTop (𝓝 D) :=
    Comparison.tendsto_dist_mul_div_of_ray hcomp hγ hσ a b
  obtain ⟨t, hLt, htr, htpos⟩ : ∃ t : ℝ≥0, dist (γ (a * t)) (σ (b * t)) / (t : ℝ) < D + ε ∧
      (⟨2 * r / ε, div_nonneg (mul_nonneg zero_le_two hr0) hε.le⟩ : ℝ≥0) ≤ t ∧ 0 < t :=
    ((hlim.eventually (gt_mem_nhds (by linarith : D < D + ε))).and
      ((eventually_ge_atTop _).and (eventually_gt_atTop 0))).exists
  have htR : (0 : ℝ) < t := htpos
  have hL : dist (γ (a * t)) (σ (b * t)) < D * t + ε * t := by
    rw [div_lt_iff₀ htR] at hLt
    linarith
  have htr' : 2 * r ≤ ε * t := by
    have h : 2 * r / ε ≤ t := htr
    rw [div_le_iff₀ hε] at h
    linarith
  obtain ⟨f, -, hf0, hf1, hfd⟩ := hsegments (γ (a * t)) (σ (b * t))
  set L : ℝ := dist (γ (a * t)) (σ (b * t)) with hLdef
  set m : Y := f ⟨1 / 2, by norm_num⟩ with hm
  have hum : dist (γ (a * t)) m = L / 2 := by
    have h := hfd ⟨0, by norm_num⟩ ⟨1 / 2, by norm_num⟩
    rw [hf0, Subtype.dist_eq, Real.dist_eq] at h
    rw [h]
    norm_num
    ring
  have hmv : dist m (σ (b * t)) = L / 2 := by
    have h := hfd ⟨1 / 2, by norm_num⟩ ⟨1, by norm_num⟩
    rw [hf1, Subtype.dist_eq, Real.dist_eq] at h
    rw [h]
    norm_num
    ring
  have hqu : dist q (γ (a * t)) = a * t := by rw [Comparison.dist_of_ray hγ, NNReal.coe_mul]
  have hqv : dist q (σ (b * t)) = b * t := by rw [Comparison.dist_of_ray hσ, NNReal.coe_mul]
  set s : ℝ := dist q m with hs
  have hsu : s ≤ a * t + L / 2 := by
    have h := dist_triangle q (γ (a * t)) m
    linarith
  have hsv : s ≤ b * t + L / 2 := by
    have h := dist_triangle q (σ (b * t)) m
    rw [dist_comm (σ (b * t)) m] at h
    linarith
  have hus : a * t ≤ s + L / 2 := by
    have h := dist_triangle q m (γ (a * t))
    rw [dist_comm m (γ (a * t))] at h
    linarith
  have hvs : b * t ≤ s + L / 2 := by
    have h := dist_triangle q m (σ (b * t))
    linarith
  have hat0 : 0 ≤ (a : ℝ) * t := mul_nonneg ha0 htR.le
  have hbt0 : 0 ≤ (b : ℝ) * t := mul_nonneg hb0 htR.le
  have hDt0 : 0 ≤ D * t := mul_nonneg hD0 htR.le
  have hεt0 : 0 ≤ ε * t := mul_nonneg hε.le htR.le
  have htK : t * K = a * t + b * t + D * t + ε * t := by rw [hK]; ring
  have hηtK : η * (t * K) = ε / 2 * t := by rw [← hηK]; ring
  by_cases hfar : r₀ ≤ s
  · obtain ⟨τ, hτ, hclose⟩ := hr₀ m hfar
    set s' : ℝ≥0 := ⟨s, dist_nonneg⟩ with hs'
    have hsK : s ≤ t * K := by linarith
    have hηs : η * s ≤ η * (t * K) := mul_le_mul_of_nonneg_left hsK hηpos.le
    have h3 : dist m (τ s') ≤ η * s := hclose
    refine ⟨RayCone.mk hcomp ⟨τ, hτ, t⁻¹ * s'⟩, ?_, ?_⟩
    · have hca : t⁻¹ * (a * t) = a := by
        rw [mul_comm a t, ← mul_assoc, inv_mul_cancel₀ htpos.ne', one_mul]
      have h := rayConeDist_mk_mul_le hcomp hγ hτ t⁻¹ (a * t) s'
      rw [hca] at h
      change rayConeDist q _ _ ≤ D / 2 + ε
      calc _ ≤ ((t⁻¹ : ℝ≥0) : ℝ) * dist (γ (a * t)) (τ s') := h
        _ ≤ (t : ℝ)⁻¹ * ((D / 2 + ε) * t) := by
          rw [NNReal.coe_inv]
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr htR.le)
          have h2 := dist_triangle (γ (a * t)) m (τ s')
          linarith
        _ = D / 2 + ε := by field_simp
    · have hcb : t⁻¹ * (b * t) = b := by
        rw [mul_comm b t, ← mul_assoc, inv_mul_cancel₀ htpos.ne', one_mul]
      have h := rayConeDist_mk_mul_le hcomp hσ hτ t⁻¹ (b * t) s'
      rw [hcb] at h
      change rayConeDist q _ _ ≤ D / 2 + ε
      calc _ ≤ ((t⁻¹ : ℝ≥0) : ℝ) * dist (σ (b * t)) (τ s') := h
        _ ≤ (t : ℝ)⁻¹ * ((D / 2 + ε) * t) := by
          rw [NNReal.coe_inv]
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr htR.le)
          have h2 := dist_triangle (σ (b * t)) m (τ s')
          rw [dist_comm (σ (b * t)) m] at h2
          linarith
        _ = D / 2 + ε := by field_simp
  · push Not at hfar
    refine ⟨RayCone.mk hcomp ⟨γ, hγ, 0⟩, ?_, ?_⟩
    · change rayConeDist q _ _ ≤ D / 2 + ε
      rw [rayConeDist_zero_right q _ _ rfl]
      have h : (a : ℝ) * t < (D / 2 + ε) * t := by linarith
      exact (lt_of_mul_lt_mul_right h htR.le).le
    · change rayConeDist q _ _ ≤ D / 2 + ε
      rw [rayConeDist_zero_right q _ _ rfl]
      have h : (b : ℝ) * t < (D / 2 + ε) * t := by linarith
      exact (lt_of_mul_lt_mul_right h htR.le).le

theorem rayCone_segments (hcomp : Comparison.fourPointComparison 0 (univ : Set Y)) [ProperSpace Y]
    (hsegments : ∀ a b : Y, ∃ f : Icc (0 : ℝ) 1 → Y, Continuous f ∧
      f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t)
    (q : Y) :
    ∀ a b : RayCone hcomp q, ∃ f : Icc (0 : ℝ) 1 → RayCone hcomp q, Continuous f ∧
      f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t := by
  have := properSpace_rayCone hcomp q
  exact Metric.exists_metric_segment_of_approximate_midpoints
    fun x y ε hε => RayCone.exists_approx_midpoint hcomp hsegments q x y hε

theorem exists_cone_at_infinity_package_of_fourPointComparison_zero
    {Y : Type u} [mY : MetricSpace Y] [ProperSpace Y]
    (hcomp : Comparison.fourPointComparison 0 (univ : Set Y))
    (hsegments : ∀ a b : Y, ∃ f : Icc (0 : ℝ) 1 → Y, Continuous f ∧
      f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t)
    (q : Y) :
    ∃ (C : Type u) (mC : MetricSpace C) (o : C), Nonempty (RadialConeData o) ∧
      ProperSpace C ∧ CompleteSpace C ∧
      (∀ a b : C, ∃ f : Icc (0 : ℝ) 1 → C, Continuous f ∧
        f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
        ∀ s t, dist (f s) (f t) = dist a b * dist s t) ∧
      Comparison.fourPointComparison 0 (univ : Set C) ∧ dimH (univ : Set C) ≤ dimH (univ : Set Y) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ R₀ : ℝ, ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
        Nonempty (@KleinerLottApproximation.KleinerLottApprox Y C (mY.rescale R⁻¹ (inv_pos.mpr hR)) mC q o ε) := by
  by_cases hb : Bornology.IsBounded (univ : Set Y)
  · refine ⟨PUnit, inferInstance, PUnit.unit, ⟨RadialConeData.punit⟩, inferInstance,
      inferInstance, fun a b => ⟨fun _ => a, continuous_const, rfl, Subsingleton.elim _ _,
        fun s t => by rw [Subsingleton.elim a b, dist_self, zero_mul]⟩,
      fun x _ a _ _ _ _ _ hax _ _ => (hax (Subsingleton.elim a x)).elim, ?_,
      fun ε hε hε1 => exists_kleinerLottApprox_rescale_point_of_isBounded q hb hε hε1⟩
    rw [dimH_subsingleton subsingleton_univ]
    exact zero_le
  · obtain ⟨r₀, hr₀⟩ := Comparison.exists_ray_near hcomp hsegments q (η := 1) one_pos
    obtain ⟨x, hx⟩ : ∃ x : Y, r₀ ≤ dist q x := by
      by_contra h
      push Not at h
      exact hb ((isBounded_closedBall (x := q) (r := r₀)).subset fun x _ => by
        rw [mem_closedBall, dist_comm]
        exact (h x).le)
    obtain ⟨γ₀, hγ₀, -⟩ := hr₀ x hx
    have := properSpace_rayCone hcomp q
    exact ⟨RayCone hcomp q, inferInstance, rayConeApex hcomp hγ₀, ⟨rayConeRadialData hcomp hγ₀⟩,
      inferInstance, inferInstance, rayCone_segments hcomp hsegments q,
      fourPointComparison_rayCone hcomp q, dimH_univ_rayCone_le hcomp q,
      fun ε hε hε1 => exists_kleinerLottApprox_rayCone hcomp hsegments hγ₀ hε hε1⟩

theorem exists_cone_at_infinity_of_cone_at_infinity
    {Y : Type u} [mY : MetricSpace Y] [ProperSpace Y]
    (hcomp : Comparison.fourPointComparison 0 (univ : Set Y))
    (hsegments : ∀ a b : Y, ∃ f : Icc (0 : ℝ) 1 → Y, Continuous f ∧
      f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t)
    (q : Y) :
    ∃ (C : Type u) (mC : MetricSpace C) (o : C),
      (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ R₀ : ℝ, ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
        Nonempty (@KleinerLottApproximation.KleinerLottApprox Y C (mY.rescale R⁻¹ (inv_pos.mpr hR)) mC q o ε)) ∧
      ∃ (C' : Type u) (mC' : MetricSpace C') (o' : C'), Nonempty (RadialConeData o') ∧
        ProperSpace C' ∧
        ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ R₀ : ℝ, ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
          Nonempty (@KleinerLottApproximation.KleinerLottApprox C C' (mC.rescale R⁻¹ (inv_pos.mpr hR)) mC' o o' ε) := by
  obtain ⟨C, mC, o, -, hCp, -, hCseg, hCcomp, -, hK⟩ :=
    exists_cone_at_infinity_package_of_fourPointComparison_zero hcomp hsegments q
  exact ⟨C, mC, o, hK, exists_cone_at_infinity_of_fourPointComparison_zero hCcomp hCseg o⟩

theorem exists_cone_at_infinity_package_of_innerProductSpace {V : Type u}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (q : V) :
    ∃ (C : Type u) (mC : MetricSpace C) (o : C), Nonempty (RadialConeData o) ∧
      ProperSpace C ∧ CompleteSpace C ∧
      (∀ a b : C, ∃ f : Icc (0 : ℝ) 1 → C, Continuous f ∧
        f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
        ∀ s t, dist (f s) (f t) = dist a b * dist s t) ∧
      Comparison.fourPointComparison 0 (univ : Set C) ∧ dimH (univ : Set C) ≤ Module.finrank ℝ V ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ R₀ : ℝ, ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
        Nonempty (@KleinerLottApproximation.KleinerLottApprox V C ((inferInstance : MetricSpace V).rescale R⁻¹
          (inv_pos.mpr hR)) mC q o ε) := by
  obtain ⟨C, mC, o, hH, hp, hc, hseg, hcompC, hdim, hK⟩ :=
    exists_cone_at_infinity_package_of_fourPointComparison_zero
      Comparison.fourPointComparison_zero_of_innerProductSpace exists_affine_segment q
  exact ⟨C, mC, o, hH, hp, hc, hseg, hcompC, hdim.trans (Real.dimH_univ_eq_finrank V).le, hK⟩

theorem exists_eventually_scaledSplittingRank_le_two_of_dimH_le_two :
    ∃ η : ℝ, 0 < η ∧ ∀ (Y : Type u) [mY : MetricSpace Y] [ProperSpace Y],
      Comparison.fourPointComparison 0 (univ : Set Y) →
      (∀ a b : Y, ∃ f : Icc (0 : ℝ) 1 → Y, Continuous f ∧
        f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
        ∀ s t, dist (f s) (f t) = dist a b * dist s t) →
      dimH (univ : Set Y) ≤ 2 → ∀ (q : Y) (β : ℕ → ℝ), β 3 ≤ η →
        ∃ R₀ : ℝ, ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
          @SplittingRankStrata.scaledSplittingRank.{u, u} Y mY (fun _ => R)
            (fun _ => hR) β q ≤ 2 := by
  obtain ⟨η, hη, hη10, hex⟩ :=
    exists_uniform_scaled_rank_bound_of_model.{u, u}
  refine ⟨η, hη, fun Y mY _ hcomp hseg hdim q β hβ => ?_⟩
  obtain ⟨C, mC, o, -, -, hCc, hCseg, hCcomp, hCdim, hK⟩ :=
    exists_cone_at_infinity_package_of_fourPointComparison_zero hcomp hseg q
  obtain ⟨R₀, hR₀⟩ := hK η hη (by linarith)
  refine ⟨R₀, fun R hR hRR => ?_⟩
  obtain ⟨f⟩ := hR₀ R hR hRR
  exact @hex Y mY (fun _ => R) (fun _ => hR) q C mC hCc o hCseg (hCdim.trans hdim) hCcomp η β
    le_rfl hβ f

end DifferentialGeometry.Geometry.Metric.Approximation
