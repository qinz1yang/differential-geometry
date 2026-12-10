module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Algebra.Order.ToIntervalMod
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.Defs
public import DifferentialGeometry.Geometry.Metric.L2Product
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale

@[expose] public section

noncomputable section

open Metric

namespace DifferentialGeometry.Geometry.Metric.Approximation

protected abbrev Cylinder (Z : Type*) (l : ℝ) := WithLp 2 (Z × AddCircle l)

theorem cylinder_kleinerLottApprox {Z : Type*} (mZ : MetricSpace Z) {l R δ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hδ1 : δ < 1) (hl : 4 * R / δ ≤ l)
    (p : DifferentialGeometry.Geometry.Metric.Approximation.Cylinder Z l) :
    let mC : MetricSpace (DifferentialGeometry.Geometry.Metric.Approximation.Cylinder Z l) := by
      letI := mZ
      exact inferInstance
    let mR : MetricSpace (DifferentialGeometry.Geometry.Metric.Approximation.Cylinder Z l) :=
      mC.rescale R⁻¹ (inv_pos.mpr hR)
    letI : MetricSpace Z := mZ.rescale R⁻¹ (inv_pos.mpr hR)
    Nonempty (@KleinerLottApproximation.KleinerLottApprox (DifferentialGeometry.Geometry.Metric.Approximation.Cylinder Z l)
      (WithLp 2 (ℝ × Z)) mR _ p (WithLp.toLp 2 ((0 : ℝ), p.fst)) δ) := by
  classical
  let mC : MetricSpace (DifferentialGeometry.Geometry.Metric.Approximation.Cylinder Z l) := by
    letI := mZ
    exact inferInstance
  let mR : MetricSpace (DifferentialGeometry.Geometry.Metric.Approximation.Cylinder Z l) :=
    mC.rescale R⁻¹ (inv_pos.mpr hR)
  let mT : MetricSpace Z := mZ.rescale R⁻¹ (inv_pos.mpr hR)
  let mTarget : MetricSpace (WithLp 2 (ℝ × Z)) := by
    letI : MetricSpace Z := mT
    exact inferInstance
  have hfact : Fact (0 < l) := by
    have h : 0 < 4 * R / δ := by positivity
    exact ⟨by linarith⟩
  have hl0 : 0 < l := hfact.out
  let T : DifferentialGeometry.Geometry.Metric.Approximation.Cylinder Z l → ℝ := fun x =>
    (AddCircle.equivIoc (p := l) (hp := hfact) (a := -(l / 2)) (x.snd - p.snd) : ℝ)
  have hTcoe (x : DifferentialGeometry.Geometry.Metric.Approximation.Cylinder Z l) :
      ((T x : ℝ) : AddCircle l) = x.snd - p.snd :=
    AddCircle.coe_equivIoc (p := l) (hp := hfact) (a := -(l / 2)) (y := x.snd - p.snd)
  have hTwindow (x : DifferentialGeometry.Geometry.Metric.Approximation.Cylinder Z l) :
      T x ∈ Set.Ioc (-(l / 2)) (l / 2) := by
    have h := (AddCircle.equivIoc (p := l) (hp := hfact) (a := -(l / 2)) (x.snd - p.snd)).2
    rw [Set.mem_Ioc] at h ⊢
    refine ⟨h.1, ?_⟩
    linarith [h.2]
  have hTabs (x : DifferentialGeometry.Geometry.Metric.Approximation.Cylinder Z l) : |T x| ≤ l / 2 :=
    abs_le.mpr ⟨(hTwindow x).1.le, (hTwindow x).2⟩
  have hTnorm (x : DifferentialGeometry.Geometry.Metric.Approximation.Cylinder Z l) :
      ‖x.snd - p.snd‖ = |T x| := by
    have h := (AddCircle.norm_coe_eq_abs_iff (p := l) hl0.ne' (x := T x)).mpr
      (by simpa [abs_of_pos hl0] using hTabs x)
    rwa [hTcoe x] at h
  have hsrc (a b : DifferentialGeometry.Geometry.Metric.Approximation.Cylinder Z l) :
      @dist _ mC.toDist a b ^ 2 =
        @dist _ mZ.toDist a.fst b.fst ^ 2 + ‖a.snd - b.snd‖ ^ 2 := by
    have h := @WithLp.prod_dist_sq_eq_add_sq Z (AddCircle l) mZ
      (inferInstance : MetricSpace (AddCircle l)) a b
    simpa only [dist_eq_norm] using h
  have htgt (a b : WithLp 2 (ℝ × Z)) :
      @dist _ mTarget.toDist a b ^ 2 =
        (a.fst - b.fst) ^ 2 + (R⁻¹ * @dist _ mZ.toDist a.snd b.snd) ^ 2 := by
    have h := @WithLp.prod_dist_sq_eq_add_sq ℝ Z (inferInstance : MetricSpace ℝ) mT a b
    rw [Real.dist_eq, sq_abs, MetricSpace.rescale_dist mZ R⁻¹ (inv_pos.mpr hR)] at h
    exact h
  have hwin : R * δ⁻¹ ≤ l / 4 := by
    have h4 : 4 * R ≤ l * δ := by
      rw [div_le_iff₀ hδ] at hl
      linarith
    rw [← div_eq_mul_inv, div_le_iff₀ hδ]
    nlinarith
  have hsmall (x : DifferentialGeometry.Geometry.Metric.Approximation.Cylinder Z l)
      (hx : @dist _ mR.toDist x p < δ⁻¹) : |T x| < l / 4 := by
    have h1 : @dist _ mR.toDist x p = R⁻¹ * @dist _ mC.toDist x p :=
      MetricSpace.rescale_dist mC R⁻¹ (inv_pos.mpr hR) x p
    have h2 : @dist _ mC.toDist x p < R * δ⁻¹ := by
      rw [h1] at hx
      have hm := mul_lt_mul_of_pos_left hx hR
      rwa [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at hm
    have h3 : ‖x.snd - p.snd‖ ≤ @dist _ mC.toDist x p := by
      have h := hsrc x p
      have h' : ‖x.snd - p.snd‖ ^ 2 ≤ @dist _ mC.toDist x p ^ 2 := by
        rw [h]
        nlinarith [sq_nonneg (@dist _ mZ.toDist x.fst p.fst)]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _)
        (@dist_nonneg _ mC.toPseudoMetricSpace x p) two_ne_zero).mp h'
    calc |T x| = ‖x.snd - p.snd‖ := (hTnorm x).symm
      _ ≤ @dist _ mC.toDist x p := h3
      _ < R * δ⁻¹ := h2
      _ ≤ l / 4 := hwin
  have hbase : (fun x : DifferentialGeometry.Geometry.Metric.Approximation.Cylinder Z l =>
      WithLp.toLp 2 (R⁻¹ * T x, x.fst)) p =
      WithLp.toLp 2 ((0 : ℝ), p.fst) := by
    have h0 : T p = 0 := by
      have h1 : ((T p : ℝ) : AddCircle l) = 0 := by
        rw [hTcoe p]
        simp
      have h2 : ‖((T p : ℝ) : AddCircle l)‖ = 0 := by rw [h1]; simp
      have h3 : |T p| = 0 := by
        have h4 := (AddCircle.norm_coe_eq_abs_iff (p := l) hl0.ne' (x := T p)).mpr
          (by simpa [abs_of_pos hl0] using hTabs p)
        rw [h4] at h2
        exact h2
      exact abs_eq_zero.mp h3
    simp only [h0, mul_zero]
  refine ⟨{ error_pos := hδ
            error_lt_one := hδ1
            toFun := fun x => WithLp.toLp 2 (R⁻¹ * T x, x.fst)
            basepoint := hbase
            distortion := ?_
            coverage := ?_ }⟩
  · intro x hx x' hx'
    have hxr : @dist _ mR.toDist x p < δ⁻¹ :=
      (@Metric.mem_ball _ mR.toPseudoMetricSpace).mp hx
    have hxr' : @dist _ mR.toDist x' p < δ⁻¹ :=
      (@Metric.mem_ball _ mR.toPseudoMetricSpace).mp hx'
    have htx : |T x| < l / 4 := hsmall x hxr
    have htx' : |T x'| < l / 4 := hsmall x' hxr'
    have hTdiff : |T x - T x'| < l / 2 := by
      calc |T x - T x'| ≤ |T x| + |T x'| := abs_sub _ _
        _ < l / 2 := by linarith
    have hcircle : ‖x.snd - x'.snd‖ = |T x - T x'| := by
      have hsub : x.snd - x'.snd = ((T x - T x' : ℝ) : AddCircle l) := by
        have hsplit : x.snd - x'.snd = (x.snd - p.snd) - (x'.snd - p.snd) := by abel
        rw [hsplit, ← hTcoe x, ← hTcoe x', ← AddCircle.coe_sub]
      rw [hsub]
      exact (AddCircle.norm_coe_eq_abs_iff (p := l) hl0.ne' (x := T x - T x')).mpr
        (by simpa [abs_of_pos hl0] using hTdiff.le)
    have hsource : @dist _ mR.toDist x x' ^ 2 =
        R⁻¹ ^ 2 * (@dist _ mZ.toDist x.fst x'.fst ^ 2 + (T x - T x') ^ 2) := by
      rw [MetricSpace.rescale_dist, mul_pow, hsrc x x', hcircle, sq_abs]
    have htarget : @dist _ mTarget.toDist
        (WithLp.toLp 2 (R⁻¹ * T x, x.fst)) (WithLp.toLp 2 (R⁻¹ * T x', x'.fst)) ^ 2 =
        R⁻¹ ^ 2 * (@dist _ mZ.toDist x.fst x'.fst ^ 2 + (T x - T x') ^ 2) := by
      rw [htgt]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      have hrr : R⁻¹ * T x - R⁻¹ * T x' = R⁻¹ * (T x - T x') := by ring
      rw [hrr]
      ring
    have hd : @dist _ mTarget.toDist
        (WithLp.toLp 2 (R⁻¹ * T x, x.fst)) (WithLp.toLp 2 (R⁻¹ * T x', x'.fst)) =
        @dist _ mR.toDist x x' := by
      apply (sq_eq_sq₀ (@dist_nonneg _ mTarget.toPseudoMetricSpace _ _)
        (@dist_nonneg _ mR.toPseudoMetricSpace _ _)).mp
      rw [htarget, hsource]
    change |@dist _ mTarget.toDist
        (WithLp.toLp 2 (R⁻¹ * T x, x.fst)) (WithLp.toLp 2 (R⁻¹ * T x', x'.fst)) -
        @dist _ mR.toDist x x'| ≤ δ
    rw [hd, sub_self, abs_zero]
    exact hδ.le
  · intro y hy
    have hy' : @dist _ mTarget.toDist y (WithLp.toLp 2 ((0 : ℝ), p.fst)) < δ⁻¹ - δ := hy
    have hdsq := htgt y (WithLp.toLp 2 ((0 : ℝ), p.fst))
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, sub_zero] at hdsq
    have hδinv : 0 < δ⁻¹ - δ := by
      have h : δ⁻¹ - δ = (1 - δ ^ 2) / δ := by field_simp
      rw [h]
      exact div_pos (by nlinarith) hδ
    have hyabs : |y.fst| < δ⁻¹ := by
      have h1 : |y.fst| < δ⁻¹ - δ := by
        have h2 : @dist _ mTarget.toDist y (WithLp.toLp 2 ((0 : ℝ), p.fst)) ^ 2 <
            (δ⁻¹ - δ) ^ 2 :=
          pow_lt_pow_left₀ hy' (@dist_nonneg _ mTarget.toPseudoMetricSpace y _) two_ne_zero
        rw [hdsq] at h2
        have h3 : y.fst ^ 2 < (δ⁻¹ - δ) ^ 2 := by
          nlinarith [sq_nonneg (R⁻¹ * @dist _ mZ.toDist y.snd p.fst)]
        have h4 : |y.fst| ^ 2 < (δ⁻¹ - δ) ^ 2 := by rwa [sq_abs]
        exact (sq_lt_sq₀ (abs_nonneg _) hδinv.le).mp h4
      linarith
    have hRv : |R * y.fst| < l / 4 := by
      rw [abs_mul, abs_of_pos hR]
      have h : R * |y.fst| < R * δ⁻¹ := mul_lt_mul_of_pos_left hyabs hR
      linarith
    let x : DifferentialGeometry.Geometry.Metric.Approximation.Cylinder Z l :=
      WithLp.toLp 2 (y.snd, p.snd + ((R * y.fst : ℝ) : AddCircle l))
    have hxsub : x.snd - p.snd = ((R * y.fst : ℝ) : AddCircle l) := by
      simp only [x, WithLp.toLp_snd, add_sub_cancel_left]
    have hTeq : T x = R * y.fst := by
      have hcoe : ((T x : ℝ) : AddCircle l) = ((R * y.fst : ℝ) : AddCircle l) := by
        rw [hTcoe x, hxsub]
      have h1 : T x ∈ Set.Ioc (-(l / 2)) (l / 2) := hTwindow x
      have h2 : (R * y.fst) ∈ Set.Ioc (-(l / 2)) (l / 2) := by
        rw [Set.mem_Ioc]
        have hb := abs_lt.mp hRv
        constructor <;> linarith
      refine (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := l) (hp := hfact) (a := -(l / 2))
        ?_ ?_).mp hcoe
      · rw [Set.mem_Ioc]
        constructor
        · exact h1.1
        · linarith [h1.2]
      · rw [Set.mem_Ioc]
        constructor
        · exact h2.1
        · linarith [h2.2]
    have hxball : @dist _ mR.toDist x p < δ⁻¹ := by
      have hsrcx : @dist _ mC.toDist x p ^ 2 =
          (R * y.fst) ^ 2 + @dist _ mZ.toDist x.fst p.fst ^ 2 := by
        rw [hsrc, hxsub]
        have hnorm : ‖((R * y.fst : ℝ) : AddCircle l)‖ = |R * y.fst| :=
          (AddCircle.norm_coe_eq_abs_iff (p := l) hl0.ne' (x := R * y.fst)).mpr
            (by have := hRv; rw [abs_of_pos hl0]; linarith)
        rw [hnorm, sq_abs]
        ring
      have hsq : @dist _ mR.toDist x p ^ 2 =
          @dist _ mTarget.toDist y (WithLp.toLp 2 ((0 : ℝ), p.fst)) ^ 2 := by
        rw [MetricSpace.rescale_dist, mul_pow, hsrcx, hdsq]
        field_simp
        simp only [x, WithLp.toLp_fst]
      have hEq : @dist _ mR.toDist x p =
          @dist _ mTarget.toDist y (WithLp.toLp 2 ((0 : ℝ), p.fst)) := by
        apply (sq_eq_sq₀ (@dist_nonneg _ mR.toPseudoMetricSpace x p)
          (@dist_nonneg _ mTarget.toPseudoMetricSpace y _)).mp
        rw [hsq]
      rw [hEq]
      linarith
    have hfx : (fun x => WithLp.toLp 2 (R⁻¹ * T x, x.fst)) x = y := by
      dsimp only
      rw [hTeq]
      have hr : R⁻¹ * (R * y.fst) = y.fst := by field_simp
      rw [hr]
      change WithLp.toLp 2 (y.fst, y.snd) = y
      exact WithLp.toLp_ofLp (p := 2) y
    have hmem : (fun x => WithLp.toLp 2 (R⁻¹ * T x, x.fst)) x ∈
        (fun x => WithLp.toLp 2 (R⁻¹ * T x, x.fst)) ''
          @Metric.ball (DifferentialGeometry.Geometry.Metric.Approximation.Cylinder Z l)
            mR.toPseudoMetricSpace p δ⁻¹ :=
      ⟨x, (@Metric.mem_ball _ mR.toPseudoMetricSpace).mpr hxball, rfl⟩
    have hle := @Metric.infDist_le_dist_of_mem (WithLp 2 (ℝ × Z)) mTarget.toPseudoMetricSpace
      ((fun x => WithLp.toLp 2 (R⁻¹ * T x, x.fst)) ''
        @Metric.ball (DifferentialGeometry.Geometry.Metric.Approximation.Cylinder Z l)
          mR.toPseudoMetricSpace p δ⁻¹)
      ((fun x => WithLp.toLp 2 (R⁻¹ * T x, x.fst)) x)
      ((fun x => WithLp.toLp 2 (R⁻¹ * T x, x.fst)) x) hmem
    rw [hfx, @dist_self _ mTarget.toPseudoMetricSpace y] at hle
    exact le_trans hle hδ.le

end DifferentialGeometry.Geometry.Metric.Approximation
