module

public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
public import DifferentialGeometry.Geometry.Metric.Approximation.ProductCollapse
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale
public import Mathlib.Topology.MetricSpace.Bounded

public section

set_option autoImplicit false

noncomputable section

open Set Metric

namespace DifferentialGeometry.Geometry.Metric.Approximation

universe u

theorem kleinerLottApprox_punit_of_diam_le {N : Type u} [mN : MetricSpace N] (n : N)
    (hb : Bornology.IsBounded (univ : Set N)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (R : ℝ)
    (hR : 0 < R) (hRε : Metric.diam (univ : Set N) ≤ ε * R) :
    Nonempty (@KleinerLottApproximation.KleinerLottApprox N PUnit.{1} (mN.rescale R⁻¹ (inv_pos.mpr hR)) _
      n PUnit.unit ε) := by
  refine ⟨@KleinerLottApproximation.KleinerLottApprox.mk N PUnit.{1} (mN.rescale R⁻¹ (inv_pos.mpr hR)) _ n PUnit.unit ε
    hε hε1 (fun _ => PUnit.unit) rfl ?_ ?_⟩
  · intro x _ x' _
    rw [dist_self, zero_sub, abs_neg, MetricSpace.rescale_dist,
      abs_of_nonneg (mul_nonneg (inv_pos.mpr hR).le dist_nonneg)]
    have hd : dist x x' ≤ Metric.diam (univ : Set N) :=
      Metric.dist_le_diam_of_mem hb (mem_univ x) (mem_univ x')
    rw [inv_mul_le_iff₀ hR]
    linarith
  · intro y _
    have hmem : y ∈ (fun _ : N => PUnit.unit) ''
        @Metric.ball N (mN.rescale R⁻¹ (inv_pos.mpr hR)).toPseudoMetricSpace n ε⁻¹ :=
      ⟨n, @Metric.mem_ball_self N (mN.rescale R⁻¹ (inv_pos.mpr hR)).toPseudoMetricSpace _ _
        (inv_pos.mpr hε), Subsingleton.elim _ _⟩
    rw [Metric.infDist_zero_of_mem hmem]
    exact hε.le

end DifferentialGeometry.Geometry.Metric.Approximation

namespace DifferentialGeometry.Geometry.Metric.Approximation

open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

theorem exists_recentered_product_approx {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {p : X} {y₀ : Y} {b δ : ℝ} (α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) b)
    (y : X) (hbδ : 3 * b ≤ δ) (hδ : δ < 1) (hdom : dist y p + δ⁻¹ + 2 * b ≤ b⁻¹) :
    ∃ α' : KleinerLottApprox y (WithLp.toLp 2 ((0 : ℝ), (α.toFun y).snd)) δ,
      ∀ x, (α'.toFun x).fst = (α.toFun x).fst - (α.toFun y).fst := by
  have hb := α.error_pos
  have hδ0 : 0 < δ := by linarith
  set c : ℝ := (α.toFun y).fst
  have hdist : ∀ (a b : WithLp 2 (ℝ × Y)),
      dist a b = Real.sqrt (dist a.fst b.fst ^ 2 + dist a.snd b.snd ^ 2) := fun a b => by
    simpa [Real.sqrt_eq_rpow, Real.rpow_two] using
      (WithLp.prod_dist_eq_add (p := 2) (by norm_num : 0 < (2 : ENNReal).toReal) a b)
  let e : WithLp 2 (ℝ × Y) → WithLp 2 (ℝ × Y) := fun w => WithLp.toLp 2 (w.fst - c, w.snd)
  have he (w w' : WithLp 2 (ℝ × Y)) : dist (e w) (e w') = dist w w' := by
    rw [hdist, hdist]
    change Real.sqrt (dist (w.fst - c) (w'.fst - c) ^ 2 + dist w.snd w'.snd ^ 2) = _
    rw [dist_sub_right]
  have hyp : y ∈ ball p b⁻¹ := mem_ball.mpr (by have := inv_pos.mpr hδ0; linarith)
  have hin (x : X) (hx : dist x y < δ⁻¹) : x ∈ ball p b⁻¹ := by
    have ht := dist_triangle x y p
    exact mem_ball.mpr (by linarith)
  have hbase : e (α.toFun y) = WithLp.toLp 2 ((0 : ℝ), (α.toFun y).snd) := by
    change WithLp.toLp 2 ((α.toFun y).fst - c, (α.toFun y).snd) = _
    rw [sub_self]
  refine ⟨⟨hδ0, hδ, fun x => e (α.toFun x), hbase, ?_, ?_⟩, fun x => rfl⟩
  · intro x hx x' hx'
    rw [he]
    exact (α.distortion x (hin x hx) x' (hin x' hx')).trans (by linarith)
  · intro w hw
    let w₀ : WithLp 2 (ℝ × Y) := WithLp.toLp 2 (w.fst + c, w.snd)
    have hew : e w₀ = w := by
      change WithLp.toLp 2 (w.fst + c - c, w.snd) = w
      rw [add_sub_cancel_right]
      rfl
    have hw₀y : dist w₀ (α.toFun y) < δ⁻¹ - δ := by
      rw [← he, hew, hbase]
      exact hw
    have hyrad := (abs_le.mp (α.radial_error y hyp)).2
    have hw₀p : dist w₀ (WithLp.toLp 2 ((0 : ℝ), y₀)) < b⁻¹ - b := by
      have ht := dist_triangle w₀ (α.toFun y) (WithLp.toLp 2 ((0 : ℝ), y₀))
      linarith
    obtain ⟨x, hx, hxw⟩ := α.coverage_witness w₀ hw₀p
    have hxy : dist x y < δ⁻¹ := by
      have h1 := abs_le.mp (α.distortion x hx y hyp)
      have h2 := dist_triangle (α.toFun x) w₀ (α.toFun y)
      rw [dist_comm (α.toFun x) w₀] at h2
      linarith
    have hmem : e (α.toFun x) ∈ (fun x => e (α.toFun x)) '' ball y δ⁻¹ := ⟨x, hxy, rfl⟩
    refine (infDist_le_dist_of_mem hmem).trans ?_
    rw [← hew, he]
    linarith

end DifferentialGeometry.Geometry.Metric.Approximation
