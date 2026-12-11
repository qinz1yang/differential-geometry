module

public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
public import DifferentialGeometry.Geometry.Metric.L2Product
public import DifferentialGeometry.Topology.MetricSpace.WithLpProduct

public section

set_option autoImplicit false
open Set Metric
namespace DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem coverage_witness_radius {p : X} {q : Y} {β : ℝ}
    (F : KleinerLottApprox p q β) (y : Y) (hy : dist y q < β⁻¹ - β) :
    ∃ a ∈ ball p β⁻¹, dist y (F.toFun a) < 2 * β ∧ dist a p < dist y q + 3 * β := by
  obtain ⟨a, ha, hclose⟩ := F.coverage_witness y hy
  have hrad := (abs_le.mp (F.radial_error a ha)).1
  have htri := dist_triangle (F.toFun a) y q
  rw [dist_comm (F.toFun a) y] at htri
  exact ⟨a, ha, hclose, by linarith only [hrad, htri, hclose]⟩

theorem exists_product_lift_radius {p : X} {q : Y} {β : ℝ}
    (F : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), q)) β) (t : ℝ) (z : Y)
    (hbuffer : |t| + dist z q + 3 * β < β⁻¹) :
    ∃ a : X, dist a p < |t| + dist z q + 3 * β ∧
      dist (F.toFun a) (WithLp.toLp 2 (t, z)) < 2 * β ∧
      dist (F.toFun a).snd z < 2 * β := by
  have hb := F.error_pos
  let y := WithLp.toLp 2 (t, z)
  have hradius : dist y (WithLp.toLp 2 ((0 : ℝ), q)) ≤ |t| + dist z q := by
    have htri := dist_triangle y (WithLp.toLp 2 ((0 : ℝ), z)) (WithLp.toLp 2 ((0 : ℝ), q))
    have h1 := (WithLp.isometry_prodMk_right (E := ℝ) z).dist_eq t 0
    have h2 := (WithLp.isometry_prodMk_left (Y := Y) (0 : ℝ)).dist_eq z q
    simpa only [y, h1, h2, Real.dist_eq, sub_zero] using htri
  obtain ⟨a, _, hclose, hrad⟩ := F.coverage_witness_radius y (by linarith)
  have hfactor := WithLp.dist_snd_le (F.toFun a) y
  change dist (F.toFun a).snd z ≤ dist (F.toFun a) y at hfactor
  rw [dist_comm y (F.toFun a)] at hclose
  exact ⟨a, by linarith only [hrad, hradius], hclose, hfactor.trans_lt hclose⟩

theorem exists_nearby_product_lift {p : X} {q : Y} {β Δ : ℝ}
    (F : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), q)) β)
    (hΔ : 1 ≤ Δ) (hβΔ : β ≤ 1 / (1000 * Δ))
    (t : ℝ) (z : Y) (ht : |t| ≤ 12 * Δ) (hz : dist z q ≤ Δ / 2) :
    ∃ a : X, dist a p < |t| + dist z q + 3 * β ∧ dist a p < 13 * Δ ∧
      dist (F.toFun a) (WithLp.toLp 2 (t, z)) < 2 * β ∧
      dist (F.toFun a).snd z < 2 * β := by
  have hb := F.error_pos
  have hΔpos : 0 < Δ := by linarith
  have hprod : β * (1000 * Δ) ≤ 1 := (le_div_iff₀ (by positivity)).mp hβΔ
  have hb1 : β ≤ 1 / 1000 := by nlinarith only [hprod, hΔ, hb]
  have hsource : 13 * Δ < β⁻¹ := by
    rw [← one_div]
    apply (lt_div_iff₀ hb).mpr
    nlinarith only [hprod]
  have hrad : |t| + dist z q + 3 * β < 13 * Δ := by linarith only [ht, hz, hb1, hΔ]
  obtain ⟨a, ha, hclose, hfactor⟩ := F.exists_product_lift_radius t z (hrad.trans hsource)
  exact ⟨a, ha, ha.trans hrad, hclose, hfactor⟩

theorem exists_unit_product_lift {X Y : Type*} [MetricSpace X] [MetricSpace Y] {k : ℕ} {p : X}
    {a : Y} {β : ℝ} (sp : KleinerLottApprox p (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), a)) β)
    {x : X} {R t : ℝ} (hx : dist x p < R) (ξ : EuclideanSpace ℝ (Fin k)) (hξ : ‖ξ‖ = 1)
    (ht : 0 ≤ t) (hroom : R + t + 2 * β ≤ β⁻¹) :
    ∃ y ∈ ball p β⁻¹, |dist x y - t| ≤ 3 * β ∧
      ‖(sp.toFun y).fst - (sp.toFun x).fst - t • ξ‖ < 2 * β ∧ dist y p < R + t + 4 * β := by
  have hβ := sp.error_pos
  have hxB : x ∈ ball p β⁻¹ := by rw [mem_ball]; linarith
  have hpB : p ∈ ball p β⁻¹ := mem_ball_self (inv_pos.mpr hβ)
  have hbase := sp.basepoint
  have hsx : dist (sp.toFun x) (sp.toFun p) ≤ dist x p + β := by
    have := sp.distortion x hxB p hpB
    linarith [(abs_le.mp this).2]
  set ys : WithLp 2 (EuclideanSpace ℝ (Fin k) × Y) :=
    WithLp.toLp 2 ((sp.toFun x).fst + t • ξ, (sp.toFun x).snd) with hys
  have h1 : dist ((sp.toFun x).fst + t • ξ) (sp.toFun x).fst = t := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hξ, Real.norm_eq_abs, abs_of_nonneg ht,
      mul_one]
  have hy1 : dist ys (sp.toFun x) = t :=
    (DifferentialGeometry.Topology.MetricSpace.WithLp.dist_toLp_eq_dist_of_same_snd
      ((sp.toFun x).fst + t • ξ) (sp.toFun x).fst (sp.toFun x).snd).trans h1
  have hy0 : dist ys (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), a)) < β⁻¹ - β := by
    rw [← hbase]
    have := dist_triangle ys (sp.toFun x) (sp.toFun p)
    linarith
  obtain ⟨y, hyB, hyd⟩ := sp.coverage_witness ys hy0
  refine ⟨y, hyB, ?_, ?_, ?_⟩
  · have hxy := sp.distortion x hxB y hyB
    have e1 := dist_triangle (sp.toFun x) ys (sp.toFun y)
    have e2 := dist_triangle ys (sp.toFun y) (sp.toFun x)
    have e3 := dist_comm ys (sp.toFun x)
    have e4 := dist_comm (sp.toFun y) (sp.toFun x)
    rw [abs_le] at hxy ⊢
    constructor <;> linarith [hxy.1, hxy.2]
  · have h := WithLp.dist_fst_le (sp.toFun y) ys
    have h2 : dist (sp.toFun y) ys < 2 * β := by rw [dist_comm]; exact hyd
    rw [dist_eq_norm] at h
    have he : (sp.toFun y).fst - ys.fst = (sp.toFun y).fst - (sp.toFun x).fst - t • ξ := by
      rw [hys]
      change (sp.toFun y).fst - ((sp.toFun x).fst + t • ξ) = _
      abel
    rw [he] at h
    exact lt_of_le_of_lt h h2
  · have hyp := sp.distortion y hyB p hpB
    have f1 := dist_triangle (sp.toFun y) ys (sp.toFun p)
    have f2 := dist_triangle ys (sp.toFun x) (sp.toFun p)
    have f3 := dist_comm (sp.toFun y) ys
    linarith [(abs_le.mp hyp).1]

theorem exists_offset_lift {p : X} {q : Y} {β : ℝ}
    (f : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), q)) β) (x : X) (T : ℝ)
    (hbuf : |T| + 2 * dist x p + 5 * β < β⁻¹) :
    ∃ y : X, dist y p < |T| + 2 * dist x p + 5 * β ∧
      |(f.toFun y).fst - (f.toFun x).fst - T| < 2 * β ∧ abs (dist x y - |T|) < 3 * β := by
  have hb := f.error_pos
  have hxp := dist_nonneg (x := x) (y := p)
  have hT := abs_nonneg T
  have hx : x ∈ ball p β⁻¹ := mem_ball.mpr (by linarith)
  have hrad := f.radial_error x hx
  have hfst := WithLp.dist_fst_le (f.toFun x) (WithLp.toLp 2 ((0 : ℝ), q))
  change dist (f.toFun x).fst 0 ≤ _ at hfst
  rw [Real.dist_eq, sub_zero] at hfst
  have hsnd := WithLp.dist_snd_le (f.toFun x) (WithLp.toLp 2 ((0 : ℝ), q))
  change dist (f.toFun x).snd q ≤ _ at hsnd
  have hfx : dist (f.toFun x) (WithLp.toLp 2 ((0 : ℝ), q)) ≤ dist x p + β := by
    linarith [(abs_le.mp hrad).2]
  have htabs : |(f.toFun x).fst + T| ≤ |(f.toFun x).fst| + |T| := abs_add_le _ _
  obtain ⟨y, hy1, hy2, -⟩ := f.exists_product_lift_radius ((f.toFun x).fst + T) (f.toFun x).snd
    (by linarith)
  have hyb : dist y p < |T| + 2 * dist x p + 5 * β := by linarith
  refine ⟨y, hyb, ?_, ?_⟩
  · have h := WithLp.dist_fst_le (f.toFun y) (WithLp.toLp 2 ((f.toFun x).fst + T, (f.toFun x).snd))
    change dist (f.toFun y).fst ((f.toFun x).fst + T) ≤ _ at h
    rw [Real.dist_eq] at h
    have he : (f.toFun y).fst - (f.toFun x).fst - T = (f.toFun y).fst - ((f.toFun x).fst + T) := by
      ring
    rw [he]
    linarith
  · have hy : y ∈ ball p β⁻¹ := mem_ball.mpr (by linarith)
    have hd := f.distortion y hy x hx
    have hxx : WithLp.toLp 2 ((f.toFun x).fst, (f.toFun x).snd) = f.toFun x := rfl
    have hT' : dist (WithLp.toLp 2 ((f.toFun x).fst + T, (f.toFun x).snd))
        (f.toFun x) = |T| := by
      have h := (WithLp.isometry_prodMk_right (E := ℝ) (f.toFun x).snd).dist_eq
        ((f.toFun x).fst + T) (f.toFun x).fst
      rw [hxx] at h
      rw [h, Real.dist_eq, add_sub_cancel_left]
    have t1 := dist_triangle (f.toFun y) (WithLp.toLp 2 ((f.toFun x).fst + T, (f.toFun x).snd))
      (f.toFun x)
    have t2 := dist_triangle (WithLp.toLp 2 ((f.toFun x).fst + T, (f.toFun x).snd)) (f.toFun y)
      (f.toFun x)
    rw [dist_comm (WithLp.toLp 2 ((f.toFun x).fst + T, (f.toFun x).snd)) (f.toFun y)] at t2
    rw [dist_comm x y]
    rw [abs_lt] at ⊢
    rw [abs_le] at hd
    constructor <;> linarith [hd.1, hd.2]

end DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox
