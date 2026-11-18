module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import DifferentialGeometry.Geometry.Metric.Approximation.PointedBallApproximation
public import DifferentialGeometry.Geometry.Metric.L2Product
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale

@[expose] public section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.MetricGeometry

universe u v
variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

structure KleinerLottApprox (p : X) (q : Y) (δ : ℝ) where
  error_pos : 0 < δ
  error_lt_one : δ < 1
  toFun : X → Y
  basepoint : toFun p = q
  distortion : ∀ x ∈ Metric.ball p δ⁻¹, ∀ x' ∈ Metric.ball p δ⁻¹,
    |dist (toFun x) (toFun x') - dist x x'| ≤ δ
  coverage : ∀ y : Y, dist y q < δ⁻¹ - δ →
    Metric.infDist y (toFun '' Metric.ball p δ⁻¹) ≤ δ

theorem kleinerLott_of_scaled_surjective {M T : Type*} [m : MetricSpace M] [MetricSpace T]
    {c : ℝ} (hc : 0 < c) (e : M → T) (he : ∀ x y, dist (e x) (e y) = c * dist x y)
    (hs : Function.Surjective e) {p : M} {q : T} (hp : e p = q) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) : Nonempty (@KleinerLottApprox M T (m.rescale c hc) _ p q δ) := by
  let _ : MetricSpace M := m.rescale c hc
  have hd : ∀ x y : M, dist x y = c * @dist M m.toDist x y := fun x y => rfl
  refine ⟨⟨hδ, hδ1, e, hp, fun x _ x' _ => ?_, fun y hy => ?_⟩⟩
  · rw [he, hd, sub_self, abs_zero]
    exact hδ.le
  · obtain ⟨x', rfl⟩ := hs y
    have hm : x' ∈ Metric.ball p δ⁻¹ := by
      rw [Metric.mem_ball, hd, ← he, hp]
      linarith
    have hi : e x' ∈ e '' Metric.ball p δ⁻¹ := ⟨x', hm, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hi).trans (by simpa only [dist_self] using hδ.le)

namespace KleinerLottApprox

variable {p : X} {q : Y} {δ R : ℝ}

theorem image_nonempty (f : KleinerLottApprox p q δ) :
    (f.toFun '' Metric.ball p δ⁻¹).Nonempty := by
  exact ⟨q, ⟨p, Metric.mem_ball_self (inv_pos.mpr f.error_pos), f.basepoint⟩⟩

theorem radial_error (f : KleinerLottApprox p q δ)
    (x : X) (hx : x ∈ Metric.ball p δ⁻¹) :
    |dist (f.toFun x) q - dist x p| ≤ δ := by
  simpa only [f.basepoint] using
    f.distortion x hx p (Metric.mem_ball_self (inv_pos.mpr f.error_pos))

theorem abs_fst_le_of_rescale {X Y : Type} [mX : MetricSpace X] [MetricSpace Y] {r : ℝ}
    (hr : 0 < r) {p : X} {q : Y} {ε H : ℝ}
    (f : @KleinerLottApprox X (WithLp 2 (ℝ × Y)) (mX.rescale r⁻¹ (inv_pos.mpr hr)) _ p
      (WithLp.toLp 2 ((0 : ℝ), q)) ε)
    (hH : 0 ≤ H) (hε : ε * (2 * (H + 1)) ≤ 1) {x : X} (hx : r⁻¹ * dist x p < H) :
    |(@KleinerLottApprox.toFun X _ (mX.rescale r⁻¹ (inv_pos.mpr hr)) _ p _ ε f x).fst| ≤
      H + 1 := by
  have hε0 : 0 < ε := @KleinerLottApprox.error_pos X _ (mX.rescale r⁻¹ (inv_pos.mpr hr)) _ p _ ε f
  have hεinv : 2 * (H + 1) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by linarith) hε0, ← one_div, le_div_iff₀ (by linarith)]
    linarith
  have hε1 : ε ≤ 1 := by nlinarith
  have hdist := @KleinerLottApprox.distortion X _ (mX.rescale r⁻¹ (inv_pos.mpr hr)) _ p _ ε f x
    (show r⁻¹ * dist x p < ε⁻¹ by linarith) p
    (show r⁻¹ * dist p p < ε⁻¹ by rw [dist_self, mul_zero]; positivity)
  rw [@KleinerLottApprox.basepoint X _ (mX.rescale r⁻¹ (inv_pos.mpr hr)) _ p _ ε f] at hdist
  change |dist (@KleinerLottApprox.toFun X _ (mX.rescale r⁻¹ (inv_pos.mpr hr)) _ p _ ε f x)
    (WithLp.toLp 2 ((0 : ℝ), q)) - r⁻¹ * dist x p| ≤ ε at hdist
  have hfst := WithLp.dist_fst_le
    (@KleinerLottApprox.toFun X _ (mX.rescale r⁻¹ (inv_pos.mpr hr)) _ p _ ε f x)
    (WithLp.toLp 2 ((0 : ℝ), q))
  rw [Real.dist_eq] at hfst
  change |(@KleinerLottApprox.toFun X _ (mX.rescale r⁻¹ (inv_pos.mpr hr)) _ p _ ε f x).fst - 0|
    ≤ _ at hfst
  rw [sub_zero] at hfst
  linarith [(abs_le.mp hdist).2]

theorem coverage_witness (f : KleinerLottApprox p q δ)
    (y : Y) (hy : dist y q < δ⁻¹ - δ) :
    ∃ x ∈ Metric.ball p δ⁻¹, dist y (f.toFun x) < 2 * δ := by
  have h : Metric.infDist y (f.toFun '' Metric.ball p δ⁻¹) < 2 * δ := by
    linarith [f.coverage y hy, f.error_pos]
  obtain ⟨z, ⟨x, hx, rfl⟩, hz⟩ := (Metric.infDist_lt_iff f.image_nonempty).mp h
  exact ⟨x, hx, hz⟩

theorem nonempty_of_le {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {p : X} {q : Y} {δ δ' : ℝ} (f : KleinerLottApprox p q δ) (h3 : 3 * δ ≤ δ') (h1 : δ' < 1) :
    Nonempty (KleinerLottApprox p q δ') := by
  have hδ := f.error_pos
  have hinv : δ'⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (by linarith)
  have hball : ball p δ'⁻¹ ⊆ ball p δ⁻¹ := _root_.Metric.ball_subset_ball hinv
  refine Nonempty.intro
    { error_pos := by linarith
      error_lt_one := h1
      toFun := f.toFun
      basepoint := f.basepoint
      distortion := fun x hx x' hx' => ?_
      coverage := fun y hy => ?_ }
  · have h := f.distortion x (hball hx) x' (hball hx')
    linarith
  · have hy' : dist y q < δ⁻¹ - δ := by linarith
    obtain ⟨x, hx, hxy⟩ := f.coverage_witness y hy'
    have hrad := (abs_le.mp (f.radial_error x hx)).1
    have htri := dist_triangle (f.toFun x) y q
    rw [dist_comm (f.toFun x) y] at htri
    have hxp : x ∈ ball p δ'⁻¹ := by
      rw [mem_ball]
      linarith
    exact (infDist_le_dist_of_mem (Set.mem_image_of_mem f.toFun hxp)).trans (by linarith)

theorem witness_error (f : KleinerLottApprox p q δ) {ι : Type*} (y : ι → Y)
    (hy : ∀ i, dist (y i) q < δ⁻¹ - δ) :
    ∃ x : ι → X, (∀ i, x i ∈ Metric.ball p δ⁻¹) ∧
      (∀ i, dist (y i) (f.toFun (x i)) < 2 * δ) ∧
      (∀ i j, |dist (x i) (x j) - dist (y i) (y j)| < 5 * δ) ∧
      (∀ i, dist (x i) p < dist (y i) q + 3 * δ) := by
  choose x hx hxy using fun i => f.coverage_witness (y i) (hy i)
  refine ⟨x, hx, hxy, ?_, ?_⟩
  · intro i j
    have hd := f.distortion (x i) (hx i) (x j) (hx j)
    have h1 := hxy i
    have h2 := hxy j
    have h3 := dist_triangle4 (f.toFun (x i)) (y i) (y j) (f.toFun (x j))
    have h4 := dist_triangle4 (y i) (f.toFun (x i)) (f.toFun (x j)) (y j)
    rw [dist_comm (f.toFun (x i)) (y i)] at h3
    rw [dist_comm (f.toFun (x j)) (y j)] at h4
    rw [abs_lt]
    rw [abs_le] at hd
    constructor <;> linarith [hd.1, hd.2]
  · intro i
    have hr := f.radial_error (x i) (hx i)
    have h1 := hxy i
    have h2 := dist_triangle (f.toFun (x i)) (y i) q
    rw [dist_comm (f.toFun (x i)) (y i)] at h2
    rw [abs_le] at hr
    linarith [hr.1, hr.2]

theorem witness_error_three_twentieths (f : KleinerLottApprox p q (3 / 20)) {ι : Type*}
    (y : ι → Y) (hy : ∀ i, dist (y i) q < 391 / 60) :
    ∃ x : ι → X, (∀ i, x i ∈ Metric.ball p (20 / 3)) ∧
      (∀ i j, |dist (x i) (x j) - dist (y i) (y j)| < 3 / 4) ∧
      (∀ i, dist (x i) p < dist (y i) q + 9 / 20) := by
  have hinv : (3 / 20 : ℝ)⁻¹ = 20 / 3 := by norm_num
  obtain ⟨x, hx, -, hpair, hrad⟩ := f.witness_error y (fun i => by
    have := hy i
    rw [hinv]
    linarith)
  refine ⟨x, fun i => by simpa only [hinv] using hx i, fun i j => ?_, fun i => ?_⟩
  · have := hpair i j
    linarith
  · have := hrad i
    linarith

theorem distortion_and_coverage_on_ball {X Z : Type*} [MetricSpace X] [MetricSpace Z] {p : X} {z : Z}
    {β δ L : ℝ} (hL : 1 ≤ L) (f : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), z)) β)
    (hβ : β ≤ min (1 / (1000 * L)) (δ / 100)) :
    100 * L ≤ β⁻¹ ∧
      (∀ x ∈ ball p (100 * L), ∀ x' ∈ ball p (100 * L),
        |dist (f.toFun x) (f.toFun x') - dist x x'| ≤ δ) ∧
      ∀ y, dist y (f.toFun p) < 20 * L → ∃ x ∈ ball p (21 * L), dist y (f.toFun x) < δ := by
  have hb0 : 0 < β := f.error_pos
  have hb1 : β ≤ 1 / (1000 * L) := hβ.trans (min_le_left _ _)
  have hbδ : β ≤ δ / 100 := hβ.trans (min_le_right _ _)
  have hinv : 1000 * L ≤ β⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hb0]
    simpa only [one_div] using hb1
  have hbL : β * (1000 * L) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hb1
    linarith
  have hball : ∀ x ∈ ball p (100 * L), x ∈ ball p β⁻¹ := fun x hx =>
    _root_.Metric.ball_subset_ball (by linarith) hx
  refine ⟨by linarith, fun x hx x' hx' => (f.distortion x (hball x hx) x' (hball x' hx')).trans
    (by linarith), fun y hy => ?_⟩
  have hβ1 : β ≤ 1 / 1000 := by
    have := mul_le_mul_of_nonneg_left hL hb0.le
    nlinarith
  have hy' : dist y (WithLp.toLp 2 ((0 : ℝ), z)) < β⁻¹ - β := by
    rw [← f.basepoint]
    linarith
  obtain ⟨x, hxB, hxy⟩ := f.coverage_witness y hy'
  have hd := f.distortion x hxB p (mem_ball_self (inv_pos.mpr hb0))
  have htri := dist_triangle (f.toFun x) y (f.toFun p)
  rw [dist_comm (f.toFun x) y] at htri
  refine ⟨x, ?_, hxy.trans_le (by linarith)⟩
  rw [mem_ball]
  have := (abs_le.mp hd).1
  nlinarith

theorem projection_distortion {A Z : Type*} [MetricSpace A] [MetricSpace Z]
    {a : A} {z : Z} {D : ℝ} (f : KleinerLottApprox p (WithLp.toLp 2 (a, z)) δ)
    (hZ : ∀ z₁ z₂ : Z, dist z₁ z₂ ≤ D) :
    ∃ π : X → A, π p = a ∧ ∀ x ∈ Metric.ball p δ⁻¹, ∀ y ∈ Metric.ball p δ⁻¹,
      -δ ≤ dist x y - dist (π x) (π y) ∧ dist x y - dist (π x) (π y) ≤ δ + D := by
  refine ⟨fun x => (f.toFun x).fst, ?_, fun x hx y hy => ?_⟩
  · change (f.toFun p).fst = a
    rw [f.basepoint]
    rfl
  · have hdist := f.distortion x hx y hy
    rw [abs_le] at hdist
    have hsq := WithLp.prod_dist_sq_eq_add_sq (f.toFun x) (f.toFun y)
    have hzz := hZ (f.toFun x).snd (f.toFun y).snd
    have ha := dist_nonneg (x := (f.toFun x).fst) (y := (f.toFun y).fst)
    have hb := dist_nonneg (x := (f.toFun x).snd) (y := (f.toFun y).snd)
    have hd := dist_nonneg (x := f.toFun x) (y := f.toFun y)
    have hle : dist (f.toFun x).fst (f.toFun y).fst ≤ dist (f.toFun x) (f.toFun y) := by
      nlinarith
    have hge : dist (f.toFun x) (f.toFun y) ≤
        dist (f.toFun x).fst (f.toFun y).fst + dist (f.toFun x).snd (f.toFun y).snd := by
      nlinarith [mul_nonneg ha hb]
    constructor
    · change -δ ≤ dist x y - dist (f.toFun x).fst (f.toFun y).fst
      linarith [hdist.1, hdist.2]
    · change dist x y - dist (f.toFun x).fst (f.toFun y).fst ≤ δ + D
      linarith [hdist.1, hdist.2]

theorem raw_buffer {β : ℝ} (f : KleinerLottApprox p q β) (hβδ : 3 * β < δ)
    (hR : R + β ≤ β⁻¹) :
    (∀ x ∈ Metric.ball p R, ∀ x' ∈ Metric.ball p R,
      |dist (f.toFun x) (f.toFun x') - dist x x'| < δ) ∧
    ∀ y : Y, dist y q < R →
      ∃ x, dist x p < dist y q + δ ∧ dist (f.toFun x) y < δ := by
  have hβ := f.error_pos
  have hRle : R ≤ β⁻¹ := by linarith
  have hsub : Metric.ball p R ⊆ Metric.ball p β⁻¹ := Metric.ball_subset_ball hRle
  refine ⟨?_, ?_⟩
  · intro x hx x' hx'
    exact (f.distortion x (hsub hx) x' (hsub hx')).trans_lt (by linarith)
  · intro y hy
    have hy' : dist y q < β⁻¹ - β := by linarith
    obtain ⟨x, hx, hxy⟩ := f.coverage_witness y hy'
    have hrad := (abs_le.mp (f.radial_error x hx)).1
    have htri : dist (f.toFun x) q ≤ dist (f.toFun x) y + dist y q :=
      dist_triangle _ _ _
    rw [dist_comm] at hxy
    exact ⟨x, by linarith, by linarith⟩

theorem not_kleinerLottApprox_of_dist_lt_one_of_two_le_dist_of_dist_lt_inv_sub
    {y : Y} (hδ : δ ≤ 1 / 4) (hX : ∀ x, dist x p < 1) (hy : 2 ≤ dist y q)
    (hycov : dist y q < δ⁻¹ - δ) :
    KleinerLottApprox p q δ → False := by
  intro f
  obtain ⟨x, hx, hxy⟩ := f.coverage_witness y hycov
  have hr := (abs_le.mp (f.radial_error x hx)).2
  have hx1 := hX x
  have htri := dist_triangle y (f.toFun x) q
  linarith

def toClosedBall (f : KleinerLottApprox p q δ)
    (hδR : 3 * δ < R) (hR : R < δ⁻¹) : PointedBallApprox p q R (3 * δ) where
  error_pos := by linarith [f.error_pos]
  error_lt_radius := hδR
  toFun x := f.toFun x.val
  basepoint := f.basepoint
  distortion x x' := by
    have h := f.distortion x.val (lt_of_le_of_lt x.property hR)
      x'.val (lt_of_le_of_lt x'.property hR)
    linarith [f.error_pos]
  coverage y hy := by
    obtain ⟨x, hx, hxy⟩ := f.coverage_witness y (by linarith [f.error_pos])
    have hrad := (abs_le.mp (f.radial_error x hx)).1
    have htri := dist_triangle (f.toFun x) y q
    rw [dist_comm (f.toFun x) y] at htri
    have hxs : dist x p ≤ R := by linarith
    refine ⟨⟨x, hxs⟩, ?_⟩
    change dist y (f.toFun x) < 3 * δ
    linarith [f.error_pos]

end KleinerLottApprox

theorem prod_punit_dist {A : Type*} [NormedAddCommGroup A] (a b : WithLp 2 (A × PUnit.{1})) :
    dist a b = ‖a.fst - b.fst‖ := by
  have h := WithLp.prod_dist_sq_eq_add_sq a b
  have h0 : dist a.snd b.snd = 0 := dist_eq_zero.mpr (Subsingleton.elim _ _)
  have h1 : dist a.fst b.fst = ‖a.fst - b.fst‖ := dist_eq_norm _ _
  rw [h0, h1] at h
  have h2 : dist a b ^ 2 = ‖a.fst - b.fst‖ ^ 2 := by rw [h]; ring
  exact (sq_eq_sq₀ dist_nonneg (norm_nonneg _)).mp h2

noncomputable def kleinerLottApprox_of_thin_chart {X : Type*} [m : MetricSpace X] {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] {p : X} {R δ D : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hδ1 : δ < 1) (ell : X → A) (hp : ell p = 0)
    (hdist : ∀ q ∈ ball p (R * δ⁻¹), ∀ q' ∈ ball p (R * δ⁻¹),
      ‖ell q - ell q'‖ ≤ dist q q' ∧ dist q q' ≤ ‖ell q - ell q'‖ + D)
    (hD : D ≤ R * δ)
    (hcov : ∀ u : A, ‖u‖ < R * δ⁻¹ → ∃ q ∈ ball p (R * δ⁻¹), ell q = u) :
    @KleinerLottApprox X (WithLp 2 (A × PUnit.{1})) (m.rescale R⁻¹ (inv_pos.mpr hR)) _ p
      (WithLp.toLp 2 ((0 : A), PUnit.unit)) δ := by
  have hRi := inv_pos.mpr hR
  have hball : ∀ x : X, R⁻¹ * dist x p < δ⁻¹ → x ∈ ball p (R * δ⁻¹) := by
    intro x hx
    rw [mem_ball]
    rwa [inv_mul_lt_iff₀ hR] at hx
  refine @KleinerLottApprox.mk X (WithLp 2 (A × PUnit.{1})) (m.rescale R⁻¹ hRi) _ p _ δ hδ hδ1
    (fun x => WithLp.toLp 2 (R⁻¹ • ell x, PUnit.unit)) ?_ ?_ ?_
  · simp [hp]
  · intro x hx x' hx'
    have h := hdist x (hball x hx) x' (hball x' hx')
    rw [prod_punit_dist]
    simp only [WithLp.toLp_fst]
    change |‖R⁻¹ • ell x - R⁻¹ • ell x'‖ - R⁻¹ * dist x x'| ≤ δ
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hRi, ← mul_sub, abs_mul,
      abs_of_pos hRi]
    have h3 : |‖ell x - ell x'‖ - dist x x'| ≤ D := by
      rw [abs_le]; constructor <;> linarith [h.1, h.2]
    calc R⁻¹ * |‖ell x - ell x'‖ - dist x x'| ≤ R⁻¹ * (R * δ) :=
          mul_le_mul_of_nonneg_left (h3.trans hD) hRi.le
      _ = δ := by field_simp
  · intro y hy
    have hy1 : ‖y.fst‖ < δ⁻¹ - δ := by
      have h : dist y (WithLp.toLp 2 ((0 : A), PUnit.unit)) = ‖y.fst‖ := by
        rw [prod_punit_dist]
        simp
      rw [← h]
      exact hy
    obtain ⟨q, hq, hqy⟩ := hcov (R • y.fst) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      exact mul_lt_mul_of_pos_left (by linarith) hR)
    have hq' : q ∈ @ball X (m.rescale R⁻¹ hRi).toPseudoMetricSpace p δ⁻¹ := by
      have hq2 : dist q p < R * δ⁻¹ := hq
      change R⁻¹ * dist q p < δ⁻¹
      rwa [inv_mul_lt_iff₀ hR]
    have himg : y ∈ (fun x => (WithLp.toLp 2 (R⁻¹ • ell x, PUnit.unit) :
        WithLp 2 (A × PUnit.{1}))) '' @ball X (m.rescale R⁻¹ hRi).toPseudoMetricSpace p δ⁻¹ := by
      refine ⟨q, hq', ?_⟩
      change (WithLp.toLp 2 (R⁻¹ • ell q, PUnit.unit) : WithLp 2 (A × PUnit.{1})) = y
      rw [hqy, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
      rfl
    rw [Metric.infDist_zero_of_mem himg]
    exact hδ.le

namespace PointedBallApprox

variable {p : X} {q : Y} {δ : ℝ}

noncomputable def toKleinerLott
    (f : PointedBallApprox p q (δ⁻¹ + δ) (δ / 4))
    (hδ : 0 < δ) (hδone : δ < 1) : KleinerLottApprox p q δ := by
  classical
  let F : X → Y := fun x => if hx : dist x p < δ⁻¹ then
    f.toFun ⟨x, by linarith⟩ else q
  have hF (x : X) (hx : dist x p < δ⁻¹) :
      F x = f.toFun ⟨x, by linarith⟩ := by
    simp only [F, dite_eq_left hx]
  refine ⟨hδ, hδone, F, ?_, ?_, ?_⟩
  · rw [hF p (by simpa using inv_pos.mpr hδ)]
    exact f.basepoint
  · intro x hx x' hx'
    change dist x p < δ⁻¹ at hx
    change dist x' p < δ⁻¹ at hx'
    rw [hF x hx, hF x' hx']
    have h := f.distortion ⟨x, by linarith⟩ ⟨x', by linarith⟩
    dsimp at h
    linarith
  · intro y hy
    obtain ⟨x, hx⟩ := f.coverage y (by linarith)
    have hrad := f.radial_lower x
    have htri := dist_triangle (f.toFun x) y q
    rw [dist_comm (f.toFun x) y] at htri
    have hxs : dist x.val p < δ⁻¹ := by linarith
    have hfx : F x.val = f.toFun x := hF x.val hxs
    have hmem : f.toFun x ∈ F '' Metric.ball p δ⁻¹ := ⟨x.val, hxs, hfx⟩
    exact (Metric.infDist_le_dist_of_mem hmem).trans (by linarith)

end PointedBallApprox

theorem exists_reals_dist_close_to_one :
    ∃ x₀ x₁ : ℝ, |x₀| < 20 / 3 ∧ |x₁| < 20 / 3 ∧ |dist x₀ x₁ - 1| < 3 / 4 ∧
      |x₀| < 1 + 9 / 20 ∧ |x₁| < 2 + 9 / 20 := by
  let f : KleinerLottApprox (0 : ℝ) (0 : ℝ) (3 / 20) :=
    { error_pos := by norm_num
      error_lt_one := by norm_num
      toFun := id
      basepoint := rfl
      distortion := fun _ _ _ _ => by simp; norm_num
      coverage := fun y hy => by
        have hy' : y ∈ Metric.ball (0 : ℝ) (3 / 20 : ℝ)⁻¹ := by
          rw [Metric.mem_ball]
          linarith
        have himg : y ∈ id '' Metric.ball (0 : ℝ) (3 / 20 : ℝ)⁻¹ := ⟨y, hy', rfl⟩
        exact (Metric.infDist_zero_of_mem himg).le.trans (by norm_num) }
  obtain ⟨x, hx, hpair, hrad⟩ := f.witness_error_three_twentieths
    (fun i : Fin 2 => ((i : ℕ) + 1 : ℝ)) (fun i => by
      fin_cases i <;> simp <;> norm_num)
  refine ⟨x 0, x 1, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Real.dist_eq] using hx 0
  · simpa [Real.dist_eq] using hx 1
  · have := hpair 0 1
    simpa [Real.dist_eq] using this
  · have := hrad 0
    simpa [Real.dist_eq] using this
  · have := hrad 1
    simp at this
    linarith

end DifferentialGeometry.MetricGeometry
