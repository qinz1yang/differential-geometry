module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Geometry.Metric.L2Product

public section

set_option autoImplicit false

open Metric
open scoped InnerProductSpace

namespace DifferentialGeometry.Geometry.Metric.Approximation

variable {k : ℕ}

private theorem dist_toLp_sq {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (a c : α) (b d : β) :
    dist (WithLp.toLp 2 (a, b) : WithLp 2 (α × β)) (WithLp.toLp 2 (c, d)) ^ 2 =
      dist a c ^ 2 + dist b d ^ 2 := by
  rw [WithLp.prod_dist_eq_add (by norm_num)]
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  simp only [h2]
  change ((dist a c ^ (2 : ℝ) + dist b d ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2 = _
  rw [Real.rpow_two, Real.rpow_two, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

theorem axis_distance_sub_le {Z : Type*} [PseudoMetricSpace Z] (v : EuclideanSpace ℝ (Fin k))
    (w z₀ : Z) (a : Fin k) {s r : ℝ} (hr : dist (WithLp.toLp 2 (v, w) : WithLp 2 (_ × Z))
      (WithLp.toLp 2 (0, z₀)) ≤ r) (hs : r < s) :
    0 ≤ dist (WithLp.toLp 2 (v, w) : WithLp 2 (_ × Z))
        (WithLp.toLp 2 (s • EuclideanSpace.single a (1 : ℝ), z₀)) - (s - v a) ∧
      dist (WithLp.toLp 2 (v, w) : WithLp 2 (_ × Z))
        (WithLp.toLp 2 (s • EuclideanSpace.single a (1 : ℝ), z₀)) - (s - v a) ≤
        r ^ 2 / (2 * (s - r)) := by
  set D := dist (WithLp.toLp 2 (v, w) : WithLp 2 (_ × Z))
    (WithLp.toLp 2 (s • EuclideanSpace.single a (1 : ℝ), z₀))
  have hD0 : 0 ≤ D := dist_nonneg
  have hr0 : 0 ≤ r := dist_nonneg.trans hr
  have hva : |v a| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v a
  have hnorm : ‖v‖ ^ 2 + dist w z₀ ^ 2 ≤ r ^ 2 := by
    have := dist_toLp_sq v 0 w z₀
    rw [dist_zero_right] at this
    rw [← this]
    exact pow_le_pow_left₀ dist_nonneg hr 2
  have hvr : ‖v‖ ≤ r := by nlinarith [sq_nonneg (dist w z₀), norm_nonneg v]
  have hsv : s - r ≤ s - v a := by linarith [(abs_le.mp (hva.trans hvr)).2]
  have hsv0 : 0 < s - v a := by linarith
  have hinner : ⟪v, s • EuclideanSpace.single a (1 : ℝ)⟫_ℝ = s * v a := by
    rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp
  have hD2 : D ^ 2 = (s - v a) ^ 2 + (‖v‖ ^ 2 - v a ^ 2 + dist w z₀ ^ 2) := by
    have := dist_toLp_sq v (s • EuclideanSpace.single a (1 : ℝ)) w z₀
    have he1 : ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 := by simp
    rw [this, dist_eq_norm, norm_sub_sq_real, hinner, norm_smul, he1, mul_one, Real.norm_eq_abs,
      sq_abs]
    ring
  have hρ0 : 0 ≤ ‖v‖ ^ 2 - v a ^ 2 + dist w z₀ ^ 2 := by
    have : v a ^ 2 ≤ ‖v‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hva 2
    nlinarith [sq_nonneg (dist w z₀)]
  have hρr : ‖v‖ ^ 2 - v a ^ 2 + dist w z₀ ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (v a)]
  have hDge : s - v a ≤ D := by
    have : (s - v a) ^ 2 ≤ D ^ 2 := by rw [hD2]; linarith
    exact (pow_le_pow_iff_left₀ hsv0.le hD0 two_ne_zero).mp this
  refine ⟨by linarith, ?_⟩
  have hsum : 2 * (s - r) ≤ D + (s - v a) := by linarith
  have hpos : 0 < 2 * (s - r) := by linarith
  have hkey : (D - (s - v a)) * (D + (s - v a)) = ‖v‖ ^ 2 - v a ^ 2 + dist w z₀ ^ 2 := by
    nlinarith [hD2]
  rw [le_div_iff₀ hpos]
  have hdiff0 : 0 ≤ D - (s - v a) := by linarith
  calc (D - (s - v a)) * (2 * (s - r)) ≤ (D - (s - v a)) * (D + (s - v a)) :=
        mul_le_mul_of_nonneg_left hsum hdiff0
    _ ≤ r ^ 2 := by rw [hkey]; exact hρr

theorem norm_coordinate_value_sub_le_of_long_tests {X Z : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Z] (u : X → EuclideanSpace ℝ (Fin k)) (z : X → Z)
    (η : X → EuclideanSpace ℝ (Fin k)) {p : X} {z₀ : Z} {R s H δ K : ℝ} (hR : 0 < R)
    (hδ : 0 ≤ δ) (hs : 2 * R + 4 * δ < s) (hH : s + R + 3 * δ < H) (hup : u p = 0)
    (hzp : z p = z₀)
    (hdist : ∀ x ∈ ball p H, ∀ y ∈ ball p H,
      |dist (WithLp.toLp 2 (u x, z x) : WithLp 2 (_ × Z)) (WithLp.toLp 2 (u y, z y)) -
        dist x y| ≤ δ)
    (hcover : ∀ q : WithLp 2 (EuclideanSpace ℝ (Fin k) × Z),
      dist q (WithLp.toLp 2 (0, z₀)) < H - δ →
        ∃ y ∈ ball p H, dist (WithLp.toLp 2 (u y, z y)) q ≤ δ)
    (hstep : ∀ a : Fin k, ∀ q ∈ ball p H,
      dist (WithLp.toLp 2 (u q, z q) : WithLp 2 (_ × Z))
        (WithLp.toLp 2 (s • EuclideanSpace.single a (1 : ℝ), z₀)) ≤ δ →
      ∀ x ∈ ball p R, |η x a - η p a - dist p q + dist x q| ≤ R * K) :
    ∀ x ∈ ball p R, ‖η x - η p - u x‖ ≤
      Real.sqrt k * (R * K + 4 * δ + (R + δ) ^ 2 / (2 * (s - (R + δ)))) := by
  intro x hx
  set φ : X → WithLp 2 (EuclideanSpace ℝ (Fin k) × Z) := fun x => WithLp.toLp 2 (u x, z x)
  have hφp : φ p = WithLp.toLp 2 (0, z₀) := by simp only [φ, hup, hzp]
  have hxp : dist x p < R := mem_ball.mp hx
  have hpH : p ∈ ball p H := mem_ball_self (by linarith)
  have hxH : x ∈ ball p H := mem_ball.mpr (by linarith)
  set c : ℝ := R * K + 4 * δ + (R + δ) ^ 2 / (2 * (s - (R + δ)))
  have hcomp : ∀ a, |(η x - η p - u x) a| ≤ c := by
    intro a
    set tgt : WithLp 2 (EuclideanSpace ℝ (Fin k) × Z) :=
      WithLp.toLp 2 (s • EuclideanSpace.single a (1 : ℝ), z₀)
    have hs0 : 0 ≤ s := by linarith
    have hptgt : dist (φ p) tgt = s := by
      have h := dist_toLp_sq (0 : EuclideanSpace ℝ (Fin k))
        (s • EuclideanSpace.single a (1 : ℝ)) z₀ z₀
      have he1 : ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 := by simp
      rw [dist_self, dist_eq_norm, zero_sub, norm_neg, norm_smul, he1, mul_one,
        Real.norm_eq_abs, abs_of_nonneg hs0] at h
      rw [hφp]
      have := (pow_left_inj₀ dist_nonneg hs0 two_ne_zero).mp (by rw [h]; ring)
      exact this
    obtain ⟨q, hqH, hq⟩ := hcover tgt (by rw [← hφp, dist_comm, hptgt]; linarith)
    have hpq : |dist p q - s| ≤ 2 * δ := by
      have h1 := abs_le.mp (hdist p hpH q hqH)
      have h2 := dist_triangle (φ p) (φ q) tgt
      have h3 := dist_triangle (φ p) tgt (φ q)
      rw [dist_comm tgt (φ q)] at h3
      rw [abs_le]; constructor <;> linarith
    set D := dist (φ x) tgt
    have hxq : |dist x q - D| ≤ 2 * δ := by
      have h1 := abs_le.mp (hdist x hxH q hqH)
      have h2 := dist_triangle (φ x) (φ q) tgt
      have h3 := dist_triangle (φ x) tgt (φ q)
      rw [dist_comm tgt (φ q)] at h3
      rw [abs_le]; constructor <;> linarith
    have hφx : dist (φ x) (WithLp.toLp 2 (0, z₀)) ≤ R + δ := by
      rw [← hφp]; linarith [(abs_le.mp (hdist x hxH p hpH)).2]
    obtain ⟨hpy0, hpy1⟩ := axis_distance_sub_le (u x) (z x) z₀ a (s := s) hφx (by linarith)
    have hpy0' : 0 ≤ D - (s - u x a) := hpy0
    have hpy1' : D - (s - u x a) ≤ (R + δ) ^ 2 / (2 * (s - (R + δ))) := hpy1
    have hstepx := hstep a q hqH hq x hx
    have hsplit : (η x - η p - u x) a = (η x a - η p a - dist p q + dist x q) + (dist p q - s) +
        (D - dist x q) + ((s - u x a) - D) := by
      simp only [PiLp.sub_apply]; ring
    rw [hsplit]
    have e1 := abs_le.mp hstepx
    have e2 := abs_le.mp hpq
    have e3 := abs_le.mp hxq
    rw [show c = R * K + 4 * δ + (R + δ) ^ 2 / (2 * (s - (R + δ))) from rfl, abs_le]
    constructor <;> linarith
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp [EuclideanSpace.norm_eq]
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hcomp ⟨0, hk⟩)
  have hsq : ‖η x - η p - u x‖ ^ 2 ≤ (Real.sqrt k * c) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    calc ∑ a, ‖(η x - η p - u x) a‖ ^ 2 ≤ (Finset.univ : Finset (Fin k)).card • c ^ 2 := by
          refine Finset.sum_le_card_nsmul _ _ _ fun a _ => ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcomp a) 2
      _ = k * c ^ 2 := by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

theorem norm_coordinate_value_sub_le_of_exact_long_tests {X Z : Type*} [PseudoMetricSpace X]
    [MetricSpace Z] (u : X → EuclideanSpace ℝ (Fin k)) (z : X → Z)
    (η : X → EuclideanSpace ℝ (Fin k)) {p : X} {z₀ : Z} {R s H : ℝ} (hR : 0 < R)
    (hs : 2 * R < s) (hH : s + R < H) (hup : u p = 0) (hzp : z p = z₀)
    (hiso : ∀ x ∈ ball p H, ∀ y ∈ ball p H,
      dist (WithLp.toLp 2 (u x, z x) : WithLp 2 (_ × Z)) (WithLp.toLp 2 (u y, z y)) = dist x y)
    (hcover : ∀ q : WithLp 2 (EuclideanSpace ℝ (Fin k) × Z),
      dist q (WithLp.toLp 2 (0, z₀)) < H → ∃ y ∈ ball p H, WithLp.toLp 2 (u y, z y) = q)
    (hstep : ∀ a : Fin k, ∀ q ∈ ball p H,
      WithLp.toLp 2 (u q, z q) = (WithLp.toLp 2 (s • EuclideanSpace.single a (1 : ℝ), z₀) :
        WithLp 2 (_ × Z)) →
      ∀ x ∈ ball p R, η x a - η p a = dist p q - dist x q) :
    ∀ x ∈ ball p R, ‖η x - η p - u x‖ ≤ Real.sqrt k * (R ^ 2 / (2 * (s - R))) := by
  intro x hx
  have h := norm_coordinate_value_sub_le_of_long_tests u z η (R := R) (s := s) (H := H)
    (δ := 0) (K := 0) hR le_rfl (by linarith) (by linarith) hup hzp
    (fun x hx y hy => by rw [hiso x hx y hy, sub_self, abs_zero])
    (fun q hq => by
      obtain ⟨y, hy, hyq⟩ := hcover q (by simpa using hq)
      exact ⟨y, hy, by rw [hyq, dist_self]⟩)
    (fun a q hq hqd x hx => by
      rw [hstep a q hq (dist_le_zero.mp hqd) x hx]; simp) x hx
  simpa using h

end DifferentialGeometry.Geometry.Metric.Approximation

namespace DifferentialGeometry.Geometry.Metric.Approximation

theorem axis_lift_slope_lower_bound {X Z : Type*} [MetricSpace X] [MetricSpace Z] {k : ℕ}
    (u : X → EuclideanSpace ℝ (Fin k)) (z : X → Z) {p q y : X} {z₀ : Z} {R s T δ : ℝ}
    (a : Fin k) (hδ : 0 ≤ δ) (hs : 2 * R + 4 * δ < s) (hup : u p = 0) (hzp : z p = z₀)
    (hdist : ∀ x ∈ ball p T, ∀ x' ∈ ball p T,
      |dist (WithLp.toLp 2 (u x, z x) : WithLp 2 (_ × Z)) (WithLp.toLp 2 (u x', z x')) -
        dist x x'| ≤ δ)
    (hpH : p ∈ ball p T) (hqH : q ∈ ball p T) (hyH : y ∈ ball p T) (hy : dist y p < R)
    (hq : dist (WithLp.toLp 2 (u q, z q) : WithLp 2 (_ × Z))
      (WithLp.toLp 2 (s • EuclideanSpace.single a (1 : ℝ), z₀)) ≤ δ) :
    |dist p q - s| ≤ 2 * δ ∧ R < dist y q ∧
      1 - (2 * R + 4 * δ) / (s - R - 2 * δ) ≤ (u q a - u y a) / dist y q := by
  set φ : X → WithLp 2 (EuclideanSpace ℝ (Fin k) × Z) := fun x => WithLp.toLp 2 (u x, z x)
  set tgt : WithLp 2 (EuclideanSpace ℝ (Fin k) × Z) :=
    WithLp.toLp 2 (s • EuclideanSpace.single a (1 : ℝ), z₀)
  have hR0 : 0 ≤ R := le_trans dist_nonneg hy.le
  have hs0 : 0 ≤ s := by linarith
  have hφp : φ p = WithLp.toLp 2 (0, z₀) := by simp only [φ, hup, hzp]
  have hptgt : dist (φ p) tgt = s := by
    have hiso := (WithLp.isometry_prodMk_right (E := EuclideanSpace ℝ (Fin k)) z₀).dist_eq
      0 (s • EuclideanSpace.single a (1 : ℝ))
    have he1 : ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 := by simp
    rw [hφp]
    change dist (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin k)), z₀))
      (WithLp.toLp 2 (s • EuclideanSpace.single a (1 : ℝ), z₀)) = s
    rw [hiso, dist_eq_norm, zero_sub, norm_neg, norm_smul, he1, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hs0]
  have hpq : |dist p q - s| ≤ 2 * δ := by
    have h1 := abs_le.mp (hdist p hpH q hqH)
    have h2 := dist_triangle (φ p) (φ q) tgt
    have h3 := dist_triangle (φ p) tgt (φ q)
    rw [dist_comm tgt (φ q)] at h3
    rw [abs_le]; constructor <;> linarith
  have hyq_low : s - 2 * δ - R < dist y q := by
    have ht := dist_triangle p y q
    rw [dist_comm p y] at ht
    linarith [(abs_le.mp hpq).1]
  have hyq_up : dist y q < s + 2 * δ + R := by
    have ht := dist_triangle y p q
    linarith [(abs_le.mp hpq).2]
  have huy : u y a ≤ R + δ := by
    have h1 := (WithLp.dist_fst_le (φ y) (φ p)).trans
      (by linarith [(abs_le.mp (hdist y hyH p hpH)).2] : dist (φ y) (φ p) ≤ R + δ)
    change dist (u y) (u p) ≤ R + δ at h1
    rw [hup, dist_zero_right] at h1
    have h2 : |u y a| ≤ ‖u y‖ := by
      have h := PiLp.norm_apply_le (u y) a
      rwa [Real.norm_eq_abs] at h
    linarith [(abs_le.mp h2).2]
  have huq : s - δ ≤ u q a := by
    have h1 := (WithLp.dist_fst_le (φ q) tgt).trans hq
    change dist (u q) (s • EuclideanSpace.single a (1 : ℝ)) ≤ δ at h1
    rw [dist_eq_norm] at h1
    have h2 : |(u q - s • EuclideanSpace.single a (1 : ℝ)) a| ≤
        ‖u q - s • EuclideanSpace.single a (1 : ℝ)‖ := by
      have h := PiLp.norm_apply_le (u q - s • EuclideanSpace.single a (1 : ℝ)) a
      rwa [Real.norm_eq_abs] at h
    have h3 : (u q - s • EuclideanSpace.single a (1 : ℝ)) a = u q a - s := by simp
    rw [h3] at h2
    linarith [(abs_le.mp h2).1]
  refine ⟨hpq, by linarith, ?_⟩
  have hD : 0 < dist y q := by linarith
  have hgap : 0 < s - R - 2 * δ := by linarith
  have hnum : s - R - 2 * δ ≤ u q a - u y a := by linarith
  calc 1 - (2 * R + 4 * δ) / (s - R - 2 * δ)
      ≤ 1 - (2 * R + 4 * δ) / (s + R + 2 * δ) := by
        have := div_le_div_of_nonneg_left (by linarith : 0 ≤ 2 * R + 4 * δ) hgap
          (by linarith : s - R - 2 * δ ≤ s + R + 2 * δ)
        linarith
    _ = (s - R - 2 * δ) / (s + R + 2 * δ) := by
        have hpos2 : 0 < s + R + 2 * δ := by linarith
        rw [eq_div_iff hpos2.ne', sub_mul, div_mul_cancel₀ _ hpos2.ne']
        ring
    _ ≤ (s - R - 2 * δ) / dist y q :=
        div_le_div_of_nonneg_left hgap.le hD (by linarith)
    _ ≤ (u q a - u y a) / dist y q := div_le_div_of_nonneg_right hnum hD.le

end DifferentialGeometry.Geometry.Metric.Approximation
