import Mathlib.Topology.MetricSpace.Pseudo.Defs
import DifferentialGeometry.Analysis.InnerProductSpace.AdjustmentLocalityBLOC

set_option autoImplicit false

noncomputable section

open Set Metric

namespace DifferentialGeometry.Analysis

theorem am_radius_chain_BLOC {R ρq σu σx ρp : ℝ} (h₁ : 4 / 5 * ρq ≤ R) (h₂ : 3 / 5 * σu ≤ ρq)
    (h₃ : 3 / 5 * σx ≤ σu) (h₄ : 3 / 5 * ρp ≤ σx) : 108 / 625 * ρp ≤ R := by
  linarith

theorem radius_gt_two_BLOC {R ρ rb : ℝ} (hrb : 0 ≤ rb) (hρ : 20 * rb < ρ)
    (hR : 108 / 625 * ρ ≤ R) : 2160 / 625 * rb < 108 / 625 * ρ ∧ 2 * rb < R :=
  ⟨by linarith, by linarith⟩

theorem dist_lt_of_window_BLOC {X : Type*} [PseudoMetricSpace X] {x y : X} {Ry Rx : ℝ}
    (h : (closedBall y Ry ∩ ball x Rx).Nonempty) : dist y x < Ry + Rx := by
  obtain ⟨w, hwy, hwx⟩ := h
  rw [mem_closedBall] at hwy
  rw [mem_ball] at hwx
  calc dist y x ≤ dist y w + dist w x := dist_triangle y w x
    _ < Ry + Rx := by rw [dist_comm y w]; linarith

theorem contributor_dist_lt_BLOC {d b ry rx sρ : ℝ} (hd : d < 80 * b * ry + 8 * b * rx)
    (hb : 0 ≤ b) (hrx : 0 ≤ rx) (hy : ry ≤ 5 / 3 * rx) (hx : rx ≤ 5 / 3 * sρ) :
    d < 250 * b * sρ := by
  have h1 : b * ry ≤ b * (5 / 3 * rx) := mul_le_mul_of_nonneg_left hy hb
  have h2 : b * rx ≤ b * (5 / 3 * sρ) := mul_le_mul_of_nonneg_left hx hb
  have h3 : 0 ≤ b * sρ := mul_nonneg hb (by linarith)
  nlinarith

theorem buffer_le_BLOC {ε sj ρ : ℝ} (hε : 0 < ε) (hsj : sj ≤ ε / 10000) (hρ : 0 ≤ ρ) :
    250 * ε⁻¹ * (sj * ρ) ≤ ρ / 40 := by
  have h1 : ε⁻¹ * sj ≤ 1 / 10000 := by
    rw [inv_mul_le_iff₀ hε]
    linarith
  have h2 : ε⁻¹ * sj * ρ ≤ 1 / 10000 * ρ := mul_le_mul_of_nonneg_right h1 hρ
  have h3 : 250 * ε⁻¹ * (sj * ρ) = 250 * (ε⁻¹ * sj * ρ) := by ring
  rw [h3]
  linarith

theorem contributor_near_BLOC {X : Type*} [PseudoMetricSpace X] {x y : X} {ε ry rx sj ρ : ℝ}
    (h : (closedBall y (80 * ε⁻¹ * ry) ∩ ball x (8 * ε⁻¹ * rx)).Nonempty) (hε : 0 < ε)
    (hrx : 0 ≤ rx) (hy : ry ≤ 5 / 3 * rx) (hx : rx ≤ 5 / 3 * (sj * ρ)) (hsj : sj ≤ ε / 10000)
    (hρ : 0 ≤ ρ) :
    dist y x < 250 * ε⁻¹ * (sj * ρ) ∧ 250 * ε⁻¹ * (sj * ρ) ≤ ρ / 40 ∧
      ∀ rb : ℝ, ρ < 40 * rb → dist y x < rb := by
  have hd := contributor_dist_lt_BLOC (dist_lt_of_window_BLOC h) (inv_nonneg.mpr hε.le) hrx hy hx
  have hb := buffer_le_BLOC hε hsj hρ
  exact ⟨hd, hb, fun rb hrb => by linarith⟩

theorem marker_division_BLOC {u v η r : ℝ} (hu : |u - η| < r) (hv : |v - 1| < r) (hη₀ : 0 ≤ η)
    (hη : η ≤ 78) (hr : r < 1) : |u / v - η| < 79 * r / (1 - r) := by
  have hr0 : 0 < r := lt_of_le_of_lt (abs_nonneg _) hu
  have hv' := abs_lt.mp hv
  have hvpos : 0 < v := by linarith
  have h1r : 0 < 1 - r := by linarith
  have hnum : |u - η * v| < 79 * r := by
    have heq : u - η * v = (u - η) + η * (1 - v) := by ring
    have hb : |η * (1 - v)| ≤ 78 * r := by
      rw [abs_mul, abs_of_nonneg hη₀, abs_sub_comm]
      exact mul_le_mul hη hv.le (abs_nonneg _) (by norm_num)
    calc |u - η * v| = |(u - η) + η * (1 - v)| := by rw [heq]
      _ ≤ |u - η| + |η * (1 - v)| := abs_add_le _ _
      _ < r + 78 * r := by linarith
      _ = 79 * r := by ring
  have hdiv : u / v - η = (u - η * v) / v := by field_simp
  rw [hdiv, abs_div, abs_of_pos hvpos, div_lt_div_iff₀ hvpos h1r]
  have hn0 : 0 ≤ |u - η * v| := abs_nonneg _
  nlinarith

theorem height_shift_lt_BLOC {r : ℝ} (hr : r ≤ 1 / 10000) :
    79 * r / (1 - r) < 1 / 100 := by
  have h1r : 0 < 1 - r := by linarith
  rw [div_lt_iff₀ h1r]
  linarith

theorem height_band_BLOC {ηp ηq : ℝ} (hp₀ : 32 ≤ ηp) (hp₁ : ηp ≤ 78) (h : |ηq - ηp| < 1 / 100) :
    31 < ηq ∧ ηq < 79 := by
  have := abs_lt.mp h
  constructor <;> linarith

theorem model_height_band_BLOC {η h R θ : ℝ} (hη₀ : 31 < η) (hη₁ : η < 79) (hh : |h - η| < R * θ)
    (hRθ : R * θ ≤ 1) : 30 < h ∧ h < 80 := by
  have := abs_lt.mp hh
  constructor <;> linarith

theorem boundary_error_lt_BLOC {e ρ rb cj c₃ : ℝ} (hexact : 20 * rb < ρ → e = 0)
    (he : e < cj * ρ) (hc : cj ≤ c₃) (hc₃ : 0 < c₃) (hrb : 0 < rb) (hρ : 0 ≤ ρ) :
    e < 20 * c₃ * rb := by
  by_cases hbig : 20 * rb < ρ
  · rw [hexact hbig]
    positivity
  · have h1 : cj * ρ ≤ c₃ * ρ := mul_le_mul_of_nonneg_right hc hρ
    have h2 : c₃ * ρ ≤ c₃ * (20 * rb) := mul_le_mul_of_nonneg_left (not_lt.mp hbig) hc₃.le
    linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem boundary_error_norm_lt_BLOC (J : H →L[ℝ] F) (hJ : ‖J‖ ≤ 1) {g f : H} {ρ rb cj c₃ : ℝ}
    (hexact : 20 * rb < ρ → J g = J f) (he : ‖g - f‖ < cj * ρ) (hc : cj ≤ c₃) (hc₃ : 0 < c₃)
    (hrb : 0 < rb) (hρ : 0 ≤ ρ) : ‖J (g - f)‖ < 20 * c₃ * rb := by
  refine boundary_error_lt_BLOC (fun hbig => ?_) ?_ hc hc₃ hrb hρ
  · rw [map_sub, hexact hbig, sub_self, norm_zero]
  · calc ‖J (g - f)‖ ≤ ‖J‖ * ‖g - f‖ := J.le_opNorm _
      _ ≤ 1 * ‖g - f‖ := mul_le_mul_of_nonneg_right hJ (norm_nonneg _)
      _ = ‖g - f‖ := one_mul _
      _ < cj * ρ := he

theorem segment_error_lt_BLOC (J : H →L[ℝ] F) {u w : H} {εb : ℝ} (h : ‖J (w - u)‖ < εb) :
    ∀ q ∈ segment ℝ u w, ‖J (q - u)‖ < εb :=
  fun q hq => (segment_norm_sub_le_BLOC J q hq).trans_lt h

end DifferentialGeometry.Analysis
