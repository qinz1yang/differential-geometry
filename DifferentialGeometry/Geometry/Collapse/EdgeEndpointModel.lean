import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.UniformSpace.UniformConvergence
import DifferentialGeometry.Geometry.Collapse.FiniteSurface.VerticalSegment
import DifferentialGeometry.Geometry.Metric.Approximation.EndpointModel

set_option autoImplicit false

noncomputable section

open Set Filter Metric

namespace DifferentialGeometry.Geometry.Collapse

section PlaneDistance

theorem abs_dist_sub_abs_snd_le (a b : WithLp 2 (ℝ × ℝ)) :
    |dist a b - abs (a.snd - b.snd)| ≤ |a.fst - b.fst| := by
  rw [WithLp.prod_dist_eq_of_L2, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  set u := a.fst - b.fst
  set v := a.snd - b.snd
  have h1 : |v| ≤ Real.sqrt (u ^ 2 + v ^ 2) := Real.abs_le_sqrt (by nlinarith [sq_nonneg u])
  have h2 : Real.sqrt (u ^ 2 + v ^ 2) ≤ |u| + |v| := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg u, abs_nonneg v, sq_abs u, sq_abs v, abs_mul_abs_self u,
      abs_mul_abs_self v]
  rw [abs_le]
  constructor <;> linarith [abs_nonneg u]

theorem abs_fst_sub_le_dist (a b : WithLp 2 (ℝ × ℝ)) : |a.fst - b.fst| ≤ dist a b := by
  rw [WithLp.prod_dist_eq_of_L2, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (a.snd - b.snd)])

theorem abs_snd_sub_le_dist (a b : WithLp 2 (ℝ × ℝ)) : |a.snd - b.snd| ≤ dist a b := by
  rw [WithLp.prod_dist_eq_of_L2, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (a.fst - b.fst)])

theorem dist_le_abs_fst_add_abs_snd (a b : WithLp 2 (ℝ × ℝ)) :
    dist a b ≤ |a.fst - b.fst| + |a.snd - b.snd| := by
  have h := abs_dist_sub_abs_snd_le a b
  linarith [(abs_le.mp h).2]

theorem dist_toLp_same_snd {W : Type*} [PseudoMetricSpace W] (t t' : ℝ) (w : W) :
    dist (WithLp.toLp 2 (t, w)) (WithLp.toLp 2 (t', w)) = |t - t'| := by
  rw [dist_withLp_two_prod]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_self, Real.dist_eq]
  rw [sq_abs, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq_eq_abs]

theorem dist_toLp_zero_fst {W : Type*} [PseudoMetricSpace W] (w w' : W) :
    dist (WithLp.toLp 2 ((0 : ℝ), w)) (WithLp.toLp 2 ((0 : ℝ), w')) = dist w w' := by
  rw [dist_withLp_two_prod]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_self]
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num, zero_add, Real.sqrt_sq dist_nonneg]

end PlaneDistance

section Endpoint

variable {N : Type*} [MetricSpace N] {W : Type*} [MetricSpace W]

def edgeEndpointHeight {S : Type*} (Q : S → WithLp 2 (ℝ × ℝ)) (j : N → S)
    (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) (w : W) : ℝ :=
  (Q (j (Φ.symm (WithLp.toLp 2 ((0 : ℝ), w))))).snd

theorem eventually_edgeEndpointModel {M : ℕ → Type*} [∀ i, MetricSpace (M i)]
    (j : ∀ i, N → M i) (q : N)
    (hdist : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball q R, ∀ y ∈ ball q R,
      |dist (j i x) (j i y) - dist x y| < ε)
    (hcov : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y ∈ ball (j i q) R,
      ∃ x ∈ ball q (R + 1), dist (j i x) y < ε)
    (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) {z₀ : W} (hΦq : Φ q = WithLp.toLp 2 ((0 : ℝ), z₀))
    {Δ τ : ℝ} (hΔ : 1 ≤ Δ) (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 1000)
    (Q : ∀ i, M i → WithLp 2 (ℝ × ℝ)) (hQp : ∀ i, Q i (j i q) = 0)
    (hQdist : ∀ i, ∀ x ∈ ball (j i q) (200 * Δ), ∀ y ∈ ball (j i q) (200 * Δ),
      |dist (Q i x) (Q i y) - dist x y| ≤ τ * Δ)
    (hheight : ∀ i, ∀ x ∈ ball (j i q) (200 * Δ), 0 ≤ (Q i x).snd)
    (hdense : ∀ i, ∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * Δ → z.snd ∈ Icc 0 (100 * Δ) →
      ∃ y ∈ ball (j i q) (200 * Δ), dist (Q i y) z ≤ τ * Δ)
    (hcoord : TendstoUniformlyOn (fun i x => (Q i (j i x)).fst)
      (fun x => (Φ x).fst) atTop (closedBall q (100 * Δ))) :
    ∀ᶠ i in atTop,
      edgeEndpointHeight (Q i) (j i) Φ z₀ = 0 ∧
      (∀ w ∈ closedBall z₀ (10 * Δ), 0 ≤ edgeEndpointHeight (Q i) (j i) Φ w) ∧
      (∀ w ∈ closedBall z₀ (10 * Δ), ∀ w' ∈ closedBall z₀ (10 * Δ),
        |dist (edgeEndpointHeight (Q i) (j i) Φ w) (edgeEndpointHeight (Q i) (j i) Φ w') -
          dist w w'| ≤ 2 * τ * Δ) ∧
      ∀ s ∈ Icc (0 : ℝ) (10 * Δ), ∃ w ∈ closedBall z₀ (10 * Δ),
        |edgeEndpointHeight (Q i) (j i) Φ w - s| ≤ 13 * τ * Δ := by
  exact DifferentialGeometry.Geometry.Metric.eventually_endpoint_model_of_metric_approximation
    j q hdist hcov Φ hΦq hΔ hτ hτ1 Q hQp hQdist hheight hdense hcoord

theorem exists_edgeEndpointModel {M : ℕ → Type*} [∀ i, MetricSpace (M i)]
    (j : ∀ i, N → M i) (q : N)
    (hdist : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ ball q R, ∀ y ∈ ball q R,
      |dist (j i x) (j i y) - dist x y| < ε)
    (hcov : ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ y ∈ ball (j i q) R,
      ∃ x ∈ ball q (R + 1), dist (j i x) y < ε)
    (Φ : N ≃ᵢ WithLp 2 (ℝ × W)) {z₀ : W} (hΦq : Φ q = WithLp.toLp 2 ((0 : ℝ), z₀))
    {Δ τ : ℝ} (hΔ : 1 ≤ Δ) (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 1000)
    (Q : ∀ i, M i → WithLp 2 (ℝ × ℝ)) (hQp : ∀ i, Q i (j i q) = 0)
    (hQdist : ∀ i, ∀ x ∈ ball (j i q) (200 * Δ), ∀ y ∈ ball (j i q) (200 * Δ),
      |dist (Q i x) (Q i y) - dist x y| ≤ τ * Δ)
    (hheight : ∀ i, ∀ x ∈ ball (j i q) (200 * Δ), 0 ≤ (Q i x).snd)
    (hdense : ∀ i, ∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * Δ → z.snd ∈ Icc 0 (100 * Δ) →
      ∃ y ∈ ball (j i q) (200 * Δ), dist (Q i y) z ≤ τ * Δ)
    (hcoord : TendstoUniformlyOn (fun i x => (Q i (j i x)).fst)
      (fun x => (Φ x).fst) atTop (closedBall q (100 * Δ))) :
    ∃ e : W → ℝ, e z₀ = 0 ∧
      (∀ w ∈ closedBall z₀ (10 * Δ), 0 ≤ e w) ∧
      (∀ w ∈ closedBall z₀ (10 * Δ), ∀ w' ∈ closedBall z₀ (10 * Δ),
        |dist (e w) (e w') - dist w w'| ≤ 20 * τ * Δ) ∧
      (∀ s ∈ Icc (0 : ℝ) (10 * Δ), ∃ w ∈ closedBall z₀ (10 * Δ), |e w - s| ≤ 20 * τ * Δ) ∧
      (∀ w, dist w z₀ / Δ ≤ 10 → 0 ≤ e w / Δ) ∧
      (∀ w w', dist w z₀ / Δ ≤ 10 → dist w' z₀ / Δ ≤ 10 →
        |dist (e w / Δ) (e w' / Δ) - dist w w' / Δ| ≤ 20 * τ) ∧
      ∀ s ∈ Icc (0 : ℝ) 10, ∃ w, dist w z₀ / Δ ≤ 10 ∧ |e w / Δ - s| ≤ 20 * τ := by
  exact DifferentialGeometry.Geometry.Metric.exists_endpoint_model_of_metric_approximation
    j q hdist hcov Φ hΦq hΔ hτ hτ1 Q hQp hQdist hheight hdense hcoord

end Endpoint

end DifferentialGeometry.Geometry.Collapse
