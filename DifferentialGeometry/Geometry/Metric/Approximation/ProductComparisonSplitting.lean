module

public import Mathlib.Logic.Function.Basic
public import DifferentialGeometry.Geometry.Metric.Approximation.Bilipschitz
public import DifferentialGeometry.Geometry.Metric.Approximation.RealSplitting

public section

open Function

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Metric.Approximation

universe u v

theorem hasEuclideanSplitting_one_of_bilipschitz_product {X : Type u} [MetricSpace X]
    {Y : Type v} [MetricSpace Y] {p : X} {y₀ : Y} {β a : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (ha : 0 ≤ a) (ha1 : a < 1) (herr : 2 * a * (β⁻¹ + β) < β / 4)
    (F : X → WithLp 2 (ℝ × Y)) (hbase : F p = WithLp.toLp 2 (0, y₀))
    (hdist : ∀ x x', dist x p ≤ β⁻¹ + β → dist x' p ≤ β⁻¹ + β →
      (1 - a) * dist x x' ≤ dist (F x) (F x') ∧ dist (F x) (F x') ≤ (1 + a) * dist x x')
    (hcov : ∀ y, dist y (WithLp.toLp 2 ((0 : ℝ), y₀)) ≤ β⁻¹ + β - β / 4 →
      ∃ x, dist x p ≤ β⁻¹ + β ∧ dist y (F x) < β / 4) :
    SplittingRank.HasEuclideanSplitting.{u, v} p 1 β := by
  have hε : 0 < β / 4 := by positivity
  have hεR : β / 4 < β⁻¹ + β := by
    have := inv_pos.mpr hβ
    linarith
  let f : PointedBallApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) (β⁻¹ + β) (β / 4) :=
    PointedBallApprox.ofBilipschitz ⟨ha, ha1⟩ hε hεR herr (fun x => F x.val) hbase
      (fun x x' => hdist x.val x'.val x.property x'.property)
      (fun y hy => by
        obtain ⟨x, hx, hxy⟩ := hcov y hy
        exact ⟨⟨x, hx⟩, hxy⟩)
  exact hasEuclideanSplitting_one_iff.mpr
    ⟨Y, inferInstance, y₀, ⟨f.toKleinerLott hβ hβ1⟩⟩

theorem hasEuclideanSplitting_of_coordinate_bounds {Xs : Type u} [MetricSpace Xs] {p₀ : Xs}
    {β a c : ℝ} (hβ : 0 < β) (hβ1 : β < 1) (ha : 0 ≤ a) (ha1 : a < 1)
    (herr : 2 * a * (β⁻¹ + β) < β / 4) {T : Type} (Φ : Xs → ℝ) (τ : Xs → T)
    (dT : T → T → ℝ) (hbase : Φ p₀ = 0)
    (hdist : ∀ x x', dist x p₀ ≤ β⁻¹ + β → dist x' p₀ ≤ β⁻¹ + β →
      (1 - a) * dist x x' ≤ Real.sqrt ((Φ x - Φ x') ^ 2 + (c * dT (τ x) (τ x')) ^ 2) ∧
        Real.sqrt ((Φ x - Φ x') ^ 2 + (c * dT (τ x) (τ x')) ^ 2) ≤ (1 + a) * dist x x')
    (hcov : ∀ (s : ℝ) (t : T),
      Real.sqrt (s ^ 2 + (c * dT t (τ p₀)) ^ 2) ≤ β⁻¹ + β - β / 4 →
        ∃ x, dist x p₀ ≤ β⁻¹ + β ∧ Real.sqrt ((s - Φ x) ^ 2 + (c * dT t (τ x)) ^ 2) < β / 4)
    {Y : Type} [MetricSpace Y] (φT : T → Y) (hφT : Surjective φT)
    (hdY : ∀ t t', dist (φT t) (φT t') = c * dT t t') :
    SplittingRank.HasEuclideanSplitting.{u, 0} p₀ 1 β := by
  have hd : ∀ (u u' : ℝ) (t t' : T),
      dist (WithLp.toLp 2 (u, φT t) : WithLp 2 (ℝ × Y)) (WithLp.toLp 2 (u', φT t')) =
        Real.sqrt ((u - u') ^ 2 + (c * dT t t') ^ 2) := by
    intro u u' t t'
    have h := WithLp.prod_dist_sq_eq_add_sq (WithLp.toLp 2 (u, φT t) : WithLp 2 (ℝ × Y))
      (WithLp.toLp 2 (u', φT t'))
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.dist_eq, sq_abs, hdY] at h
    rw [← h, Real.sqrt_sq dist_nonneg]
  refine hasEuclideanSplitting_one_of_bilipschitz_product hβ hβ1 ha ha1 herr
    (fun x => WithLp.toLp 2 (Φ x, φT (τ x))) (by rw [hbase]) (fun x x' hx hx' => ?_)
    (fun y hy => ?_)
  · rw [hd]
    exact hdist x x' hx hx'
  · obtain ⟨t, ht⟩ := hφT y.snd
    have hy' : y = WithLp.toLp 2 (y.fst, φT t) := by
      rw [ht]
      rfl
    rw [hy', hd, sub_zero] at hy
    obtain ⟨x, hx, hxy⟩ := hcov y.fst t hy
    refine ⟨x, hx, ?_⟩
    rw [hy', hd]
    exact hxy

end DifferentialGeometry.Geometry.Metric.Approximation
