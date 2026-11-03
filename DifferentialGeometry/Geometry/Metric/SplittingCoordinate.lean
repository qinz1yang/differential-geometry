module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import DifferentialGeometry.Geometry.Metric.L2Product

@[expose] public section

set_option autoImplicit false

open WithLp

namespace DifferentialGeometry.MetricGeometry

variable {N F Y : Type*} [MetricSpace N] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MetricSpace Y]

theorem inner_fst_sub_eq_sq_dist_sub (I : N ≃ᵢ WithLp 2 (F × Y)) (x : N) (u₀ : F) (y₀ : Y)
    (v : F) {s : ℝ} (hs : s ≠ 0) :
    inner ℝ ((I x).fst - u₀) v =
      (dist x (I.symm (toLp 2 (u₀ - s • v, y₀))) ^ 2 -
        dist x (I.symm (toLp 2 (u₀ + s • v, y₀))) ^ 2) / (4 * s) := by
  rw [← I.dist_eq, ← I.dist_eq, I.apply_symm_apply, I.apply_symm_apply,
    prod_dist_sq_eq_add_sq, prod_dist_sq_eq_add_sq]
  simp only [toLp_fst, toLp_snd, dist_eq_norm]
  rw [eq_div_iff (by positivity : (4 : ℝ) * s ≠ 0),
    show (I x).fst - (u₀ - s • v) = ((I x).fst - u₀) + s • v by abel,
    show (I x).fst - (u₀ + s • v) = ((I x).fst - u₀) - s • v by abel]
  have h1 := norm_add_sq_real ((I x).fst - u₀) (s • v)
  have h2 := norm_sub_sq_real ((I x).fst - u₀) (s • v)
  rw [real_inner_smul_right] at h1 h2
  rw [h1, h2]
  ring

theorem slice_mem_of_dist_add_eq {E : Type*} [MetricSpace E] (I : N ≃ᵢ WithLp 2 (E × Y))
    {u : E} {x y z : N} (hx : (I x).fst = u) (hy : (I y).fst = u)
    (hz : dist x z + dist z y = dist x y) : (I z).fst = u := by
  have hxe : I x = toLp 2 (u, (I x).snd) := by
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext hx rfl
  have hye : I y = toLp 2 (u, (I y).snd) := by
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext hy rfl
  apply WithLp.fst_eq_of_dist_add_eq u (I x).snd (I y).snd (I z)
  have hxy : dist x y = dist (I x).snd (I y).snd :=
    calc dist x y = dist (I x) (I y) := (I.dist_eq x y).symm
      _ = dist (toLp 2 (u, (I x).snd)) (toLp 2 (u, (I y).snd)) := by rw [← hxe, ← hye]
      _ = dist (I x).snd (I y).snd := (WithLp.isometry_prodMk_left (Y := Y) u).dist_eq (I x).snd (I y).snd
  rw [← hxe, ← hye, I.dist_eq, I.dist_eq, ← hxy, hz]

end DifferentialGeometry.MetricGeometry
