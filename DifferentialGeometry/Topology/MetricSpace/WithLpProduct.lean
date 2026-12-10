module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.InnerProductSpace.PiL2

public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology.MetricSpace

theorem withLp_prod_ext {α β : Type*} {u v : WithLp 2 (α × β)} (h1 : u.fst = v.fst)
    (h2 : u.snd = v.snd) : u = v :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

theorem dist_withLp_prod {W : Type*} [PseudoMetricSpace W]
    (p q : WithLp 2 (ℝ × W)) :
    dist p q = Real.sqrt (dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2) := by
  rw [WithLp.prod_dist_eq_add (by norm_num), Real.sqrt_eq_rpow]
  norm_num

theorem dist_withLp_prod_sq {W : Type*} [PseudoMetricSpace W]
    (p q : WithLp 2 (ℝ × W)) :
    dist p q ^ 2 = dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2 := by
  rw [dist_withLp_prod, Real.sq_sqrt (by positivity)]

theorem dist_withLp_prod_fst_add {W : Type*} [PseudoMetricSpace W] (l : ℝ)
    (p q : WithLp 2 (ℝ × W)) :
    dist (WithLp.toLp 2 (p.fst + l, p.snd)) (WithLp.toLp 2 (q.fst + l, q.snd)) =
      dist p q := by
  rw [dist_withLp_prod, dist_withLp_prod]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  congr 1
  rw [Real.dist_eq, Real.dist_eq]
  congr 1
  ring_nf

theorem dist_withLp_prod_fst_add_self {W : Type*} [PseudoMetricSpace W] (l : ℝ)
    (p : WithLp 2 (ℝ × W)) :
    dist p (WithLp.toLp 2 (p.fst + l, p.snd)) = |l| := by
  rw [dist_withLp_prod]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_self, Real.dist_eq]
  rw [show p.fst - (p.fst + l) = -l by ring, abs_neg, zero_pow (by norm_num), add_zero,
    sq_abs]
  exact Real.sqrt_sq_eq_abs l

theorem isometry_withLp_prod_fst_add {W : Type*} [PseudoMetricSpace W] (l : ℝ) :
    Isometry (fun p : WithLp 2 (ℝ × W) => WithLp.toLp 2 (p.fst + l, p.snd)) :=
  Isometry.of_dist_eq fun p q => dist_withLp_prod_fst_add l p q

theorem norm_toLp_le_abs_add_abs (x y : ℝ) :
    ‖(WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2))‖ ≤ |x| + |y| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have h : x ^ 2 + y ^ 2 ≤ (|x| + |y|) ^ 2 := by
    nlinarith [abs_nonneg x, abs_nonneg y, sq_abs x, sq_abs y]
  calc Real.sqrt (x ^ 2 + y ^ 2) ≤ Real.sqrt ((|x| + |y|) ^ 2) := Real.sqrt_le_sqrt h
    _ = |x| + |y| := Real.sqrt_sq (by positivity)

namespace WithLp

theorem dist_toLp_fst_zero (x : _root_.WithLp 2 (ℝ × ℝ)) :
    dist x (_root_.WithLp.toLp 2 (x.fst, (0 : ℝ))) = |x.snd| := by
  rw [_root_.WithLp.prod_dist_eq_of_L2]
  simp [Real.sqrt_sq_eq_abs]

theorem dist_toLp_zero_eq_abs (t : ℝ) :
    dist (_root_.WithLp.toLp 2 (t, (0 : ℝ))) (0 : _root_.WithLp 2 (ℝ × ℝ)) = |t| := by
  rw [_root_.WithLp.prod_dist_eq_of_L2]
  simp [Real.sqrt_sq_eq_abs]

theorem dist_toLp_eq_dist_of_same_snd {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (u v : α) (y : β) :
    dist (_root_.WithLp.toLp 2 (u, y)) (_root_.WithLp.toLp 2 (v, y)) = dist u v := by
  rw [_root_.WithLp.prod_dist_eq_add (by norm_num)]
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  have hf : (_root_.WithLp.toLp 2 (u, y)).fst = u := rfl
  have hf' : (_root_.WithLp.toLp 2 (v, y)).fst = v := rfl
  have hs : (_root_.WithLp.toLp 2 (u, y)).snd = y := rfl
  have hs' : (_root_.WithLp.toLp 2 (v, y)).snd = y := rfl
  rw [h2, hf, hf', hs, hs', dist_self, Real.zero_rpow (by norm_num), add_zero,
    ← Real.rpow_mul dist_nonneg]
  norm_num

end WithLp

end DifferentialGeometry.Topology.MetricSpace
