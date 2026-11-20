module

public import DifferentialGeometry.Analysis.Convex.Affine
public import DifferentialGeometry.Geometry.Comparison.FourPoint
public import DifferentialGeometry.Geometry.Metric.L2Product
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

variable {X Z : Type*} [MetricSpace X] [MetricSpace Z] {k : ℕ}

noncomputable def lineCoordinate (γ : ℝ → X) (x : X) : ℝ :=
  (dist x (γ 0) ^ 2 + 1 - dist x (γ 1) ^ 2) / 2

theorem concaveOn_sq_dist_sub_sq_of_isometry
    (hs : fourPointComparison 0 (univ : Set X)) {γ : ℝ → X}
    (hγ : Isometry γ) (x : X) :
    ConcaveOn ℝ univ (fun t => dist x (γ t) ^ 2 - t ^ 2) := by
  have hconv : ConvexOn ℝ univ (fun t => t ^ 2 - dist x (γ t) ^ 2) :=
    convexOn_sq_sub_sq_dist_of_quadratic_side convex_univ
      (fun s _ t _ => by simpa only [Real.dist_eq] using hγ.dist_eq s t) x
      (fun a _ b _ z _ _ ht haz hzb =>
        quadratic_side_comparison_of_fourPointComparison hs (mem_univ a) (mem_univ b)
          (mem_univ z) (mem_univ x) ht haz hzb)
  have hneg := hconv.neg
  change ConcaveOn ℝ univ (fun t => -(t ^ 2 - dist x (γ t) ^ 2)) at hneg
  simpa only [neg_sub] using hneg


theorem sq_dist_isometry_line
    (hs : fourPointComparison 0 (univ : Set X)) {γ : ℝ → X}
    (hγ : Isometry γ) (x : X) (t : ℝ) :
    dist x (γ t) ^ 2 = t ^ 2 - 2 * t * lineCoordinate γ x + dist x (γ 0) ^ 2 := by
  have hn (u : ℝ) : 0 ≤ (dist x (γ u) ^ 2 - u ^ 2) +
      (dist x (γ (-u)) ^ 2 - (-u) ^ 2) := by
    have htri := dist_triangle (γ u) x (γ (-u))
    rw [hγ.dist_eq, Real.dist_eq, dist_comm (γ u) x] at htri
    have harg : |u - -u| = 2 * |u| := by
      rw [show u - -u = 2 * u by ring, abs_mul]
      norm_num
    rw [harg] at htri
    have hsq := mul_self_le_mul_self (by positivity : 0 ≤ 2 * |u|) htri
    nlinarith [sq_nonneg (dist x (γ u) - dist x (γ (-u))), sq_abs u]
  have h := (concaveOn_sq_dist_sub_sq_of_isometry hs hγ x).eq_affine_of_add_neg_nonneg hn t
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, one_pow] at h
  dsimp [lineCoordinate]
  linarith

theorem sq_dist_isometry_line_projection
    (hs : fourPointComparison 0 (univ : Set X)) {γ : ℝ → X}
    (hγ : Isometry γ) (x : X) (t : ℝ) :
    dist x (γ t) ^ 2 = (t - lineCoordinate γ x) ^ 2 +
      dist x (γ (lineCoordinate γ x)) ^ 2 := by
  have ht := sq_dist_isometry_line hs hγ x t
  have hb := sq_dist_isometry_line hs hγ x (lineCoordinate γ x)
  nlinarith

theorem existsUnique_line_distance_parameters
    (hs : fourPointComparison 0 (univ : Set X)) {γ : ℝ → X}
    (hγ : Isometry γ) (x : X) :
    ∃! bh : ℝ × ℝ, 0 ≤ bh.2 ∧
      ∀ t : ℝ, dist x (γ t) ^ 2 = (t - bh.1) ^ 2 + bh.2 ^ 2 := by
  refine ⟨(lineCoordinate γ x, dist x (γ (lineCoordinate γ x))),
    ⟨dist_nonneg, sq_dist_isometry_line_projection hs hγ x⟩, ?_⟩
  rintro ⟨b, h⟩ ⟨hh, heq⟩
  have hzero := heq 0
  have hone := heq 1
  have hb : b = lineCoordinate γ x := by dsimp [lineCoordinate]; nlinarith
  apply Prod.ext hb
  have hheight := heq b
  have hd : 0 ≤ dist x (γ (lineCoordinate γ x)) := dist_nonneg
  rw [hb] at hheight
  nlinarith

theorem dist_line_projection_le
    (hs : fourPointComparison 0 (univ : Set X)) {γ : ℝ → X}
    (hγ : Isometry γ) (x : X) (t : ℝ) :
    dist x (γ (lineCoordinate γ x)) ≤ dist x (γ t) := by
  have h := sq_dist_isometry_line_projection hs hγ x t
  nlinarith [dist_nonneg (x := x) (y := γ t),
    dist_nonneg (x := x) (y := γ (lineCoordinate γ x)), sq_nonneg (t - lineCoordinate γ x)]

theorem dist_line_projection_eq_iff
    (hs : fourPointComparison 0 (univ : Set X)) {γ : ℝ → X}
    (hγ : Isometry γ) (x : X) (t : ℝ) :
    dist x (γ t) = dist x (γ (lineCoordinate γ x)) ↔ t = lineCoordinate γ x := by
  constructor
  · intro heq
    have h := sq_dist_isometry_line_projection hs hγ x t
    rw [heq] at h
    nlinarith [sq_nonneg (t - lineCoordinate γ x)]
  · rintro rfl
    rfl

theorem existsUnique_nearest_point_on_isometry_line
    (hs : fourPointComparison 0 (univ : Set X)) {γ : ℝ → X}
    (hγ : Isometry γ) (x : X) :
    ∃! y : X, y ∈ range γ ∧ ∀ z ∈ range γ, dist x y ≤ dist x z := by
  refine ⟨γ (lineCoordinate γ x), ⟨mem_range_self _, ?_⟩, ?_⟩
  · rintro z ⟨t, rfl⟩
    exact dist_line_projection_le hs hγ x t
  · rintro y ⟨⟨t, rfl⟩, hy⟩
    have h := le_antisymm (hy _ (mem_range_self _)) (dist_line_projection_le hs hγ x t)
    exact congrArg γ ((dist_line_projection_eq_iff hs hγ x t).mp h)

theorem lineCoordinate_apply_isometry {γ : ℝ → X} (hγ : Isometry γ) (t : ℝ) :
    lineCoordinate γ (γ t) = t := by
  unfold lineCoordinate
  simp only [hγ.dist_eq, Real.dist_eq, sq_abs]
  ring

theorem lineCoordinate_affine_of_dist
    (hs : fourPointComparison 0 (univ : Set X)) {γ : ℝ → X} (hγ : Isometry γ)
    {a b z : X} {u : ℝ} (hu : u ∈ Icc 0 1)
    (haz : dist a z = u * dist a b) (hzb : dist z b = (1 - u) * dist a b) :
    lineCoordinate γ z = (1 - u) * lineCoordinate γ a + u * lineCoordinate γ b := by
  let δ := lineCoordinate γ z - (1 - u) * lineCoordinate γ a - u * lineCoordinate γ b
  let C := dist z (γ 0) ^ 2 - (1 - u) * dist a (γ 0) ^ 2 -
    u * dist b (γ 0) ^ 2 + u * (1 - u) * dist a b ^ 2
  have hnonneg (t : ℝ) : 0 ≤ C - 2 * t * δ := by
    have h := quadratic_side_comparison_of_fourPointComparison hs
      (mem_univ a) (mem_univ b) (mem_univ z) (mem_univ (γ t)) hu haz hzb
    rw [dist_comm (γ t) a, dist_comm (γ t) b, dist_comm (γ t) z,
      sq_dist_isometry_line hs hγ a t, sq_dist_isometry_line hs hγ b t,
      sq_dist_isometry_line hs hγ z t] at h
    dsimp [C, δ]
    nlinarith
  have hδ : δ = 0 := by
    by_contra h
    have heq : 2 * ((C + 1) / (2 * δ)) * δ = C + 1 := by field_simp
    have hh := hnonneg ((C + 1) / (2 * δ))
    rw [heq] at hh
    linarith
  dsimp [δ] at hδ
  linarith

theorem lineCoordinate_eq_euclidean_coordinate_of_aligned_isometry
    (e : X ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × Z))
    {γ : ℝ → X} {z : Z} {j : Fin k}
    (halign : ∀ t, e (γ t) = WithLp.toLp 2 (PiLp.single 2 j t, z)) (x : X) :
    lineCoordinate γ x = (e x).fst j := by
  have hd (t : ℝ) := WithLp.prod_dist_sq_eq_add_sq (e x) (e (γ t))
  have hzero := hd 0
  have hone := hd 1
  rw [e.dist_eq, halign] at hzero hone
  change dist x (γ 0) ^ 2 = dist (e x).fst (PiLp.single 2 j 0) ^ 2 + dist (e x).snd z ^ 2 at hzero
  change dist x (γ 1) ^ 2 = dist (e x).fst (PiLp.single 2 j 1) ^ 2 + dist (e x).snd z ^ 2 at hone
  rw [(PiLp.single_eq_zero_iff 2 j).mpr rfl, dist_zero_right] at hzero
  rw [dist_eq_norm, norm_sub_sq_real] at hone
  have hinner : inner ℝ (e x).fst (PiLp.single 2 j (1 : ℝ)) = (e x).fst j := by
    simpa only [EuclideanSpace.single, one_mul, conj_trivial] using
      EuclideanSpace.inner_single_right j (1 : ℝ) (e x).fst
  rw [hinner, PiLp.norm_single, norm_one, one_pow] at hone
  unfold lineCoordinate
  linarith

end DifferentialGeometry.Geometry.Comparison.Toponogov
