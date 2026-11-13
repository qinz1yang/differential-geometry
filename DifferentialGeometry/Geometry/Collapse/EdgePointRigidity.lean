module

public import DifferentialGeometry.Geometry.Collapse.TorusModel.NoEdgeOfSplitting
public import DifferentialGeometry.Geometry.Metric.Approximation.HalfPlaneObstruction

@[expose] public section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.MetricGeometry

universe u v

theorem exists_halfPlane_map_of_isEdgePoint {X : Type u} [MetricSpace X] {p : X}
    {Δ b s : ℝ} (hb : b ≤ 1 / 6) (hs : s ≤ 1 / 7) (he : isEdgePoint.{u, v} p Δ b s) :
    0 < b ∧ 0 < s ∧ ∃ π : X → EuclideanSpace ℝ (Fin 2), π p = 0 ∧ (∀ x, 0 ≤ π x 1) ∧
      ∀ x ∈ ball p 6, ∀ y ∈ ball p 6, |(dist x y - ‖π x - π y‖)| ≤ b + s := by
  obtain ⟨Y, mY, q, C, hC, -, ⟨F⟩, ⟨G⟩⟩ := he
  have hb0 := F.error_pos
  have hs0 := G.error_pos
  have hb6 : 6 ≤ b⁻¹ := (le_inv_comm₀ (by norm_num) hb0).mpr (by simpa using hb)
  have hs7 : 7 ≤ s⁻¹ := (le_inv_comm₀ (by norm_num) hs0).mpr (by simpa using hs)
  let π : X → EuclideanSpace ℝ (Fin 2) := fun x =>
    !₂[(F.toFun x).fst, ((G.toFun (F.toFun x).snd : Icc (0 : ℝ) C) : ℝ)]
  refine ⟨hb0, hs0, π, ?_, fun x => (G.toFun (F.toFun x).snd).2.1, ?_⟩
  · have hFp : F.toFun p = WithLp.toLp 2 ((0 : ℝ), q) := F.basepoint
    have hGq : G.toFun q = ⟨0, le_rfl, hC⟩ := G.basepoint
    ext i
    fin_cases i <;> simp [π, hFp, hGq]
  intro x hx y hy
  have hxb : x ∈ ball p b⁻¹ := ball_subset_ball hb6 hx
  have hyb : y ∈ ball p b⁻¹ := ball_subset_ball hb6 hy
  have hFd := F.distortion x hxb y hyb
  have hsq := WithLp.prod_dist_sq_eq_add_sq (F.toFun x) (F.toFun y)
  have hy1 : (F.toFun x).snd ∈ ball q s⁻¹ := by
    have h1 := WithLp.dist_snd_le (F.toFun x) (WithLp.toLp 2 ((0 : ℝ), q))
    have h2 := F.radial_error x hxb
    have h3 : dist x p < 6 := hx
    rw [mem_ball]
    simp only [WithLp.toLp_snd] at h1
    rw [abs_le] at h2
    linarith [h2.2]
  have hy2 : (F.toFun y).snd ∈ ball q s⁻¹ := by
    have h1 := WithLp.dist_snd_le (F.toFun y) (WithLp.toLp 2 ((0 : ℝ), q))
    have h2 := F.radial_error y hyb
    have h3 : dist y p < 6 := hy
    rw [mem_ball]
    simp only [WithLp.toLp_snd] at h1
    rw [abs_le] at h2
    linarith [h2.2]
  have hGd := G.distortion _ hy1 _ hy2
  have hGe : dist (G.toFun (F.toFun x).snd) (G.toFun (F.toFun y).snd) =
      |((G.toFun (F.toFun x).snd : Icc (0 : ℝ) C) : ℝ) -
        ((G.toFun (F.toFun y).snd : Icc (0 : ℝ) C) : ℝ)| := by
    rw [Subtype.dist_eq, Real.dist_eq]
  rw [hGe] at hGd
  have hnorm : ‖π x - π y‖ ^ 2 = ((F.toFun x).fst - (F.toFun y).fst) ^ 2 +
      (((G.toFun (F.toFun x).snd : Icc (0 : ℝ) C) : ℝ) -
        ((G.toFun (F.toFun y).snd : Icc (0 : ℝ) C) : ℝ)) ^ 2 := by
    have : π x - π y = !₂[(F.toFun x).fst - (F.toFun y).fst,
        ((G.toFun (F.toFun x).snd : Icc (0 : ℝ) C) : ℝ) -
          ((G.toFun (F.toFun y).snd : Icc (0 : ℝ) C) : ℝ)] := by
      ext i
      fin_cases i <;> simp [π]
    rw [this, DifferentialGeometry.MetricGeometry.norm_sq_mk]
  have hd1 : dist (F.toFun x).fst (F.toFun y).fst ^ 2 =
      ((F.toFun x).fst - (F.toFun y).fst) ^ 2 := by
    rw [Real.dist_eq, sq_abs]
  generalize hg1 : ((G.toFun (F.toFun x).snd : Icc (0 : ℝ) C) : ℝ) = g₁ at hnorm hGd
  generalize hg2 : ((G.toFun (F.toFun y).snd : Icc (0 : ℝ) C) : ℝ) = g₂ at hnorm hGd
  generalize hdd : dist (F.toFun x).snd (F.toFun y).snd = d at hsq hGd
  have hd0 : 0 ≤ d := hdd ▸ dist_nonneg
  have hP := abs_sub_le_of_sq (P := dist (F.toFun x) (F.toFun y))
    (Q := ‖π x - π y‖) (A := (F.toFun x).fst - (F.toFun y).fst) (d := d) (e := |g₁ - g₂|)
    dist_nonneg (norm_nonneg _) hd0 (abs_nonneg _) (by rw [hsq, hd1]) (by rw [hnorm, sq_abs])
  have hGd' : |(d - |g₁ - g₂|)| ≤ s := by
    rw [abs_sub_comm]
    exact hGd
  have h6 := abs_sub_le (dist x y) (dist (F.toFun x) (F.toFun y)) ‖π x - π y‖
  rw [abs_sub_comm (dist x y) (dist (F.toFun x) (F.toFun y))] at h6
  linarith

theorem normSq_sub_le_of_halfPlane (z w : EuclideanSpace ℝ (Fin 2)) (h0 : 0 ≤ z 0 * w 0)
    (hz : 0 ≤ z 1) (hw : 0 ≤ w 1) : ‖z - w‖ ^ 2 ≤ ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [DifferentialGeometry.MetricGeometry.norm_sq_fin_two, DifferentialGeometry.MetricGeometry.norm_sq_fin_two, DifferentialGeometry.MetricGeometry.norm_sq_fin_two]
  simp only [PiLp.sub_apply]
  nlinarith [mul_nonneg hz hw]

theorem exists_pair_mul_nonneg (a₁ a₂ a₃ : ℝ) :
    0 ≤ a₁ * a₂ ∨ 0 ≤ a₁ * a₃ ∨ 0 ≤ a₂ * a₃ := by
  by_contra h
  simp only [not_or, not_le] at h
  obtain ⟨h12, h13, h23⟩ := h
  nlinarith [mul_pos_of_neg_of_neg h13 h23, sq_nonneg a₃, mul_nonneg (sq_nonneg a₃)
    (le_of_lt (neg_pos.mpr h12))]

theorem not_isEdgePoint_of_three_points {X : Type u} [MetricSpace X] {p x₁ x₂ x₃ : X}
    {Δ b s r D : ℝ} (hb : b ≤ 1 / 6) (hs : s ≤ 1 / 7) (hr : r < 6)
    (h₁ : dist x₁ p ≤ r) (h₂ : dist x₂ p ≤ r) (h₃ : dist x₃ p ≤ r)
    (h₁₂ : D ≤ dist x₁ x₂) (h₁₃ : D ≤ dist x₁ x₃) (h₂₃ : D ≤ dist x₂ x₃)
    (hD : b + s ≤ D) (hgap : 2 * (r + (b + s)) ^ 2 < (D - (b + s)) ^ 2) :
    ¬ isEdgePoint.{u, v} p Δ b s := by
  intro he
  obtain ⟨hb0, hs0, π, hp, hH, hπ⟩ := exists_halfPlane_map_of_isEdgePoint hb hs he
  have hpb : p ∈ ball p 6 := mem_ball_self (by norm_num)
  have hmem : ∀ x : X, dist x p ≤ r → x ∈ ball p 6 := fun x hx => by
    rw [mem_ball]
    linarith
  have hnorm : ∀ x : X, dist x p ≤ r → ‖π x‖ ^ 2 ≤ (r + (b + s)) ^ 2 := by
    intro x hx
    have h := hπ x (hmem x hx) p hpb
    rw [hp, sub_zero, abs_le] at h
    have h0 := norm_nonneg (π x)
    have h1 : ‖π x‖ ≤ r + (b + s) := by linarith [h.1]
    exact pow_le_pow_left₀ h0 h1 2
  have hdist : ∀ x y : X, dist x p ≤ r → dist y p ≤ r → D ≤ dist x y →
      (D - (b + s)) ^ 2 ≤ ‖π x - π y‖ ^ 2 := by
    intro x y hx hy hxy
    have h := hπ x (hmem x hx) y (hmem y hy)
    rw [abs_le] at h
    have h1 : D - (b + s) ≤ ‖π x - π y‖ := by linarith [h.2]
    exact pow_le_pow_left₀ (by linarith) h1 2
  have key : ∀ x y : X, dist x p ≤ r → dist y p ≤ r → D ≤ dist x y →
      0 ≤ π x 0 * π y 0 → False := by
    intro x y hx hy hxy h0
    have h1 := normSq_sub_le_of_halfPlane (π x) (π y) h0 (hH x) (hH y)
    have h2 := hdist x y hx hy hxy
    have h3 := hnorm x hx
    have h4 := hnorm y hy
    linarith
  rcases exists_pair_mul_nonneg (π x₁ 0) (π x₂ 0) (π x₃ 0) with h | h | h
  · exact key x₁ x₂ h₁ h₂ h₁₂ h
  · exact key x₁ x₃ h₁ h₃ h₁₃ h
  · exact key x₂ x₃ h₂ h₃ h₂₃ h

theorem not_isEdgePoint_sup_plane {Δ b s : ℝ} (hb : b ≤ 1 / 200) (hs : s ≤ 1 / 200) :
    ¬ isEdgePoint.{0, v} ((0, 0) : ℝ × ℝ) Δ b s := by
  intro he
  have hb6 : b ≤ 1 / 6 := by linarith
  have hs7 : s ≤ 1 / 7 := by linarith
  obtain ⟨hb0, hs0, -⟩ := exists_halfPlane_map_of_isEdgePoint hb6 hs7 he
  refine not_isEdgePoint_of_three_points (x₁ := ((1, 0) : ℝ × ℝ)) (x₂ := ((-1, 1) : ℝ × ℝ))
    (x₃ := ((-1, -1) : ℝ × ℝ)) (r := 1) (D := 2) hb6 hs7 (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_
    (by linarith) ?_ he
  · simp [Prod.dist_eq]
  · simp [Prod.dist_eq]
  · simp [Prod.dist_eq]
  · norm_num [Prod.dist_eq, Real.dist_eq]
  · norm_num [Prod.dist_eq, Real.dist_eq]
  · norm_num [Prod.dist_eq, Real.dist_eq]
  · nlinarith [hb0, hs0]

end DifferentialGeometry.MetricGeometry
