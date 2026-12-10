module

public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank
public import DifferentialGeometry.Geometry.Metric.Approximation.ScaledSplittingRankExclusions

open DifferentialGeometry.Geometry.Metric.Approximation

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Collapse.MetricRank

theorem hasSplitting_halfplane_scaled {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    @SplittingRank.HasEuclideanSplitting.{0, 0} {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1}
      ((inferInstance : MetricSpace {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1}).rescale r⁻¹
        (inv_pos.mpr hr))
      ⟨EuclideanSpace.single (1 : Fin 2) b, by simpa using hb⟩ 1 δ := by
  have hc : 0 ≤ r⁻¹ := (inv_pos.mpr hr).le
  refine ⟨{t : ℝ // 0 ≤ t}, inferInstance, ⟨r⁻¹ * b, mul_nonneg hc hb⟩,
    kleinerLott_of_scaled_surjective (inv_pos.mpr hr)
    (fun v => WithLp.toLp 2 ((!₂[r⁻¹ * v.1 0] : EuclideanSpace ℝ (Fin 1)),
      (⟨r⁻¹ * v.1 1, mul_nonneg hc v.2⟩ : {t : ℝ // 0 ≤ t}))) ?_ ?_ ?_ hδ hδ1⟩
  · intro v w
    have h := WithLp.prod_dist_sq_eq_add_sq
      (WithLp.toLp 2 ((!₂[r⁻¹ * v.1 0] : EuclideanSpace ℝ (Fin 1)),
        (⟨r⁻¹ * v.1 1, mul_nonneg hc v.2⟩ : {t : ℝ // 0 ≤ t})))
      (WithLp.toLp 2 ((!₂[r⁻¹ * w.1 0] : EuclideanSpace ℝ (Fin 1)),
        (⟨r⁻¹ * w.1 1, mul_nonneg hc w.2⟩ : {t : ℝ // 0 ≤ t})))
    have hv := norm_sq_fin_two (v.1 - w.1)
    have hd : dist v w = ‖v.1 - w.1‖ := by rw [Subtype.dist_eq, dist_eq_norm]
    have h2 : ∀ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b),
        dist (⟨a, ha⟩ : {t : ℝ // 0 ≤ t}) ⟨b, hb⟩ ^ 2 = (a - b) ^ 2 := by
      intro a b ha hb
      rw [Subtype.dist_eq, Real.dist_eq, sq_abs]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd] at h
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [h, EuclideanSpace.dist_sq_eq, Fin.sum_univ_one, Real.dist_eq, sq_abs, h2,
      mul_pow, hd, hv]
    simp
    ring
  · rintro ⟨a, ⟨t, ht⟩⟩
    refine ⟨⟨!₂[r * a 0, r * t], by simp [mul_nonneg hr.le ht]⟩, ?_⟩
    change WithLp.toLp 2 ((!₂[r⁻¹ * (!₂[r * a 0, r * t] : EuclideanSpace ℝ (Fin 2)) 0] :
      EuclideanSpace ℝ (Fin 1)), (⟨r⁻¹ * (!₂[r * a 0, r * t] : EuclideanSpace ℝ (Fin 2)) 1, _⟩ :
      {t : ℝ // 0 ≤ t})) = _
    congr 1
    refine Prod.ext ?_ (Subtype.ext ?_)
    · ext i
      fin_cases i
      simp [hr.ne']
    · simp [hr.ne']
  · change WithLp.toLp 2 ((!₂[r⁻¹ * (EuclideanSpace.single (1 : Fin 2) b) 0] :
      EuclideanSpace ℝ (Fin 1)), (⟨r⁻¹ * (EuclideanSpace.single (1 : Fin 2) b) 1, _⟩ :
      {t : ℝ // 0 ≤ t})) = _
    congr 1
    refine Prod.ext ?_ (Subtype.ext ?_)
    · ext i
      fin_cases i
      simp
    · simp

noncomputable def betaRegister (k : ℕ) : ℝ :=
  if k = 3 then 3 / 20 else if k = 2 then 1 / 10 else 1 / 20

theorem betaRegister_one : betaRegister 1 = 1 / 20 := by norm_num [betaRegister]

theorem betaRegister_two : betaRegister 2 = 1 / 10 := by norm_num [betaRegister]

theorem betaRegister_three : betaRegister 3 = 3 / 20 := by norm_num [betaRegister]

theorem real_line_scaledSplittingRank_one :
    SplittingRankStrata.scaledSplittingRank.{0, 0} (fun _ : ℝ => (2 : ℝ)) (fun _ => two_pos) betaRegister 0 =
      1 := by
  have h1 : @SplittingRank.HasEuclideanSplitting.{0, 0} ℝ
      ((inferInstance : MetricSpace ℝ).rescale 2⁻¹ (inv_pos.mpr two_pos)) 0 1
      (betaRegister 1) := by
    rw [betaRegister_one]
    exact hasSplitting_real_scaled two_pos (by norm_num) (by norm_num)
  refine scaledSplittingRank_eq_one_of_line_ball (εm := 0) h1
    (by rw [betaRegister_two]; norm_num) (by rw [betaRegister_three]) (by norm_num)
    (fun x => x / 2) ?_
  intro x y _ _
  change |((2 : ℝ)⁻¹ * dist x y - |x / 2 - y / 2|)| ≤ 0
  rw [Real.dist_eq, ← sub_div, abs_div, abs_two]
  have h0 : (2 : ℝ)⁻¹ * |x - y| - |x - y| / 2 = 0 := by ring
  rw [h0, abs_zero]

private theorem euclidean_plane_scaled_dist (x y : EuclideanSpace ℝ (Fin 2)) :
    |((2 : ℝ)⁻¹ * dist x y - ‖(2 : ℝ)⁻¹ • x - (2 : ℝ)⁻¹ • y‖)| ≤ 0 := by
  rw [dist_eq_norm, ← smul_sub, norm_smul]
  simp

theorem euclidean_plane_scaledSplittingRank_two :
    SplittingRankStrata.scaledSplittingRank.{0, 0} (fun _ : EuclideanSpace ℝ (Fin 2) => (2 : ℝ)) (fun _ => two_pos)
      betaRegister 0 = 2 := by
  have h2 : @SplittingRank.HasEuclideanSplitting.{0, 0} (EuclideanSpace ℝ (Fin 2))
      ((inferInstance : MetricSpace (EuclideanSpace ℝ (Fin 2))).rescale 2⁻¹
        (inv_pos.mpr two_pos)) 0 2 (betaRegister 2) := by
    rw [betaRegister_two]
    exact hasSplitting_euclidean_scaled 2 two_pos (by norm_num) (by norm_num)
  exact scaledSplittingRank_eq_two_of_planar_ball (εm := 0) h2
    (by rw [betaRegister_three]) (by norm_num) (fun x => (2 : ℝ)⁻¹ • x)
    (fun x y _ _ => euclidean_plane_scaled_dist x y)

theorem euclidean_plane_scaledSplittingRank_le_two :
    SplittingRankStrata.scaledSplittingRank.{0, 0} (fun _ : EuclideanSpace ℝ (Fin 2) => (2 : ℝ)) (fun _ => two_pos)
      betaRegister 0 ≤ 2 :=
  scaledSplittingRank_le_two_of_planar_ball (εm := 0) (by rw [betaRegister_three])
    (by norm_num) (fun x => (2 : ℝ)⁻¹ • x) (fun x y _ _ => euclidean_plane_scaled_dist x y)

local notation "HP" => {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1}

private theorem halfplane_scaled_dist (x y : HP) :
    |((2 : ℝ)⁻¹ * dist x y - ‖(2 : ℝ)⁻¹ • x.1 - (2 : ℝ)⁻¹ • y.1‖)| ≤ 0 := by
  rw [Subtype.dist_eq, dist_eq_norm, ← smul_sub, norm_smul]
  simp

theorem halfplane_boundary_scaledSplittingRank_one :
    SplittingRankStrata.scaledSplittingRank.{0, 0} (fun _ : HP => (2 : ℝ)) (fun _ => two_pos) betaRegister
      ⟨EuclideanSpace.single (1 : Fin 2) (1 / 50 : ℝ), by simp⟩ = 1 := by
  have h1 : @SplittingRank.HasEuclideanSplitting.{0, 0} HP
      ((inferInstance : MetricSpace HP).rescale 2⁻¹ (inv_pos.mpr two_pos))
      ⟨EuclideanSpace.single (1 : Fin 2) (1 / 50 : ℝ), by simp⟩ 1 (betaRegister 1) := by
    rw [betaRegister_one]
    exact hasSplitting_halfplane_scaled (b := 1 / 50) two_pos (by norm_num) (by norm_num)
      (by norm_num)
  refine scaledSplittingRank_eq_one_of_halfplane_boundary (εm := 0) (h := 1 / 100) h1
    (by rw [betaRegister_two]; norm_num) (by rw [betaRegister_three]) (by norm_num)
    (fun x => (2 : ℝ)⁻¹ • x.1) (fun x y _ _ => halfplane_scaled_dist x y)
    (fun x _ => ?_) (by norm_num) (by norm_num) (by simp) (by simp; norm_num)
  simpa using mul_nonneg (inv_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2)) x.2

theorem halfplane_boundary_scaledSplittingRank_le_one :
    SplittingRankStrata.scaledSplittingRank.{0, 0} (fun _ : HP => (2 : ℝ)) (fun _ => two_pos) betaRegister
      ⟨EuclideanSpace.single (1 : Fin 2) (1 / 50 : ℝ), by simp⟩ ≤ 1 := by
  refine scaledSplittingRank_le_one_of_halfplane_boundary (εm := 0) (h := 1 / 100)
    (by rw [betaRegister_two]; norm_num) (by rw [betaRegister_three]) (by norm_num)
    (fun x => (2 : ℝ)⁻¹ • x.1) (fun x y _ _ => halfplane_scaled_dist x y)
    (fun x _ => ?_) (by norm_num) (by norm_num) (by simp) (by simp; norm_num)
  simpa using mul_nonneg (inv_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2)) x.2

end DifferentialGeometry.Geometry.Collapse.MetricRank
