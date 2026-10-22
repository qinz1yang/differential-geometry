import DifferentialGeometry.Geometry.Collapse.MetricRank.RankAdaptersBinding

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

theorem kleinerLott_of_scaled_surjective_SMR {M T : Type*} [m : MetricSpace M] [MetricSpace T]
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

theorem dist_sq_euclideanOne_SMR (a b : ℝ) :
    dist (!₂[a] : EuclideanSpace ℝ (Fin 1)) (!₂[b] : EuclideanSpace ℝ (Fin 1)) ^ 2 =
      (a - b) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  simp

theorem hasSplitting_real_scaled_SMR {r : ℝ} (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    @HasEuclideanSplitting.{0, 0} ℝ ((inferInstance : MetricSpace ℝ).rescale r⁻¹ (inv_pos.mpr hr))
      0 1 δ := by
  refine ⟨PUnit.{1}, inferInstance, PUnit.unit,
    kleinerLott_of_scaled_surjective_SMR (inv_pos.mpr hr)
    (fun x => WithLp.toLp 2 ((!₂[r⁻¹ * x] : EuclideanSpace ℝ (Fin 1)), PUnit.unit)) ?_ ?_
    (p := (0 : ℝ)) (q := WithLp.toLp 2 (0, PUnit.unit)) ?_ hδ hδ1⟩
  · intro x y
    rw [(WithLp.isometry_prodMk_right (E := EuclideanSpace ℝ (Fin 1)) PUnit.unit).dist_eq]
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [dist_sq_euclideanOne_SMR, mul_pow, Real.dist_eq, sq_abs]
    ring
  · rintro ⟨a, u⟩
    refine ⟨r * a 0, ?_⟩
    have hu : u = PUnit.unit := Subsingleton.elim _ _
    subst hu
    have ha : (!₂[r⁻¹ * (r * a 0)] : EuclideanSpace ℝ (Fin 1)) = a := by
      ext i
      fin_cases i
      simp [hr.ne']
    change WithLp.toLp 2 ((!₂[r⁻¹ * (r * a 0)] : EuclideanSpace ℝ (Fin 1)), PUnit.unit) = _
    rw [ha]
  · simp

theorem hasSplitting_euclidean_scaled_SMR (k : ℕ) {r : ℝ} (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) :
    @HasEuclideanSplitting.{0, 0} (EuclideanSpace ℝ (Fin k))
      ((inferInstance : MetricSpace (EuclideanSpace ℝ (Fin k))).rescale r⁻¹ (inv_pos.mpr hr))
      0 k δ := by
  refine ⟨PUnit.{1}, inferInstance, PUnit.unit,
    kleinerLott_of_scaled_surjective_SMR (inv_pos.mpr hr)
    (fun x => WithLp.toLp 2 (r⁻¹ • x, PUnit.unit)) ?_ ?_
    (p := (0 : EuclideanSpace ℝ (Fin k))) (q := WithLp.toLp 2 (0, PUnit.unit)) ?_ hδ hδ1⟩
  · intro x y
    rw [(WithLp.isometry_prodMk_right (E := EuclideanSpace ℝ (Fin k)) PUnit.unit).dist_eq,
      dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  · rintro ⟨a, u⟩
    refine ⟨r • a, ?_⟩
    have hu : u = PUnit.unit := Subsingleton.elim _ _
    subst hu
    change WithLp.toLp 2 (r⁻¹ • r • a, PUnit.unit) = _
    rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  · simp

theorem hasSplitting_halfplane_scaled_SMR {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    @HasEuclideanSplitting.{0, 0} {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1}
      ((inferInstance : MetricSpace {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1}).rescale r⁻¹
        (inv_pos.mpr hr))
      ⟨EuclideanSpace.single (1 : Fin 2) b, by simpa using hb⟩ 1 δ := by
  have hc : 0 ≤ r⁻¹ := (inv_pos.mpr hr).le
  refine ⟨{t : ℝ // 0 ≤ t}, inferInstance, ⟨r⁻¹ * b, mul_nonneg hc hb⟩,
    kleinerLott_of_scaled_surjective_SMR (inv_pos.mpr hr)
    (fun v => WithLp.toLp 2 ((!₂[r⁻¹ * v.1 0] : EuclideanSpace ℝ (Fin 1)),
      (⟨r⁻¹ * v.1 1, mul_nonneg hc v.2⟩ : {t : ℝ // 0 ≤ t}))) ?_ ?_ ?_ hδ hδ1⟩
  · intro v w
    have h := WithLp.prod_dist_sq_eq_add_sq
      (WithLp.toLp 2 ((!₂[r⁻¹ * v.1 0] : EuclideanSpace ℝ (Fin 1)),
        (⟨r⁻¹ * v.1 1, mul_nonneg hc v.2⟩ : {t : ℝ // 0 ≤ t})))
      (WithLp.toLp 2 ((!₂[r⁻¹ * w.1 0] : EuclideanSpace ℝ (Fin 1)),
        (⟨r⁻¹ * w.1 1, mul_nonneg hc w.2⟩ : {t : ℝ // 0 ≤ t})))
    have hv := norm_sq_fin_two_SMR (v.1 - w.1)
    have hd : dist v w = ‖v.1 - w.1‖ := by rw [Subtype.dist_eq, dist_eq_norm]
    have h2 : ∀ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b),
        dist (⟨a, ha⟩ : {t : ℝ // 0 ≤ t}) ⟨b, hb⟩ ^ 2 = (a - b) ^ 2 := by
      intro a b ha hb
      rw [Subtype.dist_eq, Real.dist_eq, sq_abs]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd] at h
    refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [h, dist_sq_euclideanOne_SMR, h2, mul_pow, hd, hv]
    simp only [PiLp.sub_apply]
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

noncomputable def betaRegister_SMR (k : ℕ) : ℝ :=
  if k = 3 then 3 / 20 else if k = 2 then 1 / 10 else 1 / 20

theorem betaRegister_one_SMR : betaRegister_SMR 1 = 1 / 20 := by norm_num [betaRegister_SMR]

theorem betaRegister_two_SMR : betaRegister_SMR 2 = 1 / 10 := by norm_num [betaRegister_SMR]

theorem betaRegister_three_SMR : betaRegister_SMR 3 = 3 / 20 := by norm_num [betaRegister_SMR]

theorem real_line_scaledSplittingRank_one_SMR :
    scaledSplittingRank.{0, 0} (fun _ : ℝ => (2 : ℝ)) (fun _ => two_pos) betaRegister_SMR 0 =
      1 := by
  have h1 : @HasEuclideanSplitting.{0, 0} ℝ
      ((inferInstance : MetricSpace ℝ).rescale 2⁻¹ (inv_pos.mpr two_pos)) 0 1
      (betaRegister_SMR 1) := by
    rw [betaRegister_one_SMR]
    exact hasSplitting_real_scaled_SMR two_pos (by norm_num) (by norm_num)
  refine scaledSplittingRank_eq_one_of_line_ball_SMR (εm := 0) h1
    (by rw [betaRegister_two_SMR]; norm_num) (by rw [betaRegister_three_SMR]) (by norm_num)
    (fun x => x / 2) ?_
  intro x y _ _
  change |((2 : ℝ)⁻¹ * dist x y - |x / 2 - y / 2|)| ≤ 0
  rw [Real.dist_eq, ← sub_div, abs_div, abs_two]
  have h0 : (2 : ℝ)⁻¹ * |x - y| - |x - y| / 2 = 0 := by ring
  rw [h0, abs_zero]

theorem euclidean_plane_scaled_dist_SMR (x y : EuclideanSpace ℝ (Fin 2)) :
    |((2 : ℝ)⁻¹ * dist x y - ‖(2 : ℝ)⁻¹ • x - (2 : ℝ)⁻¹ • y‖)| ≤ 0 := by
  rw [dist_eq_norm, ← smul_sub, norm_smul]
  simp

theorem euclidean_plane_scaledSplittingRank_two_SMR :
    scaledSplittingRank.{0, 0} (fun _ : EuclideanSpace ℝ (Fin 2) => (2 : ℝ)) (fun _ => two_pos)
      betaRegister_SMR 0 = 2 := by
  have h2 : @HasEuclideanSplitting.{0, 0} (EuclideanSpace ℝ (Fin 2))
      ((inferInstance : MetricSpace (EuclideanSpace ℝ (Fin 2))).rescale 2⁻¹
        (inv_pos.mpr two_pos)) 0 2 (betaRegister_SMR 2) := by
    rw [betaRegister_two_SMR]
    exact hasSplitting_euclidean_scaled_SMR 2 two_pos (by norm_num) (by norm_num)
  exact scaledSplittingRank_eq_two_of_planar_ball_SMR (εm := 0) h2
    (by rw [betaRegister_three_SMR]) (by norm_num) (fun x => (2 : ℝ)⁻¹ • x)
    (fun x y _ _ => euclidean_plane_scaled_dist_SMR x y)

theorem euclidean_plane_scaledSplittingRank_le_two_SMR :
    scaledSplittingRank.{0, 0} (fun _ : EuclideanSpace ℝ (Fin 2) => (2 : ℝ)) (fun _ => two_pos)
      betaRegister_SMR 0 ≤ 2 :=
  scaledSplittingRank_le_two_of_planar_ball_SMR (εm := 0) (by rw [betaRegister_three_SMR])
    (by norm_num) (fun x => (2 : ℝ)⁻¹ • x) (fun x y _ _ => euclidean_plane_scaled_dist_SMR x y)

local notation "HP" => {v : EuclideanSpace ℝ (Fin 2) // 0 ≤ v 1}

theorem halfplane_scaled_dist_SMR (x y : HP) :
    |((2 : ℝ)⁻¹ * dist x y - ‖(2 : ℝ)⁻¹ • x.1 - (2 : ℝ)⁻¹ • y.1‖)| ≤ 0 := by
  rw [Subtype.dist_eq, dist_eq_norm, ← smul_sub, norm_smul]
  simp

theorem halfplane_boundary_scaledSplittingRank_one_SMR :
    scaledSplittingRank.{0, 0} (fun _ : HP => (2 : ℝ)) (fun _ => two_pos) betaRegister_SMR
      ⟨EuclideanSpace.single (1 : Fin 2) (1 / 50 : ℝ), by simp⟩ = 1 := by
  have h1 : @HasEuclideanSplitting.{0, 0} HP
      ((inferInstance : MetricSpace HP).rescale 2⁻¹ (inv_pos.mpr two_pos))
      ⟨EuclideanSpace.single (1 : Fin 2) (1 / 50 : ℝ), by simp⟩ 1 (betaRegister_SMR 1) := by
    rw [betaRegister_one_SMR]
    exact hasSplitting_halfplane_scaled_SMR (b := 1 / 50) two_pos (by norm_num) (by norm_num)
      (by norm_num)
  refine scaledSplittingRank_eq_one_of_halfplane_boundary_SMR (εm := 0) (h := 1 / 100) h1
    (by rw [betaRegister_two_SMR]; norm_num) (by rw [betaRegister_three_SMR]) (by norm_num)
    (fun x => (2 : ℝ)⁻¹ • x.1) (fun x y _ _ => halfplane_scaled_dist_SMR x y)
    (fun x _ => ?_) (by norm_num) (by norm_num) (by simp) (by simp; norm_num)
  simpa using mul_nonneg (inv_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2)) x.2

theorem halfplane_boundary_scaledSplittingRank_le_one_SMR :
    scaledSplittingRank.{0, 0} (fun _ : HP => (2 : ℝ)) (fun _ => two_pos) betaRegister_SMR
      ⟨EuclideanSpace.single (1 : Fin 2) (1 / 50 : ℝ), by simp⟩ ≤ 1 := by
  refine scaledSplittingRank_le_one_of_halfplane_boundary_SMR (εm := 0) (h := 1 / 100)
    (by rw [betaRegister_two_SMR]; norm_num) (by rw [betaRegister_three_SMR]) (by norm_num)
    (fun x => (2 : ℝ)⁻¹ • x.1) (fun x y _ _ => halfplane_scaled_dist_SMR x y)
    (fun x _ => ?_) (by norm_num) (by norm_num) (by simp) (by simp; norm_num)
  simpa using mul_nonneg (inv_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2)) x.2

end DifferentialGeometry.MetricGeometry
