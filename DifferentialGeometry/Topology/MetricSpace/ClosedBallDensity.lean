module

public import DifferentialGeometry.Topology.MetricSpace.SegmentConcatenation

@[expose] public section

set_option autoImplicit false

open Set Metric
open scoped ENNReal

namespace Metric

variable {X : Type*} [MetricSpace X]

theorem closedBall_subset_closure_ball_of_segments
    (hsegments : ∀ x y : X, ∃ f : Icc (0 : ℝ) 1 → X,
      Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
      ∀ s t, dist (f s) (f t) = dist x y * dist s t)
    {p : X} {R : ℝ} (hR : 0 < R) : closedBall p R ⊆ closure (ball p R) := by
  intro z hz
  by_cases hzp : z = p
  · subst z
    exact subset_closure (mem_ball_self hR)
  have hD : 0 < dist p z := dist_pos.mpr (Ne.symm hzp)
  have hDR : dist p z ≤ R := by simpa only [mem_closedBall, dist_comm] using hz
  obtain ⟨f, _, hf0, hf1, hfd⟩ := hsegments p z
  obtain ⟨σ, hσ, hσ0, hσD⟩ := exists_isometric_segment_of_dist_eq_mul hf0 hf1 hfd
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ := min (dist p z / 2) (ε / 2)
  have hδ : 0 < δ := lt_min (half_pos hD) (half_pos hε)
  have hδD : δ < dist p z := (min_le_left _ _).trans_lt (half_lt_self hD)
  have hδε : δ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  let s : Icc (0 : ℝ) (dist p z) := ⟨dist p z - δ, by constructor <;> linarith⟩
  have hsp : dist (σ s) p = dist p z - δ := by
    calc
      dist (σ s) p = dist (σ s) (σ ⟨0, le_rfl, hD.le⟩) := congrArg (dist (σ s)) hσ0.symm
      _ = dist s ⟨0, le_rfl, hD.le⟩ := hσ.dist_eq _ _
      _ = dist p z - δ := by
        simp only [Subtype.dist_eq, Real.dist_eq, sub_zero, s]
        exact abs_of_nonneg (by linarith)
  have hzs : dist z (σ s) = δ := by
    calc
      dist z (σ s) = dist (σ ⟨dist p z, hD.le, le_rfl⟩) (σ s) :=
        congrArg (fun w => dist w (σ s)) hσD.symm
      _ = dist (⟨dist p z, hD.le, le_rfl⟩ : Icc (0 : ℝ) (dist p z)) s := hσ.dist_eq _ _
      _ = δ := by
        simp only [Subtype.dist_eq, Real.dist_eq, s]
        have he : dist p z - (dist p z - δ) = δ := by ring
        rw [he, abs_of_pos hδ]
  exact ⟨σ s, by rw [mem_ball, hsp]; linarith, by rw [hzs]; exact hδε⟩

theorem closure_eball_eq_closedEBall_of_segments
    {X : Type*} [PseudoEMetricSpace X]
    (hseg : ∀ x y : X, edist x y ≠ ⊤ → ∃ γ : Icc (0 : ℝ) 1 → X,
      Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ s t : Icc (0 : ℝ) 1,
        edist (γ s) (γ t) ≤ edist x y * ENNReal.ofReal (dist s t))
    (p : X) {r : ℝ} (hr : 0 < r) :
    closure (Metric.eball p (ENNReal.ofReal r)) =
      Metric.closedEBall p (ENNReal.ofReal r) := by
  apply Set.Subset.antisymm
  · apply closure_minimal (t := Metric.closedEBall p (ENNReal.ofReal r))
      (fun y hy => Metric.mem_closedEBall'.mpr (Metric.mem_eball'.mp hy).le)
    change IsClosed {y : X | edist y p ≤ ENNReal.ofReal r}
    exact isClosed_le (continuous_id.edist continuous_const) continuous_const
  intro z hz
  by_cases hzball : z ∈ Metric.eball p (ENNReal.ofReal r)
  · exact subset_closure hzball
  have hzle : edist p z ≤ ENNReal.ofReal r := Metric.mem_closedEBall'.mp hz
  have hzge : ENNReal.ofReal r ≤ edist p z := by
    by_contra hlt
    exact hzball (Metric.mem_eball'.mpr (not_le.mp hlt))
  have hzed : edist p z = ENNReal.ofReal r := le_antisymm hzle hzge
  have hfin : edist p z ≠ ⊤ := by
    rw [hzed]
    exact ENNReal.ofReal_ne_top
  obtain ⟨γ, hγcont, hγ0, hγ1, hγseg⟩ := hseg p z hfin
  rw [EMetric.mem_closure_iff]
  intro ε hε
  obtain ⟨η, hη0, hη1, hεη⟩ :
      ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ENNReal.ofReal (r * η) < ε := by
    by_cases htop : ε = ⊤
    · exact ⟨1 / 2, by norm_num, by norm_num, by rw [htop]; exact ENNReal.ofReal_lt_top⟩
    · have hεpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      refine ⟨min (1 / 2) (ε.toReal / (2 * r)), lt_min (by norm_num) (div_pos hεpos (by linarith)),
        (min_le_left _ _).trans_lt (by norm_num), ?_⟩
      have hlt : r * min (1 / 2) (ε.toReal / (2 * r)) < ε.toReal := by
        have hle : min (1 / 2) (ε.toReal / (2 * r)) ≤ ε.toReal / (2 * r) := min_le_right _ _
        have hcalc : r * (ε.toReal / (2 * r)) = ε.toReal / 2 := by
          field_simp
        nlinarith
      conv_rhs =>
        rw [show ε = ENNReal.ofReal ε.toReal from (ENNReal.ofReal_toReal htop).symm]
      exact (ENNReal.ofReal_lt_ofReal_iff hεpos).mpr hlt
  let t : Icc (0 : ℝ) 1 := ⟨1 - η, by constructor <;> linarith⟩
  have htval : (t : ℝ) = 1 - η := rfl
  have hdist0 : dist (0 : Icc (0 : ℝ) 1) t = 1 - η := by
    rw [Subtype.dist_eq, Real.dist_eq, htval]
    change |(0 : ℝ) - (1 - η)| = 1 - η
    rw [show (0 : ℝ) - (1 - η) = -(1 - η) by ring, abs_neg,
      abs_of_nonneg (by linarith : 0 ≤ 1 - η)]
  have hdist1 : dist (1 : Icc (0 : ℝ) 1) t = η := by
    rw [Subtype.dist_eq, Real.dist_eq, htval]
    change |(1 : ℝ) - (1 - η)| = η
    rw [show (1 : ℝ) - (1 - η) = η by ring, abs_of_pos hη0]
  have hLpos : 0 < ENNReal.ofReal r := ENNReal.ofReal_pos.mpr hr
  refine ⟨γ t, Metric.mem_eball'.mpr ?_, ?_⟩
  · rw [← hγ0]
    calc
      edist (γ 0) (γ t) ≤
          ENNReal.ofReal r * ENNReal.ofReal (dist (0 : Icc (0 : ℝ) 1) t) := by
        simpa only [hzed] using hγseg (0 : Icc (0 : ℝ) 1) t
      _ = ENNReal.ofReal r * ENNReal.ofReal (1 - η) := by rw [hdist0]
      _ < ENNReal.ofReal r * 1 := by
        exact ENNReal.mul_lt_mul_right hLpos.ne' ENNReal.ofReal_ne_top
          (ENNReal.ofReal_lt_one.mpr (by linarith))
      _ = ENNReal.ofReal r := mul_one _
  · rw [← hγ1]
    calc
      edist (γ 1) (γ t) ≤
          ENNReal.ofReal r * ENNReal.ofReal (dist (1 : Icc (0 : ℝ) 1) t) := by
        simpa only [hzed] using hγseg (1 : Icc (0 : ℝ) 1) t
      _ = ENNReal.ofReal r * ENNReal.ofReal η := by rw [hdist1]
      _ = ENNReal.ofReal (r * η) := (ENNReal.ofReal_mul hr.le).symm
      _ < ε := hεη

theorem closure_ball_eq_closedBall_of_segments
    {X : Type*} [MetricSpace X]
    (hseg : ∀ x y : X, ∃ γ : Icc (0 : ℝ) 1 → X,
      Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ s t, dist (γ s) (γ t) = dist x y * dist s t)
    (p : X) {r : ℝ} (hr : 0 < r) :
    closure (Metric.ball p r) = Metric.closedBall p r := by
  rw [← Metric.eball_ofReal, ← Metric.closedEBall_ofReal hr.le]
  refine closure_eball_eq_closedEBall_of_segments ?_ p hr
  intro x y hfin
  obtain ⟨γ, hγ, hγ0, hγ1, hγd⟩ := hseg x y
  refine ⟨γ, hγ, hγ0, hγ1, ?_⟩
  intro s t
  have heq : edist (γ s) (γ t) = edist x y * ENNReal.ofReal (dist s t) := by
    calc
      edist (γ s) (γ t) = ENNReal.ofReal (dist (γ s) (γ t)) := edist_dist _ _
      _ = ENNReal.ofReal (dist x y * dist s t) := by rw [hγd s t]
      _ = edist x y * ENNReal.ofReal (dist s t) := by
        rw [edist_dist, ENNReal.ofReal_mul dist_nonneg]
  exact heq.le

end Metric
