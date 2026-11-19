module

public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Topology.MetricSpace.GeodesicCompactness

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology ENNReal NNReal

namespace Metric

variable {X : Type*} [MetricSpace X]

theorem exists_sphere_point_near_completion_point
    (hX : ∀ x y : X, ∀ ε > 0, ∃ γ : ℝ → X, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, a ≤ b →
        dist (γ a) (γ b) ≤ (b - a) * (dist x y + ε))
    (q : UniformSpace.Completion X) (x : X) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hr : ρ < dist (x : UniformSpace.Completion X) q) :
    ∃ y : X, dist x y = ρ ∧
      dist (y : UniformSpace.Completion X) q <
        2 * (dist (x : UniformSpace.Completion X) q - ρ) := by
  let r := dist (x : UniformSpace.Completion X) q
  let δ := r - ρ
  have hδ : 0 < δ := sub_pos.mpr (by simpa only [r] using hr)
  let e := δ / 8
  have he : 0 < e := by dsimp only [e]; positivity
  have he8 : e = δ / 8 := rfl
  obtain ⟨z, hz⟩ :=
    (UniformSpace.Completion.denseRange_coe (α := X)).exists_dist_lt q he
  have hzq : dist (z : UniformSpace.Completion X) q < e := by
    simpa only [dist_comm] using hz
  obtain ⟨γ, hγc, hγ0, hγ1, hγd⟩ := hX x z e he
  let A : ℝ := dist x z
  have hAub : A ≤ r + e := by
    have h := dist_triangle (x : UniformSpace.Completion X) q (z : UniformSpace.Completion X)
    rw [UniformSpace.Completion.dist_eq, dist_comm q] at h
    change dist x z ≤ dist (x : UniformSpace.Completion X) q + e
    linarith only [h, hzq]
  have hAlb : r - e ≤ A := by
    have h := dist_triangle (x : UniformSpace.Completion X) (z : UniformSpace.Completion X) q
    rw [UniformSpace.Completion.dist_eq] at h
    change dist (x : UniformSpace.Completion X) q - e ≤ dist x z
    linarith only [h, hzq]
  have hδdef : δ = r - ρ := rfl
  have hAρ : ρ < A := by linarith only [hAlb, hδ, hδdef, he8, hρ]
  have hcont : Continuous fun t : ℝ => dist x (γ t) :=
    continuous_const.dist hγc
  obtain ⟨t, ht, hxt⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hcont.continuousOn
    (show ρ ∈ Icc (dist x (γ 0)) (dist x (γ 1)) by
      rw [hγ0, hγ1, dist_self]
      exact ⟨hρ, hAρ.le⟩)
  change dist x (γ t) = ρ at hxt
  refine ⟨γ t, hxt, ?_⟩
  have hright : dist (γ t) z ≤ A + e - ρ := by
    have hle := hγd t ht 1 (by norm_num) ht.2
    rw [hγ1] at hle
    have hρt : ρ ≤ t * (A + e) := by
      have h0 := hγd 0 (by norm_num) t ht ht.1
      rw [hγ0] at h0
      calc
        ρ = dist x (γ t) := hxt.symm
        _ ≤ t * (dist x z + e) := by simpa only [sub_zero] using h0
        _ = t * (A + e) := rfl
    have hAe : 0 < A + e := by linarith only [hAlb, hδ, hδdef, he8, hρ]
    have htge : ρ / (A + e) ≤ t := (div_le_iff₀ hAe).mpr hρt
    have hcoef : 1 - t ≤ (A + e - ρ) / (A + e) := by
      rw [sub_div, div_self hAe.ne']
      linarith only [htge]
    calc
      dist (γ t) z ≤ (1 - t) * (A + e) := by
        simpa only [sub_zero] using hle
      _ ≤ ((A + e - ρ) / (A + e)) * (A + e) := by
        exact mul_le_mul_of_nonneg_right hcoef (by linarith only [hAe])
      _ = A + e - ρ := by field_simp
  have hfin : dist (γ t : UniformSpace.Completion X) q ≤ dist (γ t) z + e := by
    have h := dist_triangle (γ t : UniformSpace.Completion X) (z : UniformSpace.Completion X) q
    rw [UniformSpace.Completion.dist_eq] at h
    linarith only [h, hzq]
  change dist (γ t : UniformSpace.Completion X) q < 2 * (r - ρ)
  have hbound : dist (γ t : UniformSpace.Completion X) q < 2 * δ := by
    linarith only [hfin, hright, hAub, hδ, hδdef, he8]
  simpa only [δ] using hbound

theorem exists_completion_segment_of_punctured_compact_ball
    (hX : ∀ x y : X, ∀ ε > 0, ∃ γ : ℝ → X, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, a ≤ b →
        dist (γ a) (γ b) ≤ (b - a) * (dist x y + ε))
    {q : UniformSpace.Completion X} {R : ℝ}
    (hcompact : IsCompact (Metric.closedBall q R))
    (_hcover : Metric.closedBall q R ⊆ insert q (Set.range (fun x : X => (x : UniformSpace.Completion X))))
    (x : X) (hx : dist (x : UniformSpace.Completion X) q < R / 2) :
    ∃ f : C(Icc (0 : ℝ) 1, UniformSpace.Completion X),
      f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = q ∧
      (∀ s, f s ∈ Metric.closedBall q R) ∧
      ∀ s t, dist (f s) (f t) = dist (x : UniformSpace.Completion X) q * dist s t := by
  classical
  let r := dist (x : UniformSpace.Completion X) q
  by_cases hz : r = 0
  · have hz' : dist (x : UniformSpace.Completion X) q = 0 := by simpa only [r] using hz
    have heq : (x : UniformSpace.Completion X) = q := dist_eq_zero.mp hz'
    refine ⟨ContinuousMap.const (Icc (0 : ℝ) 1) q, ?_, rfl, ?_, ?_⟩
    · simpa only [ContinuousMap.const_apply] using heq.symm
    · intro s
      change dist q q ≤ R
      rw [dist_self]
      linarith only [hx, hz']
    · intro s t
      change dist q q = r * dist s t
      rw [dist_self, hz, zero_mul]
  · have hr : 0 < r := lt_of_le_of_ne dist_nonneg (Ne.symm hz)
    let rho : ℕ → ℝ := fun n => r * (n : ℝ) / ((n : ℝ) + 1)
    have hrho (n : ℕ) : 0 ≤ rho n := by dsimp only [rho]; positivity
    have hrhol (n : ℕ) : rho n < r := by
      have hden : 0 < (n : ℝ) + 1 := by positivity
      dsimp only [rho]
      exact (div_lt_iff₀ hden).mpr (by nlinarith)
    have hrhot : Tendsto rho atTop (𝓝 r) := by
      simpa only [rho, mul_div_assoc, mul_one] using
        (tendsto_natCast_div_add_atTop (1 : ℝ)).const_mul r
    have hspheres (n : ℕ) : ∃ y : X, dist x y = rho n ∧
        dist (y : UniformSpace.Completion X) q < 2 * (r - rho n) :=
      exists_sphere_point_near_completion_point hX q x (hrho n) (hrhol n)
    choose y hyDist hyEnd using hspheres
    let ε : ℕ → ℝ := fun n => (r - rho n) / 2
    have hεpos (n : ℕ) : 0 < ε n := by dsimp only [ε]; linarith only [hrhol n]
    have hεgap (n : ℕ) : rho n + ε n ≤ r := by
      dsimp only [ε]; linarith only [hrhol n]
    have hnear (n : ℕ) : r + rho n + ε n < R := by
      have h1 : r + rho n + ε n ≤ 2 * r := by
        dsimp only [ε]; linarith only [hrhol n]
      linarith only [h1, hx]
    choose γ hγc hγ0 hγ1 hγd using fun n => hX x (y n) (ε n) (hεpos n)
    let c : ℕ → ℝ → UniformSpace.Completion X := fun n s => (γ n s : UniformSpace.Completion X)
    have hc (n : ℕ) : ContinuousOn (c n) (Icc (0 : ℝ) 1) :=
      ((UniformSpace.Completion.continuous_coe (α := X)).comp (hγc n)).continuousOn
    have hmem (n : ℕ) : ∀ s ∈ Icc (0 : ℝ) 1, c n s ∈ Metric.closedBall q R := by
      intro s hs
      have hdistx : dist x (γ n s) ≤ rho n + ε n := by
        have h := hγd n 0 (by norm_num) s hs hs.1
        rw [hγ0 n, hyDist n] at h
        have hnon : 0 ≤ rho n + ε n := by linarith only [hrho n, hεpos n]
        calc
          dist x (γ n s) ≤ s * (rho n + ε n) := by simpa only [sub_zero] using h
          _ ≤ 1 * (rho n + ε n) :=
            mul_le_mul_of_nonneg_right hs.2 hnon
          _ = rho n + ε n := by rw [one_mul]
      have htri := dist_triangle (γ n s : UniformSpace.Completion X) (x : UniformSpace.Completion X) q
      rw [UniformSpace.Completion.dist_eq, show dist (x : UniformSpace.Completion X) q = r from rfl] at htri
      change dist (γ n s : UniformSpace.Completion X) q ≤ R
      have hdistx' : dist (γ n s) x ≤ rho n + ε n := by
        simpa only [dist_comm] using hdistx
      linarith only [htri, hdistx', hnear n]
    have hLip (n : ℕ) : LipschitzOnWith ⟨r, hr.le⟩ (c n) (Icc (0 : ℝ) 1) := by
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro a ha b hb
      rcases le_total a b with hab | hba
      · have h := hγd n a ha b hb hab
        rw [hyDist n] at h
        rw [show c n a = (γ n a : UniformSpace.Completion X) from rfl,
          show c n b = (γ n b : UniformSpace.Completion X) from rfl,
          UniformSpace.Completion.dist_eq]
        calc
          dist (γ n a) (γ n b) ≤ (b - a) * (rho n + ε n) := h
          _ ≤ (b - a) * r :=
            mul_le_mul_of_nonneg_left (hεgap n) (sub_nonneg.mpr hab)
          _ = r * dist a b := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab)]
            ring
      · have h := hγd n b hb a ha hba
        rw [hyDist n] at h
        rw [show c n a = (γ n a : UniformSpace.Completion X) from rfl,
          show c n b = (γ n b : UniformSpace.Completion X) from rfl,
          UniformSpace.Completion.dist_eq]
        calc
          dist (γ n a) (γ n b) = dist (γ n b) (γ n a) := dist_comm _ _
          _ ≤ (a - b) * (rho n + ε n) := h
          _ ≤ (a - b) * r :=
            mul_le_mul_of_nonneg_left (hεgap n) (sub_nonneg.mpr hba)
          _ = r * dist a b := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hba)]
            ring
    have hc0 : Tendsto (fun n => c n 0) atTop (𝓝 (x : UniformSpace.Completion X)) := by
      simpa only [c, hγ0] using tendsto_const_nhds
    have hyT : Tendsto (fun n => (y n : UniformSpace.Completion X)) atTop (𝓝 q) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      have hgap : Tendsto (fun n => 2 * (r - rho n)) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := r)).sub hrhot).const_mul 2
      exact squeeze_zero (fun n => dist_nonneg) (fun n => (hyEnd n).le) hgap
    have hc1 : Tendsto (fun n => c n 1) atTop (𝓝 q) := by
      simpa only [c, hγ1] using hyT
    obtain ⟨f, hf, hf0, hf1, hfK, hfDist⟩ :=
      Metric.exists_metric_segment_of_compact_lipschitz_curves hcompact
        (L := ⟨r, hr.le⟩) (p := (x : UniformSpace.Completion X)) (q := q) rfl
        c hc hmem hLip hc0 hc1
    exact ⟨⟨f, hf⟩, hf0, hf1, hfK, hfDist⟩

theorem isCompact_closedBall_of_lt_dist_puncture {W : Type*} [MetricSpace W]
    {q : UniformSpace.Completion W} {d : ℝ} (hK : IsCompact (Metric.closedBall q d))
    (hcover : Metric.closedBall q d ⊆
      insert q (range (fun z : W => (z : UniformSpace.Completion W))))
    (x : W) {r : ℝ} (hr : r < dist (x : UniformSpace.Completion W) q)
    (hd : dist (x : UniformSpace.Completion W) q + r ≤ d) :
    IsCompact (Metric.closedBall x r) := by
  let K := Metric.closedBall (x : UniformSpace.Completion W) r
  have hKd : K ⊆ Metric.closedBall q d := by
    intro z hz
    have hz' : dist z (x : UniformSpace.Completion W) ≤ r := hz
    change dist z q ≤ d
    linarith only [hz', dist_triangle z (x : UniformSpace.Completion W) q, hd]
  have hKc : IsCompact K := hK.of_isClosed_subset Metric.isClosed_closedBall hKd
  have hKr : K ⊆ range (fun z : W => (z : UniformSpace.Completion W)) := by
    intro z hz
    rcases hcover (hKd hz) with hzq | hzr
    · exfalso
      have hz' : dist z (x : UniformSpace.Completion W) ≤ r := hz
      rw [hzq, dist_comm] at hz'
      linarith only [hz', hr]
    · exact hzr
  have hpre : (fun z : W => (z : UniformSpace.Completion W)) ⁻¹' K = Metric.closedBall x r := by
    ext z
    simp only [K, mem_preimage, Metric.mem_closedBall, UniformSpace.Completion.dist_eq]
  rw [← hpre]
  exact ((UniformSpace.Completion.isUniformInducing_coe W).isInducing.isCompact_preimage_iff
    hKr).mpr hKc

end Metric
