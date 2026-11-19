module

public import DifferentialGeometry.Analysis.InnerProductSpace.AdjustmentMapLocality
public import DifferentialGeometry.Geometry.Metric.CloudManifoldLocality

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.MetricGeometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace CloudManifold

variable {k K : ℕ} {ε cw : ℝ} {S T : Set H} {r : H → ℝ} {P : H → Submodule ℝ H}

theorem ambient_starProjection_eq_of_mem_tsupport (O : CloudManifold k K ε cw S T r P) (Q : Submodule ℝ H)
    (ψ : H → ℝ) (J : H →L[ℝ] F) {x z : H} {c : F}
    (hstage : z ∈ tsupport ψ → x ∈ S ∧ Q.starProjection z ∈ ball x (r x) ∧
      ∀ i ∈ O.I, (closedBall i (80 * ε⁻¹ * r i) ∩ ball x (8 * ε⁻¹ * r x)).Nonempty →
        J i = c ∧ P i ≤ LinearMap.ker (J : H →ₗ[ℝ] F)) :
    ψ z ≠ 0 → J (O.ambient (Q.starProjection z)) = c := fun hψ => by
  obtain ⟨hx, hzx, hcontrib⟩ := hstage (subset_tsupport ψ hψ)
  exact (O.affine_locality hx J c hcontrib).2.2.1 _ hzx

theorem adjustment_level (O : CloudManifold k K ε cw S T r P) (Q : Submodule ℝ H)
    (J : H →L[ℝ] F) (hQ : Qᗮ ≤ LinearMap.ker (J : H →ₗ[ℝ] F)) (ψ : H → ℝ) {x z : H} {c : F}
    (hz : J z = c)
    (hstage : z ∈ tsupport ψ → x ∈ S ∧ Q.starProjection z ∈ ball x (r x) ∧
      ∀ i ∈ O.I, (closedBall i (80 * ε⁻¹ * r i) ∩ ball x (8 * ε⁻¹ * r x)).Nonempty →
        J i = c ∧ P i ≤ LinearMap.ker (J : H →ₗ[ℝ] F)) :
    J (adjustmentMap Q (fun y => Q.starProjection (O.ambient y)) ψ z) = c :=
  adjustmentMap_level Q J hQ O.ambient ψ hz (O.ambient_starProjection_eq_of_mem_tsupport Q ψ J hstage)

theorem adjustment_eq (O : CloudManifold k K ε cw S T r P) (Q : Submodule ℝ H)
    (J : H →L[ℝ] F) (hQ : Qᗮ ≤ LinearMap.ker (J : H →ₗ[ℝ] F)) (ψ : H → ℝ) {x z : H} {c : F}
    (hz : J z = c)
    (hstage : z ∈ tsupport ψ → x ∈ S ∧ Q.starProjection z ∈ ball x (r x) ∧
      ∀ i ∈ O.I, (closedBall i (80 * ε⁻¹ * r i) ∩ ball x (8 * ε⁻¹ * r x)).Nonempty →
        J i = c ∧ P i ≤ LinearMap.ker (J : H →ₗ[ℝ] F)) :
    J (adjustmentMap Q (fun y => Q.starProjection (O.ambient y)) ψ z) = J z := by
  rw [O.adjustment_level Q J hQ ψ hz hstage, hz]

theorem adjustment_scalar (O : CloudManifold k K ε cw S T r P) (Q : Submodule ℝ H)
    (v : H →L[ℝ] ℝ) (hQ : Qᗮ ≤ LinearMap.ker (v : H →ₗ[ℝ] ℝ)) (ψ : H → ℝ) {x z : H}
    (hz : v z = 1)
    (hstage : z ∈ tsupport ψ → x ∈ S ∧ Q.starProjection z ∈ ball x (r x) ∧
      ∀ i ∈ O.I, (closedBall i (80 * ε⁻¹ * r i) ∩ ball x (8 * ε⁻¹ * r x)).Nonempty →
        v i = 1 ∧ P i ≤ LinearMap.ker (v : H →ₗ[ℝ] ℝ)) :
    v (adjustmentMap Q (fun y => Q.starProjection (O.ambient y)) ψ z) = 1 :=
  O.adjustment_level Q v hQ ψ hz hstage

theorem adjust_value_le
    (O : CloudManifold k K ε cw S T r P)
    (Q : Submodule ℝ H) (ψ : H → ℝ) (hψ : ∀ z, ψ z ∈ Icc (0 : ℝ) 1) {x z : H} (hx : x ∈ S)
    (hw : Q.starProjection z ∈ ball x (r x)) :
    ‖adjustmentMap Q (fun y => Q.starProjection (O.ambient y)) ψ z - z‖ ≤
      ε * r x + dist (Q.starProjection z) x := by
  set w := Q.starProjection z with hwdef
  have hval := (O.ambient_value_deriv hx hw).1
  have hww : Q.starProjection w = w :=
    Submodule.starProjection_eq_self_iff.mpr (Q.starProjection_apply_mem z)
  have h1 : adjustmentMap Q (fun y => Q.starProjection (O.ambient y)) ψ z - z =
      ψ z • Q.starProjection (O.ambient w - w) := by
    rw [adjustmentMap_apply, map_sub, hww, add_sub_cancel_left]
  have h2 : ‖(w - x) - (P x).starProjection (w - x)‖ ≤ ‖w - x‖ := by
    rw [← Submodule.starProjection_orthogonal_val]
    exact Submodule.norm_starProjection_apply_le _ _
  have h3 : ‖O.ambient w - w‖ ≤ ε * r x + ‖w - x‖ := by
    have h4 : O.ambient w - w = (O.ambient w - (x + (P x).starProjection (w - x))) -
        ((w - x) - (P x).starProjection (w - x)) := by abel
    rw [h4]
    exact (norm_sub_le _ _).trans (add_le_add hval h2)
  rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ z).1, dist_eq_norm]
  calc ψ z * ‖Q.starProjection (O.ambient w - w)‖ ≤ 1 * ‖O.ambient w - w‖ :=
        mul_le_mul (hψ z).2 (Submodule.norm_starProjection_apply_le _ _) (norm_nonneg _)
          zero_le_one
    _ ≤ ε * r x + ‖w - x‖ := by rw [one_mul]; exact h3

private theorem window_dist_le {d ly lx a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 10000) (hlx : 0 ≤ lx)
    (hd : d ≤ 80 * a * ly + 8 * a * lx) (hl : ly ≤ lx + d) : d ≤ lx / 100 := by
  have h1 : d ≤ 80 * a * (lx + d) + 8 * a * lx := by
    have : 80 * a * ly ≤ 80 * a * (lx + d) := by
      have h80 : 0 ≤ 80 * a := by positivity
      exact mul_le_mul_of_nonneg_left hl h80
    linarith
  have h2 : d * (1 - 80 * a) ≤ 88 * a * lx := by linarith
  have h3 : 88 * a * lx ≤ 88 / 10000 * lx := by
    have : 88 * a ≤ 88 / 10000 := by linarith
    exact mul_le_mul_of_nonneg_right this hlx
  have h4 : 992 / 1000 ≤ 1 - 80 * a := by linarith
  by_cases hd0 : d ≤ 0
  · have : 0 ≤ lx / 100 := by positivity
    linarith
  · have hd0 : 0 < d := lt_of_not_ge hd0
    have h5 : d * (992 / 1000) ≤ d * (1 - 80 * a) := mul_le_mul_of_nonneg_left h4 hd0.le
    linarith

theorem adjustmentMap_marker_eq_one
    (O : CloudManifold k K ε cw S T r P) (Q : Submodule ℝ H)
    (pr : H →L[ℝ] H) (hπ : ∀ v, Q.starProjection v = pr v) (ψ : H → ℝ) (v : H →L[ℝ] ℝ)
    (hQv : Qᗮ ≤ LinearMap.ker (v : H →ₗ[ℝ] ℝ)) (ℓ : H → ℝ)
    (hℓ : ∀ x ∈ S, ∀ y ∈ S, |ℓ y - ℓ x| ≤ dist y x) (hℓS : ∀ y ∈ S, 0 ≤ ℓ y) {σ : ℝ}
    (hσε : σ ≤ ε / 10000) (hr : ∀ y ∈ S, r y = σ * ℓ y) (u z : H) {l : ℝ}
    (hℓu : ℓ (pr u) = l) (hloc : z ∈ tsupport ψ → pr u ∈ S) (hz : ‖z - u‖ < σ * l)
    (hcontrib : ∀ y ∈ S, dist y (pr u) ≤ l / 100 →
      v y = 1 ∧ P y ≤ LinearMap.ker (v : H →ₗ[ℝ] ℝ))
    (hz1 : v z = 1) :
    v (adjustmentMap Q (fun y => Q.starProjection (O.ambient y)) ψ z) = 1 := by
  have hε := O.eps_pos
  have hσl : 0 < σ * l := lt_of_le_of_lt (norm_nonneg _) hz
  refine O.adjustment_level Q v hQv ψ (x := pr u) hz1 fun hz0 => ?_
  have hx := hloc hz0
  have hrx : r (pr u) = σ * l := by rw [hr _ hx, hℓu]
  have hdist : dist (Q.starProjection z) (pr u) ≤ ‖z - u‖ := by
    rw [dist_eq_norm, ← hπ u, ← map_sub]
    exact Submodule.norm_starProjection_apply_le _ _
  have hw : Q.starProjection z ∈ ball (pr u) (r (pr u)) := by
    rw [mem_ball, hrx]
    exact lt_of_le_of_lt hdist hz
  refine ⟨hx, hw, fun y hyI hwin => ?_⟩
  have hy : y ∈ S := O.I_subset hyI
  obtain ⟨w, hw1, hw2⟩ := hwin
  have hdyx : dist y (pr u) ≤ 80 * (ε⁻¹ * σ) * ℓ y + 8 * (ε⁻¹ * σ) * l := by
    have h1 : dist w y ≤ 80 * ε⁻¹ * r y := mem_closedBall.mp hw1
    have h2 : dist w (pr u) < 8 * ε⁻¹ * r (pr u) := mem_ball.mp hw2
    rw [hr y hy] at h1
    rw [hrx] at h2
    have h3 := dist_triangle_left y (pr u) w
    have e1 : 80 * ε⁻¹ * (σ * ℓ y) = 80 * (ε⁻¹ * σ) * ℓ y := by ring
    have e2 : 8 * ε⁻¹ * (σ * l) = 8 * (ε⁻¹ * σ) * l := by ring
    linarith
  have hlip : ℓ y ≤ l + dist y (pr u) := by
    have h1 : |ℓ y - l| ≤ dist y (pr u) := by
      rw [← hℓu]
      exact hℓ _ hx y hy
    linarith [(abs_le.mp h1).2]
  have hl0 : 0 ≤ l := hℓu ▸ hℓS _ hx
  have hσ : 0 < σ := by
    by_contra h
    have : σ * l ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hl0
    linarith
  have ha0 : 0 ≤ ε⁻¹ * σ := by positivity
  have ha : ε⁻¹ * σ ≤ 1 / 10000 := by
    rw [inv_mul_le_iff₀ hε]
    linarith
  exact hcontrib y hy (window_dist_le ha0 ha hl0 hdyx hlip)

section AdjustmentStep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {k K : ℕ} {ε cw : ℝ} {S T : Set H} {r : H → ℝ} {P : H → Submodule ℝ H}

theorem adjustmentMap_step_estimates_of_radius_comparison {F' : Type*}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (O : CloudManifold k K ε cw S T r P)
    (Q : Submodule ℝ H) (pr : H →L[ℝ] H) (hπ : ∀ v, Q.starProjection v = pr v) (ψ : H → ℝ)
    (hψ : ∀ z, ψ z ∈ Icc (0 : ℝ) 1) (J : H →L[ℝ] F')
    (hQJ : Qᗮ ≤ LinearMap.ker (J : H →ₗ[ℝ] F')) {σ l : ℝ} (u z : H) (c : F')
    (hloc : z ∈ tsupport ψ → pr u ∈ S)
    (hrx : z ∈ tsupport ψ → 3 / 5 * (σ * l) ≤ r (pr u) ∧ r (pr u) ≤ 5 / 3 * (σ * l))
    (hz : ‖z - u‖ < 3 / 5 * (σ * l))
    (hcontrib : z ∈ tsupport ψ → ∀ y ∈ O.I,
      (closedBall y (80 * ε⁻¹ * r y) ∩ ball (pr u) (8 * ε⁻¹ * r (pr u))).Nonempty →
        J y = c ∧ P y ≤ LinearMap.ker (J : H →ₗ[ℝ] F')) :
    ‖adjustmentMap Q (fun y => Q.starProjection (O.ambient y)) ψ z - z‖ ≤
        ‖z - u‖ + ε * (5 / 3 * (σ * l)) ∧
      (J z = c → J (adjustmentMap Q (fun y => Q.starProjection (O.ambient y)) ψ z) = c) := by
  have hε := O.eps_pos
  have hσl : 0 < 3 / 5 * (σ * l) := lt_of_le_of_lt (norm_nonneg _) hz
  by_cases hz0 : z ∈ tsupport ψ
  · have hx := hloc hz0
    obtain ⟨hr1, hr2⟩ := hrx hz0
    have hdist : dist (Q.starProjection z) (pr u) ≤ ‖z - u‖ := by
      rw [dist_eq_norm, ← hπ u, ← map_sub]
      exact Submodule.norm_starProjection_apply_le _ _
    have hw : Q.starProjection z ∈ ball (pr u) (r (pr u)) := by
      rw [mem_ball]
      linarith
    refine ⟨?_, fun hJ => O.adjustment_level Q J hQJ ψ (x := pr u) hJ
      fun _ => ⟨hx, hw, hcontrib hz0⟩⟩
    have h := O.adjust_value_le Q ψ hψ hx hw
    have h2 : ε * r (pr u) ≤ ε * (5 / 3 * (σ * l)) := mul_le_mul_of_nonneg_left hr2 hε.le
    linarith
  · have h0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz0
    have hid : adjustmentMap Q (fun y => Q.starProjection (O.ambient y)) ψ z = z := by
      rw [adjustmentMap_apply, h0, zero_smul, add_zero]
    rw [hid]
    refine ⟨?_, fun hJ => hJ⟩
    simp only [sub_self, norm_zero]
    have h1 : 0 ≤ ε * (5 / 3 * (σ * l)) := mul_nonneg hε.le (by linarith)
    linarith [norm_nonneg (z - u)]

end AdjustmentStep

end CloudManifold

theorem chain3_level {k₁ k₂ k₃ K₁ K₂ K₃ : ℕ} {ε₁ ε₂ ε₃ cw₁ cw₂ cw₃ : ℝ}
    {S₁ S₂ S₃ T₁ T₂ T₃ : Set H} {r₁ r₂ r₃ : H → ℝ} {P₁ P₂ P₃ : H → Submodule ℝ H}
    (O₁ : CloudManifold k₁ K₁ ε₁ cw₁ S₁ T₁ r₁ P₁)
    (O₂ : CloudManifold k₂ K₂ ε₂ cw₂ S₂ T₂ r₂ P₂)
    (O₃ : CloudManifold k₃ K₃ ε₃ cw₃ S₃ T₃ r₃ P₃) (Q₁ Q₂ Q₃ : Submodule ℝ H) (J : H →L[ℝ] F)
    (hQ₁ : Q₁ᗮ ≤ LinearMap.ker (J : H →ₗ[ℝ] F)) (hQ₂ : Q₂ᗮ ≤ LinearMap.ker (J : H →ₗ[ℝ] F))
    (hQ₃ : Q₃ᗮ ≤ LinearMap.ker (J : H →ₗ[ℝ] F)) (ψ₁ ψ₂ ψ₃ : H → ℝ) (u x₁ x₂ x₃ : H) {c : F}
    (hu : J u = c)
    (h₁ : u ∈ tsupport ψ₁ → x₁ ∈ S₁ ∧ Q₁.starProjection u ∈ ball x₁ (r₁ x₁) ∧
      ∀ i ∈ O₁.I, (closedBall i (80 * ε₁⁻¹ * r₁ i) ∩ ball x₁ (8 * ε₁⁻¹ * r₁ x₁)).Nonempty →
        J i = c ∧ P₁ i ≤ LinearMap.ker (J : H →ₗ[ℝ] F))
    (h₂ : adjustmentMap Q₁ (fun y => Q₁.starProjection (O₁.ambient y)) ψ₁ u ∈ tsupport ψ₂ →
      x₂ ∈ S₂ ∧ Q₂.starProjection (adjustmentMap Q₁ (fun y => Q₁.starProjection (O₁.ambient y))
        ψ₁ u) ∈ ball x₂ (r₂ x₂) ∧
      ∀ i ∈ O₂.I, (closedBall i (80 * ε₂⁻¹ * r₂ i) ∩ ball x₂ (8 * ε₂⁻¹ * r₂ x₂)).Nonempty →
        J i = c ∧ P₂ i ≤ LinearMap.ker (J : H →ₗ[ℝ] F))
    (h₃ : adjustmentMap Q₂ (fun y => Q₂.starProjection (O₂.ambient y)) ψ₂
        (adjustmentMap Q₁ (fun y => Q₁.starProjection (O₁.ambient y)) ψ₁ u) ∈ tsupport ψ₃ →
      x₃ ∈ S₃ ∧ Q₃.starProjection (adjustmentMap Q₂ (fun y => Q₂.starProjection (O₂.ambient y))
        ψ₂ (adjustmentMap Q₁ (fun y => Q₁.starProjection (O₁.ambient y)) ψ₁ u)) ∈
          ball x₃ (r₃ x₃) ∧
      ∀ i ∈ O₃.I, (closedBall i (80 * ε₃⁻¹ * r₃ i) ∩ ball x₃ (8 * ε₃⁻¹ * r₃ x₃)).Nonempty →
        J i = c ∧ P₃ i ≤ LinearMap.ker (J : H →ₗ[ℝ] F)) :
    J (adjustmentMap Q₁ (fun y => Q₁.starProjection (O₁.ambient y)) ψ₁ u) = c ∧
    J (adjustmentMap Q₂ (fun y => Q₂.starProjection (O₂.ambient y)) ψ₂
      (adjustmentMap Q₁ (fun y => Q₁.starProjection (O₁.ambient y)) ψ₁ u)) = c ∧
    J (adjustmentMap Q₃ (fun y => Q₃.starProjection (O₃.ambient y)) ψ₃
      (adjustmentMap Q₂ (fun y => Q₂.starProjection (O₂.ambient y)) ψ₂
        (adjustmentMap Q₁ (fun y => Q₁.starProjection (O₁.ambient y)) ψ₁ u))) = c := by
  have h₁' : J (adjustmentMap Q₁ (fun y => Q₁.starProjection (O₁.ambient y)) ψ₁ u) = c :=
    O₁.adjustment_level Q₁ J hQ₁ ψ₁ hu h₁
  have h₂' : J (adjustmentMap Q₂ (fun y => Q₂.starProjection (O₂.ambient y)) ψ₂
      (adjustmentMap Q₁ (fun y => Q₁.starProjection (O₁.ambient y)) ψ₁ u)) = c :=
    O₂.adjustment_level Q₂ J hQ₂ ψ₂ h₁' h₂
  have h₃' : J (adjustmentMap Q₃ (fun y => Q₃.starProjection (O₃.ambient y)) ψ₃
      (adjustmentMap Q₂ (fun y => Q₂.starProjection (O₂.ambient y)) ψ₂
        (adjustmentMap Q₁ (fun y => Q₁.starProjection (O₁.ambient y)) ψ₁ u))) = c :=
    O₃.adjustment_level Q₃ J hQ₃ ψ₃ h₂' h₃
  exact ⟨h₁', h₂', h₃'⟩

end DifferentialGeometry.MetricGeometry
