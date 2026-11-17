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
