module

public import Mathlib.Analysis.Convex.Segment
public import DifferentialGeometry.Analysis.InnerProductSpace.AdjustmentFactorization

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem adjustmentMap_comp_eq_of_ker (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    {P : H → H} (hP : ∀ z, P z ∈ Q) (ψ : H → ℝ) (b : H →L[ℝ] F) (hb : ∀ q ∈ Q, b q = 0)
    (x : H) : b (adjustmentMap Q P ψ x) = b x := by
  rw [adjustmentMap_apply, map_add, map_smul,
    hb _ (Q.sub_mem (hP _) (Q.starProjection_apply_mem x)), smul_zero, add_zero]

theorem adjustmentMap_comp_two_eq_of_ker (Q₂ Q₃ : Submodule ℝ H)
    [Q₂.HasOrthogonalProjection] [Q₃.HasOrthogonalProjection] (h32 : Q₃ ≤ Q₂) {P₂ P₃ : H → H}
    (hP₂ : ∀ z, P₂ z ∈ Q₂) (hP₃ : ∀ z, P₃ z ∈ Q₃) (ψ₂ ψ₃ : H → ℝ) (b : H →L[ℝ] F)
    (hb : ∀ q ∈ Q₂, b q = 0) (x : H) :
    b (adjustmentMap Q₃ P₃ ψ₃ (adjustmentMap Q₂ P₂ ψ₂ x)) = b x := by
  rw [adjustmentMap_comp_eq_of_ker Q₃ hP₃ ψ₃ b (fun q hq => hb q (h32 hq)),
    adjustmentMap_comp_eq_of_ker Q₂ hP₂ ψ₂ b hb]

theorem clm_apply_starProjection_of_orth_le_ker (Q : Submodule ℝ H)
    [Q.HasOrthogonalProjection] (J : H →L[ℝ] F) (hQ : Qᗮ ≤ LinearMap.ker (J : H →ₗ[ℝ] F))
    (w : H) : J (Q.starProjection w) = J w := by
  have h : J (w - Q.starProjection w) = 0 := hQ (Q.sub_starProjection_mem_orthogonal w)
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

theorem clm_adjustmentMap (Q : Submodule ℝ H) [Q.HasOrthogonalProjection] (J : H →L[ℝ] F)
    (hQ : Qᗮ ≤ LinearMap.ker (J : H →ₗ[ℝ] F)) (a : H → H) (ψ : H → ℝ) (z : H) :
    J (adjustmentMap Q (fun y => Q.starProjection (a y)) ψ z) =
      J z + ψ z • (J (a (Q.starProjection z)) - J z) := by
  rw [adjustmentMap_apply, map_add, map_smul, map_sub,
    clm_apply_starProjection_of_orth_le_ker Q J hQ (a (Q.starProjection z)),
    clm_apply_starProjection_of_orth_le_ker Q J hQ z]

theorem adjustmentMap_level (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (J : H →L[ℝ] F) (hQ : Qᗮ ≤ LinearMap.ker (J : H →ₗ[ℝ] F)) (a : H → H) (ψ : H → ℝ) {z : H}
    {c : F} (hz : J z = c) (ha : ψ z ≠ 0 → J (a (Q.starProjection z)) = c) :
    J (adjustmentMap Q (fun y => Q.starProjection (a y)) ψ z) = c := by
  rw [clm_adjustmentMap Q J hQ a ψ z, hz]
  by_cases hψ : ψ z = 0
  · rw [hψ, zero_smul, add_zero]
  · rw [ha hψ, sub_self, smul_zero, add_zero]

theorem adjustmentMap_eq (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (J : H →L[ℝ] F) (hQ : Qᗮ ≤ LinearMap.ker (J : H →ₗ[ℝ] F)) (a : H → H) (ψ : H → ℝ) {z : H}
    (ha : ψ z ≠ 0 → J (a (Q.starProjection z)) = J z) :
    J (adjustmentMap Q (fun y => Q.starProjection (a y)) ψ z) = J z :=
  adjustmentMap_level Q J hQ a ψ rfl ha

theorem adjustmentMap_id_eq (Q : Submodule ℝ H) [Q.HasOrthogonalProjection]
    (J : H →L[ℝ] F) (hQ : Qᗮ ≤ LinearMap.ker (J : H →ₗ[ℝ] F)) (ψ : H → ℝ) (z : H) :
    J (adjustmentMap Q (fun y => Q.starProjection y) ψ z) = J z :=
  adjustmentMap_eq Q J hQ (fun y => y) ψ fun _ =>
    clm_apply_starProjection_of_orth_le_ker Q J hQ z

theorem id_stage_value (Q : Submodule ℝ H) [Q.HasOrthogonalProjection] (J : H →L[ℝ] F)
    (hQ : Qᗮ ≤ LinearMap.ker (J : H →ₗ[ℝ] F)) (ψ : H → ℝ) {z : H} {c : F} (hz : J z = c) :
    ψ z ≠ 0 → J (Q.starProjection z) = c := fun _ => by
  rw [clm_apply_starProjection_of_orth_le_ker Q J hQ z, hz]

theorem chain_level (Q : ℕ → Submodule ℝ H) [∀ n, (Q n).HasOrthogonalProjection]
    (J : H →L[ℝ] F) (hQ : ∀ n, (Q n)ᗮ ≤ LinearMap.ker (J : H →ₗ[ℝ] F)) (a : ℕ → H → H)
    (ψ : ℕ → H → ℝ) (g : ℕ → H)
    (hg : ∀ n, g (n + 1) = adjustmentMap (Q n) (fun y => (Q n).starProjection (a n y)) (ψ n) (g n))
    {c : F} (h0 : J (g 0) = c)
    (ha : ∀ n, J (g n) = c → ψ n (g n) ≠ 0 → J (a n ((Q n).starProjection (g n))) = c) :
    ∀ n, J (g n) = c := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [hg n]
    exact adjustmentMap_level (Q n) J (hQ n) (a n) (ψ n) ih (ha n ih)

theorem chain3_level (Q₁ Q₂ Q₃ : Submodule ℝ H) [Q₁.HasOrthogonalProjection]
    [Q₂.HasOrthogonalProjection] [Q₃.HasOrthogonalProjection] (J : H →L[ℝ] F)
    (hQ₁ : Q₁ᗮ ≤ LinearMap.ker (J : H →ₗ[ℝ] F)) (hQ₂ : Q₂ᗮ ≤ LinearMap.ker (J : H →ₗ[ℝ] F))
    (hQ₃ : Q₃ᗮ ≤ LinearMap.ker (J : H →ₗ[ℝ] F)) (a₁ a₂ a₃ : H → H) (ψ₁ ψ₂ ψ₃ : H → ℝ) (u : H)
    {c : F} (hu : J u = c) (h₁ : ψ₁ u ≠ 0 → J (a₁ (Q₁.starProjection u)) = c)
    (h₂ : J (adjustmentMap Q₁ (fun y => Q₁.starProjection (a₁ y)) ψ₁ u) = c →
      ψ₂ (adjustmentMap Q₁ (fun y => Q₁.starProjection (a₁ y)) ψ₁ u) ≠ 0 →
      J (a₂ (Q₂.starProjection (adjustmentMap Q₁ (fun y => Q₁.starProjection (a₁ y)) ψ₁ u))) = c)
    (h₃ : J (adjustmentMap Q₂ (fun y => Q₂.starProjection (a₂ y)) ψ₂
        (adjustmentMap Q₁ (fun y => Q₁.starProjection (a₁ y)) ψ₁ u)) = c →
      ψ₃ (adjustmentMap Q₂ (fun y => Q₂.starProjection (a₂ y)) ψ₂
        (adjustmentMap Q₁ (fun y => Q₁.starProjection (a₁ y)) ψ₁ u)) ≠ 0 →
      J (a₃ (Q₃.starProjection (adjustmentMap Q₂ (fun y => Q₂.starProjection (a₂ y)) ψ₂
        (adjustmentMap Q₁ (fun y => Q₁.starProjection (a₁ y)) ψ₁ u)))) = c) :
    J (adjustmentMap Q₁ (fun y => Q₁.starProjection (a₁ y)) ψ₁ u) = c ∧
    J (adjustmentMap Q₂ (fun y => Q₂.starProjection (a₂ y)) ψ₂
      (adjustmentMap Q₁ (fun y => Q₁.starProjection (a₁ y)) ψ₁ u)) = c ∧
    J (adjustmentMap Q₃ (fun y => Q₃.starProjection (a₃ y)) ψ₃
      (adjustmentMap Q₂ (fun y => Q₂.starProjection (a₂ y)) ψ₂
        (adjustmentMap Q₁ (fun y => Q₁.starProjection (a₁ y)) ψ₁ u))) = c := by
  have g₁ := adjustmentMap_level Q₁ J hQ₁ a₁ ψ₁ hu h₁
  have g₂ := adjustmentMap_level Q₂ J hQ₂ a₂ ψ₂ g₁ (h₂ g₁)
  exact ⟨g₁, g₂, adjustmentMap_level Q₃ J hQ₃ a₃ ψ₃ g₂ (h₃ g₂)⟩

theorem segment_level (J : H →L[ℝ] F) {u w : H} {c : F} (hu : J u = c) (hw : J w = c) :
    ∀ q ∈ segment ℝ u w, J q = c := by
  rintro q ⟨s, t, -, -, hst, rfl⟩
  rw [map_add, map_smul, map_smul, hu, hw, ← add_smul, hst, one_smul]

theorem segment_norm_sub_le (J : H →L[ℝ] F) {u w : H} :
    ∀ q ∈ segment ℝ u w, ‖J (q - u)‖ ≤ ‖J (w - u)‖ := by
  rintro q ⟨s, t, hs, ht, hst, rfl⟩
  have hq : s • u + t • w - u = t • (w - u) := by
    rw [show s = 1 - t by linarith, sub_smul, one_smul, smul_sub]
    abel
  have ht1 : t ≤ 1 := by linarith
  rw [hq, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  exact mul_le_of_le_one_left (norm_nonneg _) ht1

theorem adjustmentMap_marker {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (Q : Submodule ℝ H) (P : H → H) (hP : ∀ y, Q.starProjection y = P y)
    (a : H → H) (ψ : H → ℝ) (ℓ : H →L[ℝ] ℝ) (hJQ : ∀ y, ℓ (P y) = ℓ y) {y : H} {c : ℝ}
    (hy : ℓ (P (a (P y))) = c) (hψ : ψ y = 1) :
    ℓ (adjustmentMap Q (fun z => Q.starProjection (a z)) ψ y) = c := by
  refine adjustmentMap_apply_eq Q (fun z => Q.starProjection (a z)) ψ ℓ
    (fun z => (congrArg ℓ (hP z)).trans (hJQ z)) ?_ (Or.inl hψ)
  change ℓ (Q.starProjection (a (Q.starProjection y))) = c
  rw [hP, hP]
  exact hy

end DifferentialGeometry.Analysis
