module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

theorem inner_toLp_two (x y : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (WithLp.toLp 2 ![x, y] : EuclideanSpace ℝ (Fin 2)) ξ = x * ξ 0 + y * ξ 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial]
  ring

theorem surjective_of_unit_approx {V F : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (A : V →ₗ[ℝ] F)
    (h : ∀ ξ : F, ‖ξ‖ = 1 → ∃ v, ‖A v - ξ‖ < 1) : Function.Surjective A := by
  by_contra hns
  have hne : LinearMap.range A ≠ ⊤ := fun h' => hns (LinearMap.range_eq_top.mp h')
  have hperp : (LinearMap.range A)ᗮ ≠ ⊥ := by
    intro hbot
    exact hne (Submodule.orthogonal_eq_bot_iff.mp hbot)
  obtain ⟨ξ₀, hξ₀K, hξ₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp
  have hn0 : ‖ξ₀‖ ≠ 0 := norm_ne_zero_iff.mpr hξ₀
  set ξ : F := ‖ξ₀‖⁻¹ • ξ₀ with hξdef
  have hξ : ‖ξ‖ = 1 := by
    rw [hξdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0]
  have hξK : ξ ∈ (LinearMap.range A)ᗮ := Submodule.smul_mem _ _ hξ₀K
  obtain ⟨v, hv⟩ := h ξ hξ
  have horth : inner ℝ (A v) ξ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' _ _).mp hξK (A v) (LinearMap.mem_range_self A v)
  have hsq : ‖A v - ξ‖ * ‖A v - ξ‖ = ‖A v‖ * ‖A v‖ + ‖ξ‖ * ‖ξ‖ :=
    norm_sub_sq_eq_norm_sq_add_norm_sq_real horth
  rw [hξ] at hsq
  have h0 : 0 ≤ ‖A v - ξ‖ := norm_nonneg _
  nlinarith [mul_self_nonneg ‖A v‖]

theorem conorm_perturb {T : Type*} (S : Set T) (a b : T → EuclideanSpace ℝ (Fin 2))
    {c ε : ℝ} (ha : ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 → ∃ W ∈ S, c < inner ℝ (a W) ξ)
    (hab : ∀ W ∈ S, ‖b W - a W‖ ≤ ε) (ξ : EuclideanSpace ℝ (Fin 2)) (hξ : ‖ξ‖ = 1) :
    ∃ W ∈ S, c - ε < inner ℝ (b W) ξ := by
  obtain ⟨W, hW, h⟩ := ha ξ hξ
  refine ⟨W, hW, ?_⟩
  have h1 : inner ℝ (b W) ξ = inner ℝ (b W - a W) ξ + inner ℝ (a W) ξ := by
    rw [inner_sub_left]
    ring
  have h2 : |inner ℝ (b W - a W) ξ| ≤ ‖b W - a W‖ := by
    have h3 := abs_real_inner_le_norm (b W - a W) ξ
    rwa [hξ, mul_one] at h3
  have h4 := (abs_le.mp h2).1
  linarith [hab W hW]

theorem surjective_of_conorm_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (h : ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 → ∃ W, 0 < inner ℝ (A W) ξ) :
    Function.Surjective A := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  have hK : (LinearMap.range A)ᗮ ≠ ⊥ := by
    rwa [Ne, Submodule.orthogonal_eq_bot_iff]
  obtain ⟨ξ, hξK, hξ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have hζ : ‖‖ξ‖⁻¹ • ξ‖ = 1 := norm_smul_inv_norm hξ0
  obtain ⟨W, hW⟩ := h (‖ξ‖⁻¹ • ξ) hζ
  have hζK : ‖ξ‖⁻¹ • ξ ∈ (LinearMap.range A)ᗮ := Submodule.smul_mem _ _ hξK
  have h0 : inner ℝ (A W) (‖ξ‖⁻¹ • ξ) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self A W) hζK
  linarith

theorem surjective_prod_of_conorm_perturbation
    {V : Type*} [AddCommGroup V] [Module ℝ V] (Sp : Set V)
    (dη dt dgq dT : V →ₗ[ℝ] ℝ)
    (hco : ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 →
      ∃ W ∈ Sp, 9 / 10 < dη W * ξ 0 + dt W * ξ 1)
    (hpert : ∀ W ∈ Sp, |dgq W - dη W| + |dT W - dt W| < 1 / 2) :
    Function.Surjective fun W => (dgq W, dT W) := by
  let A : V →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun W => WithLp.toLp 2 ![dgq W, dT W]
      map_add' := fun u v => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun r v => by
        ext i
        fin_cases i <;> simp }
  have hA : Function.Surjective A := by
    refine surjective_of_conorm_pos A fun ξ hξ => ?_
    obtain ⟨W, hW, h9⟩ := hco ξ hξ
    refine ⟨W, ?_⟩
    change 0 < inner ℝ (WithLp.toLp 2 ![dgq W, dT W] : EuclideanSpace ℝ (Fin 2)) ξ
    rw [inner_toLp_two]
    have hξ0 : |ξ 0| ≤ 1 := by
      have := PiLp.norm_apply_le ξ 0
      rw [hξ] at this
      simpa using this
    have hξ1 : |ξ 1| ≤ 1 := by
      have := PiLp.norm_apply_le ξ 1
      rw [hξ] at this
      simpa using this
    have h1 : dgq W * ξ 0 + dT W * ξ 1 =
        (dη W * ξ 0 + dt W * ξ 1) + ((dgq W - dη W) * ξ 0 + (dT W - dt W) * ξ 1) := by ring
    have h2 : |(dgq W - dη W) * ξ 0| ≤ |dgq W - dη W| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hξ0
    have h3 : |(dT W - dt W) * ξ 1| ≤ |dT W - dt W| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hξ1
    have h4 := hpert W hW
    have h5 := (abs_le.mp h2).1
    have h6 := (abs_le.mp h3).1
    have h7 := neg_abs_le (dgq W - dη W)
    have h8 := neg_abs_le (dT W - dt W)
    rw [h1]
    linarith
  intro y
  obtain ⟨W, hW⟩ := hA (WithLp.toLp 2 ![y.1, y.2])
  refine ⟨W, ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hW
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hW
  simp only [A, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  exact Prod.ext h0 h1

end DifferentialGeometry.Analysis
