import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryReplacementPiecesBCF2K
import DifferentialGeometry.Geometry.Collapse.BoundaryEarlyThresholdsBSTD1

set_option autoImplicit false

noncomputable section

open Set Function Filter

namespace DifferentialGeometry.Geometry.Collapse

theorem bcf02_register_thresholds_BCF2K {Δ : ℝ} (hΔ : 2 ≤ Δ) :
    ∃ b₀ μ₀ Λ₀ : ℝ, 0 < b₀ ∧ 0 < μ₀ ∧ 0 < Λ₀ ∧
      (∀ b, b < b₀ → b < 1 / 1000000 ∧ b ≤ bcf02Eta_BCF2K Δ ∧ 3 * b ≤ bcf02Sigma_BCF2K Δ ∧
        b * (2 * (20 * Δ + 1)) ≤ 1) ∧
      (∀ μ, μ < μ₀ → μ ≤ 1 / 10 ^ 8 ∧ μ * Δ < 1 / 10000) ∧
      (∀ Λ, Λ < Λ₀ → 1000000 * Δ * Λ < 1 / 100000) ∧
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1140 * Δ ≤ 35 * (n : ℝ) := by
  obtain ⟨hσ, -, hη, -⟩ := bcf02_constants_spec_BCF2K hΔ
  have hΔ0 : 0 < Δ := by linarith only [hΔ]
  have hH : 0 < 2 * (20 * Δ + 1) := by positivity
  set b₀ := min (min (1 / 10 ^ 7) (bcf02Eta_BCF2K Δ)) (min (bcf02Sigma_BCF2K Δ / 3)
    (1 / (2 * (20 * Δ + 1)))) with hb₀
  set μ₀ := min (1 / 10 ^ 8) (1 / (10000 * Δ)) with hμ₀
  set Λ₀ := 1 / (100000000000 * Δ) with hΛ₀
  have hb₀1 : b₀ ≤ 1 / 10 ^ 7 := (min_le_left _ _).trans (min_le_left _ _)
  have hb₀2 : b₀ ≤ bcf02Eta_BCF2K Δ := (min_le_left _ _).trans (min_le_right _ _)
  have hb₀3 : b₀ ≤ bcf02Sigma_BCF2K Δ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hb₀4 : b₀ ≤ 1 / (2 * (20 * Δ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hb₀pos : 0 < b₀ :=
    lt_min (lt_min (by norm_num) hη) (lt_min (div_pos hσ (by norm_num)) (by positivity))
  have hμ₀1 : μ₀ ≤ 1 / 10 ^ 8 := min_le_left _ _
  have hμ₀2 : μ₀ ≤ 1 / (10000 * Δ) := min_le_right _ _
  have hμ₀pos : 0 < μ₀ := lt_min (by norm_num) (by positivity)
  refine ⟨b₀, μ₀, Λ₀, hb₀pos, hμ₀pos, by positivity,
    fun b hb => ⟨by linarith only [hb, hb₀1], (hb.trans_le hb₀2).le,
      by linarith only [hb, hb₀3], ?_⟩,
    fun μ hμ => ⟨(hμ.trans_le hμ₀1).le, ?_⟩, fun Λ hΛ => ?_, ?_⟩
  · have h := mul_lt_mul_of_pos_right (hb.trans_le hb₀4) hH
    rw [div_mul_cancel₀ _ hH.ne'] at h
    exact h.le
  · have h := mul_lt_mul_of_pos_right (hμ.trans_le hμ₀2) hΔ0
    have he : 1 / (10000 * Δ) * Δ = 1 / 10000 := by field_simp [hΔ0.ne']
    rw [he] at h
    exact h
  · have h := mul_lt_mul_of_pos_left hΛ (by positivity : (0 : ℝ) < 1000000 * Δ)
    have he : 1000000 * Δ * (1 / (100000000000 * Δ)) = 1 / 100000 := by
      field_simp [hΔ0.ne'] <;> norm_num
    change 1000000 * Δ * Λ < 1000000 * Δ * (1 / (100000000000 * Δ)) at h
    rw [he] at h
    exact h
  · refine ⟨⌈1140 * Δ / 35⌉₊, fun n hn => ?_⟩
    have h1 : 1140 * Δ / 35 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    linarith only [h1]

theorem bcf02_register_example_BCF2K {Δ : ℝ} (hΔ : 2 ≤ Δ) :
    ∃ Λ μ τ σc σs b s β₂ T Lmax : ℝ, ∃ n : ℕ,
      0 < Λ ∧ 0 < μ ∧ 0 < τ ∧ 0 < σc ∧ 0 < σs ∧ 0 < b ∧ 0 < s ∧ 0 < β₂ ∧ 0 < Lmax ∧
      0 ≤ Λ ∧ μ ≤ 1 / 10 ^ 8 ∧ τ ≤ 1 / 10 ^ 8 ∧ σc ≤ 1 / 1000 ∧ 1140 * Δ ≤ 35 * (n : ℝ) ∧
      1000 * Δ ≤ T ∧ 0 ≤ σs ∧ σs ≤ 1 / 100 ∧ b < 1 / 1000000 ∧ s < 1 / 1000000 ∧
      β₂ < 1 / 1000000 ∧ (bcf02Sigma_BCF2K Δ)⁻¹ ≤ Lmax ∧ b ≤ bcf02Eta_BCF2K Δ ∧
      3 * b ≤ bcf02Sigma_BCF2K Δ ∧ b * (2 * (20 * Δ + 1)) ≤ 1 ∧
      1000000 * Δ * Λ < 1 / 100000 ∧ μ * Δ < 1 / 10000 := by
  obtain ⟨hσ, -, -, -⟩ := bcf02_constants_spec_BCF2K hΔ
  obtain ⟨b₀, μ₀, Λ₀, hb₀, hμ₀, hΛ₀, hb, hμ, hΛ, n₀, hn⟩ :=
    bcf02_register_thresholds_BCF2K hΔ
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hb (b₀ / 2) (by linarith only [hb₀])
  obtain ⟨hμ1, hμ2⟩ := hμ (μ₀ / 2) (by linarith only [hμ₀])
  refine ⟨Λ₀ / 2, μ₀ / 2, 1 / 10 ^ 9, 1 / 2000, 1 / 200, b₀ / 2, 1 / 10 ^ 7, 1 / 10 ^ 7,
    1000 * Δ, (bcf02Sigma_BCF2K Δ)⁻¹, n₀, by positivity, by positivity, by norm_num, by norm_num,
    by norm_num, by positivity, by norm_num, by norm_num, inv_pos.mpr hσ, by positivity, hμ1,
    by norm_num, by norm_num, hn n₀ le_rfl, le_rfl, by norm_num, by norm_num, hb1, by norm_num,
    by norm_num, le_rfl, hb2, hb3, hb4, hΛ (Λ₀ / 2) (by linarith only [hΛ₀]), hμ2⟩

theorem bcf02_register_given_BCF2K {Θ : BoundaryProducerThresholds_BSTD1}
    (E : BoundaryEarlyOver_BSTD1 Θ) :
    2 ≤ E.Δ ∧ 0 ≤ E.Λ ∧ E.μ ≤ 1 / 10 ^ 8 ∧ E.τ ≤ 1 / 10 ^ 8 ∧ 0 ≤ E.σs ∧ E.σs ≤ 1 / 100 ∧
      E.b < 1 / 1000000 ∧ E.b * (2 * (20 * E.Δ + 1)) ≤ 1 ∧ E.s < 1 / 1000000 ∧
      1000000 * E.Δ * E.Λ < 1 / 100000 := by
  have hΔ : 2 ≤ E.Δ := bcf02_register_delta_BCF2K E.β₂_pos E.β₂_lt E.Δ_gt
  have hΔ0 : 0 < E.Δ := by linarith only [hΔ]
  have hΔ4 : 10000 < E.Δ := by
    have h : 10000 < 100 / E.β₂ := by
      rw [lt_div_iff₀ E.β₂_pos]
      linarith only [E.β₂_lt]
    linarith only [h, E.Δ_gt]
  have hτ : E.τ ≤ 1 / 10 ^ 8 := by
    have hε := E.ε_pos
    have hε2 : E.ε ^ 2 ≤ (1 / 10 ^ 8) ^ 2 := pow_le_pow_left₀ hε.le E.ε_le8 2
    have hsq : Real.sqrt E.τ < 1 / 10 ^ 4 := by
      have := E.τ_sqrt
      linarith only [this, hε2]
    have h0 := Real.sqrt_nonneg E.τ
    have hsq2 : Real.sqrt E.τ ^ 2 = E.τ := Real.sq_sqrt E.τ_pos.le
    nlinarith only [h0, hsq, hsq2]
  have hbΔ : E.b * (100 * E.Δ) < 1 := by
    have h := E.b_inv
    have hb := E.b_pos
    rw [lt_inv_comm₀ (by positivity) hb] at h
    have h2 := mul_lt_mul_of_pos_right h (by positivity : (0 : ℝ) < 100 * E.Δ)
    rw [inv_mul_cancel₀ (by positivity)] at h2
    exact h2
  have hb1 : E.b < 1 / 1000000 := by
    have hb := E.b_pos
    nlinarith only [hb, hΔ4, hbΔ]
  have hb2 : E.b * (2 * (20 * E.Δ + 1)) ≤ 1 := by
    have hb := E.b_pos
    nlinarith only [hb, hΔ, hbΔ]
  have hs : E.s < 1 / 1000000 := by
    have h1 := E.s_lt_b'
    have h2 := E.b'_lt
    have h3 : 1 / (1000000 * E.Δ) ≤ 1 / 2000000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hΔ]
    linarith only [h1, h2, h3]
  exact ⟨hΔ, E.Λ_pos.le, E.μ_le8, hτ, E.σs_pos.le, E.σs_le, hb1, hb2, hs,
    bcf02_register_lipschitz_BCF2K (by linarith only [hΔ]) E.Λ_pos.le E.Λ_c5 E.s'_lt⟩

end DifferentialGeometry.Geometry.Collapse
