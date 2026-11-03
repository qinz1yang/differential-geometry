module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace DifferentialGeometry.Analysis
namespace AffineMap

theorem eq_add_smul_of_eqOn_ker_nhds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : V →L[ℝ] ℝ) {v : V} (hv : φ v = 1) {H : V →ᵃ[ℝ] V} {x₀ : V}
    (hx₀ : φ x₀ = 0) {δ : ℝ} (hδ : 0 < δ)
    (hfix : ∀ x, ‖x - x₀‖ < δ → φ x = 0 → H x = x) (x : V) :
    H x = x + φ x • (H.linear v - v) := by
  have hHx₀ : H x₀ = x₀ := hfix x₀ (by simpa using hδ) hx₀
  have hsmall : ∀ u : V, φ u = 0 → ‖u‖ < δ → H.linear u = u := by
    intro u hu hun
    have hm : H (u + x₀) = H.linear u + H x₀ := by
      simpa [vadd_eq_add] using H.map_vadd x₀ u
    have h1 : H (u + x₀) = u + x₀ := by
      refine hfix (u + x₀) ?_ ?_
      · simpa [add_sub_cancel_right] using hun
      · simp [hu, hx₀]
    rw [h1, hHx₀] at hm
    exact (add_right_cancel hm).symm
  have hplane : ∀ u : V, φ u = 0 → H.linear u = u := by
    intro u hu
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let s : ℝ := δ / (2 * ‖u‖)
      have hs : 0 < s := by
        dsimp [s]
        positivity
      have hsu : φ (s • u) = 0 := by simp [hu]
      have hsn : ‖s • u‖ < δ := by
        rw [norm_smul, Real.norm_of_nonneg hs.le]
        dsimp [s]
        have hcalc : δ / (2 * ‖u‖) * ‖u‖ = δ / 2 := by
          field_simp [hnorm.ne']
        rw [hcalc]
        linarith
      have h1 := hsmall (s • u) hsu hsn
      rw [map_smul] at h1
      have h2 := congrArg (fun z : V => s⁻¹ • z) h1
      simpa [smul_smul, hs.ne'] using h2
  have hHx : H x = H.linear (x - x₀) + x₀ := by
    have h := H.map_vadd x₀ (x - x₀)
    rw [vadd_eq_add, vadd_eq_add, sub_add_cancel, hHx₀] at h
    exact h
  have hk : φ (x - φ x • v - x₀) = 0 := by
    simp [hv, hx₀]
  have hdec : x - x₀ = (x - φ x • v - x₀) + φ x • v := by
    abel
  rw [hHx, hdec, map_add, map_smul, hplane _ hk, smul_sub]
  abel

theorem eq_mul_of_eq_zero_on_ker_nhds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (φ : V →L[ℝ] ℝ) {v : V} (hv : φ v = 1) {G : V →ᵃ[ℝ] ℝ} {x₀ : V}
    (hx₀ : φ x₀ = 0) {δ : ℝ} (hδ : 0 < δ)
    (hzero : ∀ x, ‖x - x₀‖ < δ → φ x = 0 → G x = 0) (x : V) :
    G x = G.linear v * φ x := by
  have hGx₀ : G x₀ = 0 := hzero x₀ (by simpa using hδ) hx₀
  have hsmall : ∀ u : V, φ u = 0 → ‖u‖ < δ → G.linear u = 0 := by
    intro u hu hun
    have hm : G (u + x₀) = G.linear u + G x₀ := by
      simpa [vadd_eq_add] using G.map_vadd x₀ u
    have h1 : G (u + x₀) = 0 := by
      refine hzero (u + x₀) ?_ ?_
      · simpa [add_sub_cancel_right] using hun
      · simp [hu, hx₀]
    rw [h1, hGx₀, add_zero] at hm
    exact hm.symm
  have hplane : ∀ u : V, φ u = 0 → G.linear u = 0 := by
    intro u hu
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      let s : ℝ := δ / (2 * ‖u‖)
      have hs : 0 < s := by
        dsimp [s]
        positivity
      have hsu : φ (s • u) = 0 := by simp [hu]
      have hsn : ‖s • u‖ < δ := by
        rw [norm_smul, Real.norm_of_nonneg hs.le]
        dsimp [s]
        have hcalc : δ / (2 * ‖u‖) * ‖u‖ = δ / 2 := by
          field_simp [hnorm.ne']
        rw [hcalc]
        linarith
      have h1 := hsmall (s • u) hsu hsn
      rw [map_smul] at h1
      have h2 := congrArg (fun z : ℝ => s⁻¹ • z) h1
      simpa [smul_smul, hs.ne'] using h2
  have hGx : G x = G.linear (x - x₀) + G x₀ := by
    have h := G.map_vadd x₀ (x - x₀)
    rw [vadd_eq_add, vadd_eq_add, sub_add_cancel] at h
    exact h
  have hk : φ (x - φ x • v - x₀) = 0 := by
    simp [hv, hx₀]
  have hdec : x - x₀ = (x - φ x • v - x₀) + φ x • v := by
    abel
  rw [hGx, hdec, map_add, map_smul, hplane _ hk, zero_add, hGx₀, add_zero, smul_eq_mul, mul_comm]

end AffineMap
end DifferentialGeometry.Analysis
