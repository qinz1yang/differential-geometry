module

public import DifferentialGeometry.Analysis.InnerProductSpace.StageRankComparison

@[expose] public section

set_option autoImplicit false

noncomputable section

open Function

namespace DifferentialGeometry.Analysis

theorem surjective_of_unit_pp_tangent {V H E : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℝ H) (D0 B : V →ₗ[ℝ] H) (Q : H →L[ℝ] H) {e δ Ξ Cu : ℝ} (w₀ : V)
    (hw₀ : 1 / 2 ≤ ‖L.starProjection (D0 w₀)‖) (hnormal : ‖D0 w₀ - L.starProjection (D0 w₀)‖ < e)
    (hup : ‖L.starProjection (D0 w₀)‖ ≤ Cu) (hB : ‖B w₀ - D0 w₀‖ ≤ δ)
    (hQ : ‖Q - L.starProjection‖ ≤ Ξ) (hΞ : 0 ≤ Ξ) (hsmall : δ + Ξ * (Cu + e + δ) < 1 / 2)
    (Tm : Submodule ℝ H) (hQT : LinearMap.range (Q : H →ₗ[ℝ] H) ≤ Tm)
    (hTdim : Module.finrank ℝ Tm = Module.finrank ℝ E) (hE : Module.finrank ℝ E = 1)
    (hLdim : Module.finrank ℝ L = 1)
    (κ : H →L[ℝ] E) {m a : ℝ} (hcof : ∀ w ∈ Tm, m * ‖w‖ ≤ a * ‖κ w‖) (hm : 0 < m) :
    Surjective fun v => κ (Q (B v)) := by
  have hu : L.orthogonalProjectionOnto (D0 w₀) ≠ 0 := by
    intro h0
    have h1 : L.starProjection (D0 w₀) = 0 := by
      simpa [Submodule.coe_orthogonalProjectionOnto_apply] using congrArg Subtype.val h0
    rw [h1, norm_zero] at hw₀
    linarith
  have hsurj : Surjective fun t : ℝ =>
      L.orthogonalProjectionOnto (LinearMap.toSpanSingleton ℝ H (D0 w₀) t) := by
    intro y
    obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' _ hu).mp hLdim y
    exact ⟨t, by simpa [LinearMap.toSpanSingleton_apply, map_smul] using ht⟩
  have hcomp := surjective_comp_of_rank_comparison (V := ℝ) (H := H) (E := E)
    L (0 : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) (fun t : ℝ => |t|) (fun _ ht => abs_pos.mpr ht)
    (LinearMap.toSpanSingleton ℝ H (D0 w₀)) (LinearMap.toSpanSingleton ℝ H (B w₀)) Q
    hsurj
    (fun t => by
      simpa [LinearMap.toSpanSingleton_apply, map_smul, ← smul_sub, norm_smul,
        Real.norm_eq_abs, mul_comm] using
        mul_le_mul_of_nonneg_left hnormal.le (abs_nonneg t))
    (fun t _ => by
      have h := mul_le_mul_of_nonneg_left hw₀ (abs_nonneg t)
      simpa [LinearMap.toSpanSingleton_apply, map_smul, norm_smul, Real.norm_eq_abs,
        mul_comm, mul_assoc] using h)
    (fun t => by
      simpa [LinearMap.toSpanSingleton_apply, map_smul, norm_smul, Real.norm_eq_abs,
        mul_comm] using mul_le_mul_of_nonneg_left hup (abs_nonneg t))
    (fun t => by
      simpa [LinearMap.toSpanSingleton_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
        mul_comm] using mul_le_mul_of_nonneg_left hB (abs_nonneg t))
    hQ hΞ hsmall Tm hQT (hTdim.trans (hE.trans hLdim.symm)) (hLdim.trans hE.symm) κ hcof hm
  intro y
  obtain ⟨t, ht⟩ := hcomp y
  exact ⟨t • w₀, by simpa [LinearMap.toSpanSingleton_apply, map_smul] using ht⟩

end DifferentialGeometry.Analysis
