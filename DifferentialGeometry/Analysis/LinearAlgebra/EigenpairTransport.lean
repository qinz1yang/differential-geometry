module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Spectral

theorem leastEigenpair_map_linearIsometry_smul
    {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (A : V →ₗ[ℝ] V) (c : ℝ) (hc : 0 < c)
    (e : V ≃ₗ[ℝ] W)
    (BV : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (BW : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (he : ∀ v w : V, BW (e v) (e w) = BV v w)
    (B : W →ₗ[ℝ] W)
    (hB : ∀ v, B (e v) = e (c • A v))
    (μ : ℝ) (w : W) (hw : BW w w = 1) (heig : B w = μ • w)
    (hmin : ∀ z : W, BW z z = 1 → μ ≤ BW (B z) z)
    (hsimple : Module.End.eigenspace B μ = Submodule.span ℝ {w}) :
    BV (e.symm w) (e.symm w) = 1 ∧
      A (e.symm w) = (μ / c) • e.symm w ∧
      (∀ z : V, BV z z = 1 → μ / c ≤ BV (A z) z) ∧
      Module.End.eigenspace A (μ / c) = Submodule.span ℝ {e.symm w} := by
  set v : V := e.symm w with hv_def
  have hev_image : e v = w := e.apply_symm_apply w
  have hunit : BV v v = 1 := by
    rw [← he v v, hev_image, hw]
  have heigen : A v = (μ / c) • v := by
    have h2 : c • A v = μ • v := by
      apply e.injective
      calc
        e (c • A v) = B (e v) := (hB v).symm
        _ = B w := by rw [hev_image]
        _ = μ • w := heig
        _ = μ • e v := by rw [hev_image]
        _ = e (μ • v) := by rw [map_smul]
    calc
      A v = c⁻¹ • (c • A v) := by rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul]
      _ = c⁻¹ • (μ • v) := by rw [h2]
      _ = (μ / c) • v := by rw [div_eq_inv_mul, smul_smul, mul_comm]
  have hmin' : ∀ z : V, BV z z = 1 → μ / c ≤ BV (A z) z := by
    intro z hz
    have hz' : BW (e z) (e z) = 1 := by rw [he z z, hz]
    have h := hmin (e z) hz'
    rw [hB z, he (c • A z) z, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    rw [div_le_iff₀ hc]
    simpa only [mul_comm] using h
  have hsimple' : Module.End.eigenspace A (μ / c) = Submodule.span ℝ {v} := by
    apply le_antisymm
    · intro z hz
      have hAz : A z = (μ / c) • z := Module.End.mem_eigenspace_iff.mp hz
      have hBz : e z ∈ Module.End.eigenspace B μ := by
        rw [Module.End.mem_eigenspace_iff]
        calc
          B (e z) = e (c • A z) := hB z
          _ = e (c • ((μ / c) • z)) := by rw [hAz]
          _ = e (μ • z) := by
            congr 1
            rw [smul_smul]
            field_simp
          _ = μ • e z := by rw [map_smul]
      rw [hsimple] at hBz
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hBz
      rw [Submodule.mem_span_singleton]
      refine ⟨a, ?_⟩
      calc
        a • v = a • e.symm w := by rw [hv_def]
        _ = e.symm (a • w) := by rw [map_smul]
        _ = e.symm (e z) := by rw [← ha]
        _ = z := e.symm_apply_apply z
    · rw [Submodule.span_le]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst z
      exact Module.End.mem_eigenspace_iff.mpr heigen
  exact ⟨hunit, heigen, hmin', hsimple'⟩

end DifferentialGeometry.Analysis.Spectral
