module

public import Mathlib.Analysis.InnerProductSpace.ConformalLinearMap
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem norm_fderiv_sq_mul_of_dist_sq_mul_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {D : E → ℝ} {x : E}
    (hD : ContinuousAt D x) (hdiff : DifferentiableAt ℝ F x)
    (h : ∀ᶠ y in 𝓝 x, dist (F y) (F x) ^ 2 * D y * D x = dist y x ^ 2)
    (v : E) :
    ‖fderiv ℝ F x v‖ ^ 2 * D x ^ 2 = ‖v‖ ^ 2 := by
  have hcurve : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun t : ℝ => ‖t⁻¹ • (F (x + t • v) - F x)‖)
      (𝓝[>] 0) (𝓝 ‖fderiv ℝ F x v‖) :=
    (hdiff.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.norm
  have hDcurve : Tendsto (fun t : ℝ => D (x + t • v)) (𝓝[>] 0) (𝓝 (D x)) :=
    hD.tendsto.comp hcurve
  have hlim : Tendsto (fun t : ℝ =>
      ‖t⁻¹ • (F (x + t • v) - F x)‖ ^ 2 * (D (x + t • v) * D x))
      (𝓝[>] 0) (𝓝 (‖fderiv ℝ F x v‖ ^ 2 * (D x * D x))) :=
    (hslope.pow 2).mul (hDcurve.mul_const (D x))
  have heq : (fun t : ℝ =>
      ‖t⁻¹ • (F (x + t • v) - F x)‖ ^ 2 * (D (x + t • v) * D x)) =ᶠ[𝓝[>] 0]
      fun _ => ‖v‖ ^ 2 := by
    filter_upwards [hcurve h, self_mem_nhdsWithin] with t ht htp
    have htpos : 0 < t := htp
    have hb : ‖F (x + t • v) - F x‖ ^ 2 * D (x + t • v) * D x =
        t ^ 2 * ‖v‖ ^ 2 := by
      have ht' : dist (F (x + t • v)) (F x) ^ 2 * D (x + t • v) * D x =
          dist (x + t • v) x ^ 2 := by simpa using ht
      calc
        _ = ‖t • v‖ ^ 2 := by
          simpa only [dist_eq_norm, add_sub_cancel_left] using ht'
        _ = t ^ 2 * ‖v‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg htpos.le, mul_pow]
    simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr htpos.le), mul_pow]
    calc
      _ = t⁻¹ ^ 2 * (‖F (x + t • v) - F x‖ ^ 2 * D (x + t • v) * D x) := by ring
      _ = t⁻¹ ^ 2 * (t ^ 2 * ‖v‖ ^ 2) := by rw [hb]
      _ = ‖v‖ ^ 2 := by field_simp
  have := tendsto_nhds_unique (hlim.congr' heq) tendsto_const_nhds
  simpa only [pow_two] using this

theorem norm_fderiv_of_dist_sq_mul_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {D : E → ℝ} {x : E}
    (hD : ContinuousAt D x) (hDx : D x ≠ 0) (hdiff : DifferentiableAt ℝ F x)
    (h : ∀ᶠ y in 𝓝 x, dist (F y) (F x) ^ 2 * D y * D x = dist y x ^ 2)
    (v : E) :
    ‖fderiv ℝ F x v‖ = |D x|⁻¹ * ‖v‖ := by
  have hsq := norm_fderiv_sq_mul_of_dist_sq_mul_eq hD hdiff h v
  have hdx : |D x| ≠ 0 := abs_ne_zero.mpr hDx
  have hn : |D x| * ‖fderiv ℝ F x v‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
    rw [mul_pow, sq_abs, mul_comm]
    exact hsq
  calc
    _ = |D x|⁻¹ * (|D x| * ‖fderiv ℝ F x v‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ hdx, one_mul]
    _ = _ := by rw [hn]

theorem isConformalMap_fderiv_of_dist_sq_mul_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → E} {D : E → ℝ} {x : E}
    (hD : ContinuousAt D x) (hDx : D x ≠ 0) (hdiff : DifferentiableAt ℝ F x)
    (h : ∀ᶠ y in 𝓝 x, dist (F y) (F x) ^ 2 * D y * D x = dist y x ^ 2) :
    IsConformalMap (fderiv ℝ F x) := by
  let c := |D x|
  have hc : c ≠ 0 := abs_ne_zero.mpr hDx
  let L : E →ₗᵢ[ℝ] E :=
    { toLinearMap := (c • fderiv ℝ F x).toLinearMap
      norm_map' := fun v => by
        change ‖c • fderiv ℝ F x v‖ = ‖v‖
        rw [norm_smul, Real.norm_eq_abs, abs_abs,
          norm_fderiv_of_dist_sq_mul_eq hD hDx hdiff h v, ← mul_assoc,
          mul_inv_cancel₀ hc, one_mul] }
  refine ⟨c⁻¹, inv_ne_zero hc, L, ?_⟩
  ext v
  change fderiv ℝ F x v = c⁻¹ • (c • fderiv ℝ F x v)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

end DifferentialGeometry.Analysis
