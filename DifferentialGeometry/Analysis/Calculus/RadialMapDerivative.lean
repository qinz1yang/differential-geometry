module

public import DifferentialGeometry.Analysis.Calculus.NormDerivative
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import DifferentialGeometry.Topology.Manifold.OpenEmbedding

@[expose] public section

noncomputable section
open Set Filter Function
open scoped Topology ContDiff Manifold InnerProductSpace

namespace DifferentialGeometry.Analysis

theorem hasFDerivAt_smul_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : ℝ → ℝ} {h' : ℝ} {x : E} (hx : x ≠ 0) (hh : HasDerivAt h h' ‖x‖) :
    HasFDerivAt (fun v : E => h ‖v‖ • v)
      (h ‖x‖ • (1 : E →L[ℝ] E)
        + (h' * (‖x‖)⁻¹) • ((innerSL ℝ x).smulRight x)) x := by
  have hcomp : HasFDerivAt (fun v : E => h ‖v‖)
      ((h' * (‖x‖)⁻¹) • innerSL ℝ x) x := by
    have h1 := hh.comp_hasFDerivAt x (hasFDerivAt_norm hx)
    rw [smul_smul] at h1
    exact h1
  have hid : HasFDerivAt (fun v : E => v) (1 : E →L[ℝ] E) x := hasFDerivAt_id x
  have h := hcomp.smul hid
  have hsr : (((h' * (‖x‖)⁻¹) • innerSL ℝ x).smulRight x : E →L[ℝ] E)
      = (h' * (‖x‖)⁻¹) • ((innerSL ℝ x).smulRight x) := by
    ext v
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply]
    rw [smul_eq_mul, smul_smul]
  rw [hsr] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  rfl

theorem contDiff_radialMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : ℝ → ℝ} {c : ℝ} (hh : ContDiffOn ℝ ∞ h (Ioi 0))
    (hconst : ∀ᶠ s in 𝓝[>] (0 : ℝ), h s = c) :
    ContDiff ℝ ∞ (fun v : E => h ‖v‖ • v) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hv : v = 0
  · subst hv
    have hconst' : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < s → h s = c :=
      eventually_nhdsWithin_iff.mp hconst
    have hnear : ∀ᶠ w in 𝓝 (0 : E), 0 < ‖w‖ → h ‖w‖ = c := by
      simpa only [norm_zero] using
        (show Tendsto (fun w : E => ‖w‖) (𝓝 (0 : E)) (𝓝 (0 : ℝ)) from by
          simpa using tendsto_norm (x := (0 : E))).eventually hconst'
    have hev : (fun w : E => h ‖w‖ • w) =ᶠ[𝓝 (0 : E)] fun w : E => c • w := by
      filter_upwards [hnear] with w hw
      by_cases hw0 : w = 0
      · subst hw0
        simp
      · rw [hw (norm_pos_iff.mpr hw0)]
    exact (contDiffAt_const (x := (0 : E)) (c := c) |>.smul contDiffAt_id).congr_of_eventuallyEq hev
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    exact ((hh.contDiffAt (isOpen_Ioi.mem_nhds hpos)).comp v
      (contDiffAt_norm (𝕜 := ℝ) hv)).smul contDiffAt_id

private theorem injective_radialCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) {h h' : ℝ} (h0 : h ≠ 0) (h1 : h + ‖x‖ * h' ≠ 0) :
    Injective (h • (1 : E →L[ℝ] E) + (h' * (‖x‖)⁻¹) • ((innerSL ℝ x).smulRight x)) := by
  intro v w hvw
  let D : E →L[ℝ] E := h • (1 : E →L[ℝ] E) + (h' * (‖x‖)⁻¹) • ((innerSL ℝ x).smulRight x)
  have hDval : ∀ u : E, D u = h • u + (h' * (‖x‖)⁻¹) • (⟪x, u⟫_ℝ • x) := by
    intro u
    simp only [D, add_apply, smul_apply, one_apply_eq_self,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have hD : D (v - w) = 0 := by
    change D v = D w at hvw
    rw [map_sub, hvw, sub_self]
  have hinner : ⟪x, D (v - w)⟫_ℝ = 0 := by rw [hD, inner_zero_right]
  have hxx : ⟪x, x⟫_ℝ = (‖x‖ : ℝ) ^ 2 := inner_self_eq_norm_sq_to_K x
  rw [hDval, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, hxx] at hinner
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hkey : ⟪x, v - w⟫_ℝ * (h + ‖x‖ * h') = 0 := by
    have halg : h * ⟪x, v - w⟫_ℝ + h' * (‖x‖)⁻¹ * (⟪x, v - w⟫_ℝ * (‖x‖ : ℝ) ^ 2)
        = ⟪x, v - w⟫_ℝ * (h + ‖x‖ * h') := by
      field_simp
    rw [halg] at hinner
    exact hinner
  have hp : ⟪x, v - w⟫_ℝ = 0 := by
    rcases mul_eq_zero.mp hkey with hh | hh
    · exact hh
    · exact absurd hh h1
  have hzero : h • (v - w) = 0 := by
    have hh := hD
    rw [hDval] at hh
    simp only [hp, smul_zero, zero_smul, add_zero] at hh
    exact hh
  have hsub : v - w = 0 := by
    rcases smul_eq_zero.mp hzero with hh | hh
    · exact absurd hh h0
    · exact hh
  exact sub_eq_zero.mp hsub

theorem isLocalDiffeomorph_radialMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {h : ℝ → ℝ} {c : ℝ}
    (hh : ContDiffOn ℝ ∞ h (Ioi 0)) (hconst : ∀ᶠ s in 𝓝[>] (0 : ℝ), h s = c) (hc : c ≠ 0)
    (hne : ∀ s, 0 < s → h s ≠ 0) (hderiv : ∀ s, 0 < s → h s + s * deriv h s ≠ 0) :
    IsLocalDiffeomorph (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) ∞
      (fun v : E => h ‖v‖ • v) := by
  refine DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv _
    (contDiff_radialMap hh hconst).contMDiff ?_ rfl
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have hconst' : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < s → h s = c :=
      eventually_nhdsWithin_iff.mp hconst
    have hnear : ∀ᶠ w in 𝓝 (0 : E), 0 < ‖w‖ → h ‖w‖ = c := by
      simpa only [norm_zero] using
        (show Tendsto (fun w : E => ‖w‖) (𝓝 (0 : E)) (𝓝 (0 : ℝ)) from by
          simpa using tendsto_norm (x := (0 : E))).eventually hconst'
    have hev : (fun w : E => h ‖w‖ • w) =ᶠ[𝓝 (0 : E)] fun w : E => c • w := by
      filter_upwards [hnear] with w hw
      by_cases hw0 : w = 0
      · subst hw0
        simp
      · rw [hw (norm_pos_iff.mpr hw0)]
    have hlin : fderiv ℝ (fun w : E => h ‖w‖ • w) 0 = c • (1 : E →L[ℝ] E) := by
      rw [Filter.EventuallyEq.fderiv_eq hev]
      exact ((hasFDerivAt_id (x := (0 : E))).const_smul c).fderiv
    rw [mfderiv_eq_fderiv, hlin]
    intro u v huv
    exact smul_right_injective (M := E) hc huv
  · have hxs : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
    have hd : HasDerivAt h (deriv h ‖x‖) ‖x‖ :=
      ((hh.contDiffAt (isOpen_Ioi.mem_nhds hxs)).differentiableAt (by simp)).hasDerivAt
    rw [mfderiv_eq_fderiv]
    rw [(hasFDerivAt_smul_norm hx hd).fderiv]
    exact injective_radialCLM hx (hne ‖x‖ hxs) (hderiv ‖x‖ hxs)

end DifferentialGeometry.Analysis
