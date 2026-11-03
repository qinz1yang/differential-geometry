module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import DifferentialGeometry.Analysis.Convex.SupportFunction

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Convex

open Filter Set
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem inner_le_deriv_supportFunction_of_eventually_add_smul_mem
    {C : ℝ → Set F} {p v f : F} {tau0 h' : ℝ}
    (hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), p + s • f ∈ C (tau0 + s))
    (hfin : ∀ᶠ s in 𝓝[>] (0 : ℝ), v ∈ finiteSupportDirections (C (tau0 + s)))
    (hsupp : supportFunction (C tau0) v = inner ℝ v p)
    (hderiv : HasDerivWithinAt (fun tau : ℝ => supportFunction (C tau) v) h'
      (Set.Ici tau0) tau0) :
    inner ℝ f v ≤ h' := by
  have hmap : Tendsto (fun t : ℝ => tau0 + t) (𝓝[>] (0 : ℝ))
      (𝓝[Set.Ici tau0 \ {tau0}] tau0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hcont : Tendsto (fun t : ℝ => tau0 + t) (𝓝 (0 : ℝ)) (𝓝 (tau0 + 0)) :=
        (continuous_const.add continuous_id).tendsto 0
      simpa using hcont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : 0 < t := ht
      constructor
      · change tau0 ≤ tau0 + t
        linarith
      · change tau0 + t ≠ tau0
        intro h
        linarith
  have hslope : Tendsto (fun s : ℝ =>
      s⁻¹ * (supportFunction (C (tau0 + s)) v - supportFunction (C tau0) v))
      (𝓝[>] (0 : ℝ)) (𝓝 h') := by
    have h := (hasDerivWithinAt_iff_tendsto_slope.mp hderiv).comp hmap
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    rw [Function.comp_apply, slope_def_field]
    field_simp [ht0.ne']
    ring
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      inner ℝ f v ≤
        s⁻¹ * (supportFunction (C (tau0 + s)) v - supportFunction (C tau0) v) := by
    filter_upwards [hmem, hfin, self_mem_nhdsWithin] with s hs hfs hsI
    have hs0 : 0 < s := hsI
    have hle := supportFunction_le_of_mem hfs hs
    rw [inner_add_right, inner_smul_right] at hle
    have hmul : s * inner ℝ v f ≤
        supportFunction (C (tau0 + s)) v - inner ℝ v p := by
      linarith
    have hsym : inner ℝ f v = inner ℝ v f := real_inner_comm _ _
    rw [hsym]
    calc
      inner ℝ v f = s⁻¹ * (s * inner ℝ v f) := by
        field_simp [hs0.ne']
      _ ≤ s⁻¹ * (supportFunction (C (tau0 + s)) v - inner ℝ v p) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hs0.le)
      _ = s⁻¹ * (supportFunction (C (tau0 + s)) v - supportFunction (C tau0) v) := by
        rw [hsupp]
  exact ge_of_tendsto hslope hev

end DifferentialGeometry.Analysis.Convex

end
