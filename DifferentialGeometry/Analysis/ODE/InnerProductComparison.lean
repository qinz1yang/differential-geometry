module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

open Set

private theorem exp_bounds_of_deriv_bound_Icc
    (f f' : Real → Real) {A T t₀ t₁ : Real}
    (hT : T ∈ Icc t₀ t₁)
    (hf : ∀ s ∈ Icc t₀ t₁, HasDerivAt f (f' s) s)
    (hbound : ∀ s ∈ Icc t₀ t₁, |f' s| ≤ 2 * A * f s) :
    ∀ t ∈ Icc t₀ t₁,
      Real.exp (-(2 * A * |t - T|)) * f T ≤ f t ∧
        f t ≤ Real.exp (2 * A * |t - T|) * f T := by
  let u : Real → Real := fun s => Real.exp (-(2 * A) * s) * f s
  let v : Real → Real := fun s => Real.exp (2 * A * s) * f s
  have hu_deriv : ∀ s ∈ Icc t₀ t₁,
      HasDerivAt u (Real.exp (-(2 * A) * s) * (f' s - 2 * A * f s)) s := by
    intro s hs
    have hexp : HasDerivAt (fun y : Real => Real.exp (-(2 * A) * y))
        (Real.exp (-(2 * A) * s) * (-(2 * A))) s := by
      have hlin : HasDerivAt (fun y : Real => -(2 * A) * y) (-(2 * A)) s := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (-(2 * A))
      exact HasDerivAt.exp hlin
    have hmul := hexp.mul (hf s hs)
    have hderiv : Real.exp (-(2 * A) * s) * (-(2 * A)) * f s +
        Real.exp (-(2 * A) * s) * f' s =
        Real.exp (-(2 * A) * s) * (f' s - 2 * A * f s) := by ring
    exact hmul.congr_deriv hderiv
  have hv_deriv : ∀ s ∈ Icc t₀ t₁,
      HasDerivAt v (Real.exp (2 * A * s) * (f' s + 2 * A * f s)) s := by
    intro s hs
    have hexp : HasDerivAt (fun y : Real => Real.exp (2 * A * y))
        (Real.exp (2 * A * s) * (2 * A)) s := by
      have hlin : HasDerivAt (fun y : Real => 2 * A * y) (2 * A) s := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (2 * A)
      exact HasDerivAt.exp hlin
    have hmul := hexp.mul (hf s hs)
    have hderiv : Real.exp (2 * A * s) * (2 * A) * f s +
        Real.exp (2 * A * s) * f' s =
        Real.exp (2 * A * s) * (f' s + 2 * A * f s) := by ring
    exact hmul.congr_deriv hderiv
  have hu_anti : AntitoneOn u (Icc t₀ t₁) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t₁)
    · exact fun s hs => (hu_deriv s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (hu_deriv s (interior_subset hs)).hasDerivWithinAt
    · intro s hs
      have hmem : s ∈ Icc t₀ t₁ := interior_subset hs
      have hnon : 0 ≤ Real.exp (-(2 * A) * s) := (Real.exp_pos _).le
      have hle : f' s - 2 * A * f s ≤ 0 := by
        linarith [(abs_le.1 (hbound s hmem)).2]
      exact mul_nonpos_of_nonneg_of_nonpos hnon hle
  have hv_mono : MonotoneOn v (Icc t₀ t₁) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t₁)
    · exact fun s hs => (hv_deriv s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (hv_deriv s (interior_subset hs)).hasDerivWithinAt
    · intro s hs
      have hmem : s ∈ Icc t₀ t₁ := interior_subset hs
      have hnon : 0 ≤ Real.exp (2 * A * s) := (Real.exp_pos _).le
      have hle : 0 ≤ f' s + 2 * A * f s := by
        linarith [(abs_le.1 (hbound s hmem)).1]
      exact mul_nonneg hnon hle
  intro t ht
  have hfT : f T = f T := rfl
  rcases le_total t T with hle | hle
  · have hu : Real.exp (-(2 * A) * T) * f T ≤ Real.exp (-(2 * A) * t) * f t := by
      simpa only [u] using hu_anti ht hT hle
    have hv : Real.exp (2 * A * t) * f t ≤ Real.exp (2 * A * T) * f T := by
      simpa only [v] using hv_mono ht hT hle
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hu (Real.exp_pos (2 * A * t)).le
      have hleft : Real.exp (2 * A * t) * (Real.exp (-(2 * A) * T) * f T) =
          Real.exp (-(2 * A * |t - T|)) * f T := by
        rw [← mul_assoc, ← Real.exp_add]
        have harg : 2 * A * t + -(2 * A) * T = -(2 * A * |t - T|) := by
          rw [abs_of_nonpos (sub_nonpos.mpr hle)]
          ring
        rw [harg]
      have hright : Real.exp (2 * A * t) * (Real.exp (-(2 * A) * t) * f t) = f t := by
        rw [← mul_assoc, ← Real.exp_add]
        have harg : 2 * A * t + -(2 * A) * t = 0 := by ring
        rw [harg, Real.exp_zero, one_mul]
      simpa only [hleft, hright] using h1
    · have h2 := mul_le_mul_of_nonneg_left hv (Real.exp_pos (-(2 * A) * t)).le
      have hleft : Real.exp (-(2 * A) * t) * (Real.exp (2 * A * t) * f t) = f t := by
        rw [← mul_assoc, ← Real.exp_add]
        have harg : -(2 * A) * t + 2 * A * t = 0 := by ring
        rw [harg, Real.exp_zero, one_mul]
      have hright : Real.exp (-(2 * A) * t) * (Real.exp (2 * A * T) * f T) =
          Real.exp (2 * A * |t - T|) * f T := by
        rw [← mul_assoc, ← Real.exp_add]
        have harg : -(2 * A) * t + 2 * A * T = 2 * A * |t - T| := by
          rw [abs_of_nonpos (sub_nonpos.mpr hle)]
          ring
        rw [harg]
      simpa only [hleft, hright] using h2
  · have hu : Real.exp (-(2 * A) * t) * f t ≤ Real.exp (-(2 * A) * T) * f T := by
      simpa only [u] using hu_anti hT ht hle
    have hv : Real.exp (2 * A * T) * f T ≤ Real.exp (2 * A * t) * f t := by
      simpa only [v] using hv_mono hT ht hle
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hv (Real.exp_pos (-(2 * A) * t)).le
      have hleft : Real.exp (-(2 * A) * t) * (Real.exp (2 * A * T) * f T) =
          Real.exp (-(2 * A * |t - T|)) * f T := by
        rw [← mul_assoc, ← Real.exp_add]
        have harg : -(2 * A) * t + 2 * A * T = -(2 * A * |t - T|) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          ring
        rw [harg]
      have hright : Real.exp (-(2 * A) * t) * (Real.exp (2 * A * t) * f t) = f t := by
        rw [← mul_assoc, ← Real.exp_add]
        have harg : -(2 * A) * t + 2 * A * t = 0 := by ring
        rw [harg, Real.exp_zero, one_mul]
      simpa only [hleft, hright] using h1
    · have h2 := mul_le_mul_of_nonneg_left hu (Real.exp_pos (2 * A * t)).le
      have hleft : Real.exp (2 * A * t) * (Real.exp (-(2 * A) * t) * f t) = f t := by
        rw [← mul_assoc, ← Real.exp_add]
        have harg : 2 * A * t + -(2 * A) * t = 0 := by ring
        rw [harg, Real.exp_zero, one_mul]
      have hright : Real.exp (2 * A * t) * (Real.exp (-(2 * A) * T) * f T) =
          Real.exp (2 * A * |t - T|) * f T := by
        rw [← mul_assoc, ← Real.exp_add]
        have harg : 2 * A * t + -(2 * A) * T = 2 * A * |t - T| := by
          rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          ring
        rw [harg]
      simpa only [hleft, hright] using h2

theorem metric_equivalent_of_deriv_bound {V : Type*} [NormedAddCommGroup V]
    [NormedSpace Real V] (g : Real → V →L[Real] V →L[Real] Real) (A T : Real)
    {t₀ t₁ : Real} (hT : T ∈ Icc t₀ t₁)
    (hderiv : ∀ t ∈ Icc t₀ t₁, ∀ v : V,
      HasDerivAt (fun s : Real => g s v v) (deriv (fun s : Real => g s v v) t) t)
    (hbound : ∀ t ∈ Icc t₀ t₁, ∀ v : V,
      |deriv (fun s : Real => g s v v) t| ≤ 2 * A * g t v v) :
    ∀ t ∈ Icc t₀ t₁, ∀ v : V,
      Real.exp (-(2 * A * |t - T|)) * g T v v ≤ g t v v ∧
        g t v v ≤ Real.exp (2 * A * |t - T|) * g T v v := by
  intro t ht v
  exact exp_bounds_of_deriv_bound_Icc (fun s => g s v v)
    (fun s => deriv (fun u => g u v v) s) hT
    (fun s hs => hderiv s hs v) (fun s hs => hbound s hs v) t ht

end DifferentialGeometry.Analysis.ODE
