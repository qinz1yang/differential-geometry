module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

open Function

theorem eq_zero_of_mfderiv_eq_zero_on_vertical {Ty Tm Tx TS : Type*} [AddCommGroup Ty]
    [Module ℝ Ty] [AddCommGroup Tm] [Module ℝ Tm] [AddCommGroup Tx] [Module ℝ Tx]
    [AddCommGroup TS] [Module ℝ TS] (dι : Ty →ₗ[ℝ] Tm) (dη : Tm →ₗ[ℝ] ℝ)
    (djs : Tm →ₗ[ℝ] Tx) (dj : Tx →ₗ[ℝ] Tm) (dt : Tx →ₗ[ℝ] ℝ) (dpr : Tx →ₗ[ℝ] TS)
    (v : Tx) (hι : Injective dι) (u : Ty) (hηι : dη (dι u) = 0)
    (hjjs : ∀ a, dj (djs a) = a)
    (hprod : ∀ b, dt b = 0 → dpr b = 0 → b = 0) (hprv : dpr v = 0) (htv : dt v = 1)
    (hηv : dη (dj v) ≠ 0) (hu : dpr (djs (dι u)) = 0) : u = 0 := by
  have hb' : djs (dι u) = dt (djs (dι u)) • v := by
    have h0 := hprod (djs (dι u) - dt (djs (dι u)) • v)
      (by rw [map_sub, map_smul, htv, smul_eq_mul, mul_one, sub_self])
      (by rw [map_sub, map_smul, hprv, smul_zero, hu, sub_zero])
    exact sub_eq_zero.mp h0
  have hη0 : dη (dj (djs (dι u))) = 0 := by rw [hjjs]; exact hηι
  rw [hb', map_smul, map_smul, smul_eq_mul] at hη0
  have hdt : dt (djs (dι u)) = 0 := (mul_eq_zero.mp hη0).resolve_right hηv
  have hb0 : djs (dι u) = 0 := by rw [hb', hdt, zero_smul]
  have hιu : dι u = 0 := by rw [← hjjs (dι u), hb0, map_zero]
  exact hι (hιu.trans (map_zero dι).symm)

end DifferentialGeometry.Analysis
