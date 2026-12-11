module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

attribute [local instance] finrank_real_complex_fact'

namespace DifferentialGeometry.Analysis.SpecialFunctions.Circle

def circleRootOf (p : ℕ) (t : Circle) : Circle := Circle.exp (Complex.arg (t : ℂ) / p)

theorem circleRootOf_pow (p : ℕ) [NeZero p] (t : Circle) : circleRootOf p t ^ p = t := by
  rw [circleRootOf, ← Circle.exp_nsmul, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne p)), Circle.exp_arg]

theorem exists_toCircle_mul_of_pow_eq {p : ℕ} [NeZero p] {v w : Circle} (h : v ^ p = w ^ p) :
    ∃ j : ZMod p, w = ZMod.toCircle j * v := by
  have hu : ((w * v⁻¹ : Circle) : ℂ) ^ p = 1 := by
    rw [← Circle.coe_pow, mul_pow, inv_pow, ← h, mul_inv_cancel, Circle.coe_one]
  obtain ⟨i, -, hi⟩ := (Complex.isPrimitiveRoot_exp p (NeZero.ne p)).eq_pow_of_pow_eq_one hu
  refine ⟨i, ?_⟩
  have hc : ZMod.toCircle (i : ZMod p) = w * v⁻¹ := by
    apply Circle.ext
    rw [ZMod.toCircle_natCast, ← hi, ← Complex.exp_nat_mul]
    congr 1
    ring
  rw [hc, inv_mul_cancel_right]

theorem contMDiffAt_circleRootOf (p : ℕ) {t : Circle} (ht : (t : ℂ) ∈ Complex.slitPlane) :
    ContMDiffAt (𝓡 1) (𝓡 1) ∞ (circleRootOf p) t := by
  have harg : ContDiffAt ℝ ∞ (fun z : ℂ => Complex.arg z / p) (t : ℂ) := by
    have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => (Complex.log z).im) (t : ℂ) :=
      Complex.imCLM.contDiff.contDiffAt.comp _ ((Complex.contDiffAt_log ht).restrict_scalars ℝ)
    have h2 : (fun z : ℂ => Complex.arg z / p) = fun z => (Complex.log z).im / p := by
      funext z
      rw [Complex.log_im]
    rw [h2]
    exact h1.div_const _
  exact contMDiff_circleExp.contMDiffAt.comp t
    (harg.contMDiffAt.comp t (contMDiff_coe_sphere (E := ℂ) (n := 1)).contMDiffAt)

def localRoot (p : ℕ) (t₀ t : Circle) : Circle :=
  circleRootOf p t₀ * circleRootOf p (t * t₀⁻¹)

theorem localRoot_pow (p : ℕ) [NeZero p] (t₀ t : Circle) : localRoot p t₀ t ^ p = t := by
  rw [localRoot, mul_pow, circleRootOf_pow, circleRootOf_pow, mul_comm t, mul_inv_cancel_left]

theorem contMDiffAt_localRoot (p : ℕ) (t₀ : Circle) :
    ContMDiffAt (𝓡 1) (𝓡 1) ∞ (localRoot p t₀) t₀ := by
  have h1 : ContMDiffAt (𝓡 1) (𝓡 1) ∞ (circleRootOf p) (t₀ * t₀⁻¹) := by
    rw [mul_inv_cancel]
    exact contMDiffAt_circleRootOf p (by simp)
  have h2 : ContMDiffAt (𝓡 1) (𝓡 1) ∞ (fun t : Circle => t * t₀⁻¹) t₀ :=
    (contMDiff_id.mul contMDiff_const).contMDiffAt
  exact contMDiffAt_const.mul (ContMDiffAt.comp (g := circleRootOf p) t₀ h1 h2)

end DifferentialGeometry.Analysis.SpecialFunctions.Circle
