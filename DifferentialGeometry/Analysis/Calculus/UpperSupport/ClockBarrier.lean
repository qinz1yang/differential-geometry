module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.Algebra.Module.ModuleTopology

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis.Calculus.UpperSupport

theorem exists_upper_support_of_heat_inequality
    (T r C v L phi : ℝ) (m W : ℝ → ℝ)
    (hr : 0 < r) (hv : 0 < v) (hhalf : v ^ 2 ≤ r ^ 2 / 2)
    (hphi : 0 < phi) (hL : -(2 * v ^ 3 / r ^ 2) ≤ L)
    (hm : m v = 2 * v * phi * (L + r))
    (hcontact : W (T - v ^ 2) = m v)
    (hupper : ∀ᶠ w in 𝓝[>] v, m w ≤ W (T - w ^ 2))
    (hW : DifferentiableAt ℝ W (T - v ^ 2))
    (hheat : -(C / r ^ 2) * m v - (7 + r / v) * phi ≤
      deriv W (T - v ^ 2)) :
    let f : ℝ → ℝ := fun w =>
      Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w / w
    ∃ psi : ℝ → ℝ, ∃ d : ℝ,
      psi v = f v ∧ f ≤ᶠ[𝓝[>] v] psi ∧
      HasDerivAt psi d v ∧ d ≤ 0 := by
  intro f
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hcube : 2 * v ^ 3 / r ^ 2 ≤ v := by
    apply (div_le_iff₀ hr2).mpr
    have hh := mul_le_mul_of_nonneg_right hhalf hv.le
    nlinarith [hh]
  have hLv : -v ≤ L := by linarith only [hL, hcube]
  have hvr : v ≤ 3 * r / 4 := by
    apply (sq_le_sq₀ hv.le (by positivity : 0 ≤ 3 * r / 4)).mp
    nlinarith only [hhalf, hr2]
  have hLr : r / 4 ≤ L + r := by linarith only [hLv, hvr]
  have hLdiv : -1 ≤ L / v := (le_div_iff₀ hv).mpr (by linarith only [hLv])
  have hLrdiv : 8 ≤ 32 * (L + r) / r :=
    (le_div_iff₀ hr).mpr (by linarith only [hLr])
  have hnum : 7 - L / v - 32 * (L + r) / r ≤ 0 := by
    linarith only [hLdiv, hLrdiv]
  let psi : ℝ → ℝ := fun w =>
    Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * W (T - w ^ 2) / w
  let d : ℝ := Real.exp (-C * v ^ 2 / r ^ 2 - 32 * v / r) *
    ((-2 * C * v / r ^ 2 - 32 / r) * m v / v -
      2 * deriv W (T - v ^ 2) - m v / v ^ 2)
  have hinner : HasDerivAt (fun w : ℝ => -C * w ^ 2 / r ^ 2 - 32 * w / r)
      (-2 * C * v / r ^ 2 - 32 / r) v := by
    have h := ((((hasDerivAt_id v).pow 2).const_mul (-C)).div_const (r ^ 2)).sub
      (((hasDerivAt_id v).const_mul 32).div_const r)
    refine h.congr_deriv ?_
    simp only [id_eq]
    ring
  have hclock : HasDerivAt (fun w : ℝ => T - w ^ 2) (-2 * v) v := by
    have h := ((hasDerivAt_id v).pow 2).const_sub T
    refine h.congr_deriv ?_
    simp only [id_eq]
    ring
  have hcomp := hW.hasDerivAt.comp v hclock
  have hpsi : HasDerivAt psi d v := by
    change HasDerivAt
      (fun w => Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * W (T - w ^ 2) / w) d v
    have h := ((hinner.exp).mul hcomp).div (hasDerivAt_id v) hv.ne'
    refine h.congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, id_eq]
    rw [hcontact]
    dsimp only [d]
    field_simp [hv.ne', hr.ne']
    ring
  have hderiv : d ≤ 0 := by
    have hbound :
        (-2 * C * v / r ^ 2 - 32 / r) * m v / v -
            2 * deriv W (T - v ^ 2) - m v / v ^ 2 ≤
          2 * phi * (7 - L / v - 32 * (L + r) / r) := by
      calc
        _ ≤ (-2 * C * v / r ^ 2 - 32 / r) * m v / v +
            2 * ((C / r ^ 2) * m v + (7 + r / v) * phi) - m v / v ^ 2 := by
          linarith only [hheat]
        _ = _ := by
          rw [hm]
          field_simp [hv.ne', hr.ne']
          ring
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (hbound.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnum))
  refine ⟨psi, d, ?_, ?_, hpsi, hderiv⟩
  · simp only [psi, f, hcontact]
  · have hpos : ∀ᶠ w in 𝓝[>] v, 0 < w :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hv)
    filter_upwards [hupper, hpos] with w hw hwp
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le) hwp.le

end DifferentialGeometry.Analysis.Calculus.UpperSupport
