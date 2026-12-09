module

public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.ContDiffOn

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

def radialScale (H : ℝ → ℝ) (z : ℂ) : ℂ := (H ‖z‖)⁻¹ • z

theorem radialScale_apply (H : ℝ → ℝ) (z : ℂ) :
    radialScale H z = (H ‖z‖)⁻¹ • z := rfl

end DifferentialGeometry

open Set Filter
open scoped ContDiff Topology Manifold

private theorem contDiffOn_radialScale {H : ℝ → ℝ} {R : ℝ}
    (hH : ContDiffOn ℝ ∞ H (Set.Ioo 0 R))
    (hpos : ∀ r ∈ Set.Ioo 0 R, 0 < H r) :
    ContDiffOn ℝ ∞ (fun z : ℂ => (H ‖z‖)⁻¹ • z)
      {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < R} := by
  intro z hz
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ (norm_pos_iff.mp hz.1)
  have hHc : ContDiffAt ℝ ∞ H ‖z‖ := hH.contDiffAt (Ioo_mem_nhds hz.1 hz.2)
  have hv : ContDiffAt ℝ ∞ (fun w : ℂ => (H ‖w‖)⁻¹) z :=
    (hHc.comp z hn).inv (ne_of_gt (hpos ‖z‖ ⟨hz.1, hz.2⟩))
  exact (hv.smul contDiffAt_id).contDiffWithinAt

private theorem hasFDerivAt_radialScale {H : ℝ → ℝ} {z : ℂ} (hz : z ≠ 0)
    (hh : HasDerivAt H (deriv H ‖z‖) ‖z‖) (hH : H ‖z‖ ≠ 0) :
    HasFDerivAt (fun z : ℂ => (H ‖z‖)⁻¹ • z)
      ((H ‖z‖)⁻¹ • ContinuousLinearMap.id ℝ ℂ +
        ((-(deriv H ‖z‖) / H ‖z‖ ^ 2) • fderiv ℝ norm z).smulRight z) z := by
  have hn : DifferentiableAt ℝ (fun w : ℂ => ‖w‖) z :=
    (contDiffAt_norm ℝ hz : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z).differentiableAt
      (by simp)
  have hc := hh.inv hH
  exact (hc.comp_hasFDerivAt z hn.hasFDerivAt).smul (hasFDerivAt_id z)

private theorem fderiv_radialScale_injective {H : ℝ → ℝ} {z : ℂ} (hz0 : z ≠ 0)
    (hpos : 0 < H ‖z‖) (hmargin : 0 < H ‖z‖ - ‖z‖ * deriv H ‖z‖)
    (hh : HasDerivAt H (deriv H ‖z‖) ‖z‖) :
    Function.Injective (fderiv ℝ (fun z : ℂ => (H ‖z‖)⁻¹ • z) z) := by
  have hn : DifferentiableAt ℝ (fun w : ℂ => ‖w‖) z :=
    (contDiffAt_norm ℝ hz0 : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z).differentiableAt
      (by simp)
  rw [(hasFDerivAt_radialScale hz0 hh hpos.ne').fderiv]
  apply (LinearMap.ker_eq_bot).mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  have hval : (H ‖z‖)⁻¹ • v +
      ((-(deriv H ‖z‖) / H ‖z‖ ^ 2) * fderiv ℝ norm z v) • z = 0 := hv
  have hf := congrArg (fderiv ℝ norm z) hval
  rw [map_add, map_smul, map_smul, hn.fderiv_norm_self, map_zero] at hf
  have he : (H ‖z‖)⁻¹ +
      (-(deriv H ‖z‖) / H ‖z‖ ^ 2) * ‖z‖ =
      (H ‖z‖ - ‖z‖ * deriv H ‖z‖) / H ‖z‖ ^ 2 := by
    field_simp
    ring
  have hcoef : 0 < (H ‖z‖)⁻¹ +
      (-(deriv H ‖z‖) / H ‖z‖ ^ 2) * ‖z‖ := by
    rw [he]
    exact div_pos hmargin (sq_pos_of_pos hpos)
  have hzero : fderiv ℝ norm z v = 0 := by
    have hp : ((H ‖z‖)⁻¹ +
        (-(deriv H ‖z‖) / H ‖z‖ ^ 2) * ‖z‖) * fderiv ℝ norm z v = 0 := by
      simpa only [smul_eq_mul, add_mul, mul_assoc, mul_left_comm, mul_comm] using hf
    exact (mul_eq_zero.mp hp).resolve_left hcoef.ne'
  rw [hzero, mul_zero, zero_smul, add_zero] at hval
  exact (smul_eq_zero.mp hval).resolve_left (inv_ne_zero hpos.ne')

private theorem isLocalDiffeomorphAt_radialScale {H : ℝ → ℝ} {R : ℝ} {z : ℂ}
    (hH : ContDiffOn ℝ ∞ H (Set.Ioo 0 R))
    (hpos : ∀ r ∈ Set.Ioo 0 R, 0 < H r)
    (hmargin : ∀ r ∈ Set.Ioo 0 R, 0 < H r - r * deriv H r)
    (hz : 0 < ‖z‖ ∧ ‖z‖ < R) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => (H ‖z‖)⁻¹ • z) z := by
  have hU : IsOpen {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < R} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hf : ContDiffOn ℝ ∞ (fun z : ℂ => (H ‖z‖)⁻¹ • z)
      {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < R} := contDiffOn_radialScale hH hpos
  have hh : HasDerivAt H (deriv H ‖z‖) ‖z‖ :=
    (hH.contDiffAt (Ioo_mem_nhds hz.1 hz.2)).differentiableAt (by simp) |>.hasDerivAt
  have hinj := fderiv_radialScale_injective (norm_pos_iff.mp hz.1)
    (hpos ‖z‖ ⟨hz.1, hz.2⟩) (hmargin ‖z‖ ⟨hz.1, hz.2⟩) hh
  let A : ℂ ≃L[ℝ] ℂ :=
    ((fderiv ℝ (fun z : ℂ => (H ‖z‖)⁻¹ • z) z).toLinearMap.linearEquivOfInjective
      hinj rfl).toContinuousLinearEquiv
  have hdf : HasFDerivAt (fun z : ℂ => (H ‖z‖)⁻¹ • z) (A : ℂ →L[ℝ] ℂ) z :=
    (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp) |>.hasFDerivAt
  exact DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
    (fun z : ℂ => (H ‖z‖)⁻¹ • z) hf.contMDiffOn hU z hz A hdf.hasMFDerivAt

theorem isLocalDiffeomorphOn_radialScale {H : ℝ → ℝ} {R : ℝ}
    (hH : ContDiffOn ℝ ∞ H (Set.Ioo 0 R))
    (hpos : ∀ r ∈ Set.Ioo 0 R, 0 < H r)
    (hmargin : ∀ r ∈ Set.Ioo 0 R, 0 < H r - r * deriv H r) :
    IsLocalDiffeomorphOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => (H ‖z‖)⁻¹ • z)
      {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < R} := by
  rintro ⟨z, hz⟩
  exact isLocalDiffeomorphAt_radialScale hH hpos hmargin hz
