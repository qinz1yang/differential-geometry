module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
public import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis

theorem physical_clock_heat_operator
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M)
    {F : M × ℝ → ℝ} {T t0 v L : ℝ} {U : Set (M × ℝ)} {x : M}
    {V : TangentSpace I x} {dF : ℝ}
    (hU : IsOpen U) (hxU : (x, v) ∈ U)
    (hF : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 2 F U)
    (hcontact : F (x, v) = L)
    (hgrad : gradientFun g (fun y => F (y, v)) x = V)
    (htime : HasDerivAt (fun w => F (x, w)) dF v)
    (hv : 0 < v) (ht0 : T - v ^ 2 = t0) :
    gradientFun g (fun y => 2 * Real.sqrt (T - t0) * F (y, v)) x =
        (2 * v) • V ∧
      HasDerivAt (fun s => 2 * Real.sqrt (T - s) * F (x, Real.sqrt (T - s)))
        (-L / v - dF) t0 ∧
      laplacian (leviCivitaConnection g) g
          (fun y => 2 * Real.sqrt (T - t0) * F (y, v)) x =
        2 * v * laplacian (leviCivitaConnection g) g (fun y => F (y, v)) x := by
  have hsqrt0 : Real.sqrt (T - t0) = v := by
    rw [show T - t0 = v ^ 2 by linarith, Real.sqrt_sq hv.le]
  have hsliceAt : ∀ y : M, (y, v) ∈ U →
      ContMDiffAt I 𝓘(ℝ, ℝ) 2 (fun y => F (y, v)) y := by
    intro y hy
    exact (hF.contMDiffAt (hU.mem_nhds hy)).comp y
      (contMDiffAt_id.prodMk contMDiffAt_const)
  have hslice := hsliceAt x hxU
  have hpre : (fun y : M => (y, v)) ⁻¹' U ∈ 𝓝 x :=
    (hU.preimage (continuous_id.prodMk continuous_const)).mem_nhds hxU
  have hmd : ∀ᶠ y in 𝓝 x,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => F (y, v)) y := by
    filter_upwards [hpre] with y hy
    exact (hsliceAt y hy).mdifferentiableAt (by norm_num)
  have hgradMD := (gradientFun_contMDiffAt_one g hslice).mdifferentiableAt
    (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hscaled : (fun y : M => 2 * Real.sqrt (T - t0) * F (y, v)) =
      (2 * v) • (fun y : M => F (y, v)) := by
    funext y
    rw [hsqrt0]
    rfl
  have hgradient :
      gradientFun g (fun y => 2 * Real.sqrt (T - t0) * F (y, v)) x =
        (2 * v) • V := by
    rw [hscaled, gradientFun_const_smul g (2 * v) hmd.self_of_nhds, hgrad]
  have hlap :
      laplacian (leviCivitaConnection g) g
          (fun y => 2 * Real.sqrt (T - t0) * F (y, v)) x =
        2 * v * laplacian (leviCivitaConnection g) g (fun y => F (y, v)) x := by
    rw [hscaled]
    exact laplacian_smul_at (leviCivitaConnection g) g (2 * v) hmd hgradMD
  have hsqrtderiv : HasDerivAt (fun s : ℝ => Real.sqrt (T - s))
      (-1 / (2 * v)) t0 := by
    have hs : HasDerivAt (fun s : ℝ => T - s) (-1) t0 :=
      (hasDerivAt_id t0).const_sub T
    have h := hs.sqrt (by
      rw [show T - t0 = v ^ 2 by linarith]
      exact ne_of_gt (sq_pos_of_pos hv))
    simpa only [hsqrt0] using h
  have hcomp := htime.comp_of_eq t0 hsqrtderiv hsqrt0.symm
  have hproduct := (hsqrtderiv.const_mul 2).mul hcomp
  have htime' : HasDerivAt
      (fun s => 2 * Real.sqrt (T - s) * F (x, Real.sqrt (T - s)))
      (-L / v - dF) t0 := by
    apply hproduct.congr_deriv
    simp only [Function.comp_apply, hsqrt0, hcontact]
    field_simp [hv.ne']
    ring
  exact ⟨hgradient, htime', hlap⟩

end DifferentialGeometry.Analysis
