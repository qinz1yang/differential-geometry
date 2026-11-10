module

public import DifferentialGeometry.Analysis.Parabolic.Energy.Caccioppoli
public import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Parabolic.Energy
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [I.Boundaryless] [T2Space M]

def exponentialTimeRescale (rate center : ℝ) (u : ℝ → M → ℝ) : ℝ → M → ℝ :=
  fun t x => Real.exp (rate * t - center) * u t x

omit [Module.Finite ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
theorem contMDiff_exponentialTimeRescale
    (rate center : ℝ) (u : ℝ → M → ℝ)
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => exponentialTimeRescale rate center u p.1 p.2) := by
  exact (Real.contDiff_exp.contMDiff.comp
    ((contMDiff_const.mul contMDiff_fst).sub contMDiff_const)).mul hu

omit [Module.Finite ℝ E] [TopologicalSpace M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] in
theorem exponentialTimeRescale_pos
    (rate center : ℝ) (u : ℝ → M → ℝ)
    (hpos : ∀ t x, 0 < u t x) (t : ℝ) (x : M) :
    0 < exponentialTimeRescale rate center u t x := by
  exact mul_pos (Real.exp_pos _) (hpos t x)

omit [Module.Finite ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
theorem deriv_exponentialTimeRescale
    (rate center : ℝ) (u : ℝ → M → ℝ)
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2)) (t : ℝ) (x : M) :
    deriv (fun s => exponentialTimeRescale rate center u s x) t =
      Real.exp (rate * t - center) *
        (deriv (fun s => u s x) t + rate * u t x) := by
  have htime : ContDiff ℝ ∞ (fun s => u s x) :=
    contMDiff_iff_contDiff.mp (hu.comp (contMDiff_id.prodMk contMDiff_const))
  have hscale : HasDerivAt (fun s : ℝ => Real.exp (rate * s - center))
      (rate * Real.exp (rate * t - center)) t := by
    simpa only [id_eq, mul_one, mul_comm] using
      (((hasDerivAt_id t).const_mul rate).sub_const center).exp
  have hproduct := hscale.mul
    ((htime.differentiable (by norm_num) t).hasDerivAt)
  have hderiv := hproduct.deriv
  have hfun : ((fun s : ℝ => Real.exp (rate * s - center)) * fun s => u s x) =
      (fun s => Real.exp (rate * s - center) * u s x) := by
    funext s
    rfl
  rw [hfun] at hderiv
  unfold exponentialTimeRescale
  calc
    deriv (fun s => Real.exp (rate * s - center) * u s x) t =
        rate * Real.exp (rate * t - center) * u t x +
          Real.exp (rate * t - center) * deriv (fun s => u s x) t := hderiv
    _ = Real.exp (rate * t - center) *
        (deriv (fun s => u s x) t + rate * u t x) := by ring

theorem laplacian_exponentialTimeRescale
    (g : SmoothRiemannianMetric I M)
    (rate center : ℝ) (u : ℝ → M → ℝ)
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2)) (t : ℝ) (x : M) :
    ΔG (I := I) g
        (smoothScalarSlice (I := I) g (exponentialTimeRescale rate center u)
          (contMDiff_exponentialTimeRescale rate center u hu) t).toContMDiffMap x =
      Real.exp (rate * t - center) *
        ΔG (I := I) g (smoothScalarSlice (I := I) g u hu t).toContMDiffMap x := by
  let ut := smoothScalarSlice (I := I) g u hu t
  let vt := smoothScalarSlice (I := I) g (exponentialTimeRescale rate center u)
    (contMDiff_exponentialTimeRescale rate center u hu) t
  unfold SmoothScalar.toContMDiffMap
  rw [← laplacian_levi_eq (I := I) g vt.smooth x,
    ← laplacian_levi_eq (I := I) g ut.smooth x]
  have hslice : vt.toFun = Real.exp (rate * t - center) • ut.toFun := by
    funext y
    rfl
  rw [hslice]
  exact laplacian_const_smul (I := I) (leviCivitaConnection (I := I) g) g
    (Real.exp (rate * t - center))
    (fun y => ut.smooth.mdifferentiable (by simp) y)
    ((gradG (I := I) g ut.toContMDiffMap).mdifferentiable x)

omit [I.Boundaryless] [T2Space M] in
theorem exponential_time_rescale_supersolution_at
    (g : SmoothRiemannianMetric I M)
    (rate center : ℝ) (hrate : 0 ≤ rate)
    (u : ℝ → M → ℝ)
    {t : ℝ} {x : M}
    (hu_space : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (u t) x)
    (hu_time : HasDerivAt (fun s => u s x)
      (deriv (fun s => u s x) t) t)
    (hpos : 0 < u t x)
    (hpde : laplacian (I := I) (leviCivitaConnection (I := I) g) g (u t) x ≤
      deriv (fun s => u s x) t) :
    laplacian (I := I) (leviCivitaConnection (I := I) g) g
        (fun y => Real.exp (rate * t - center) * u t y) x ≤
      deriv (fun s => Real.exp (rate * s - center) * u s x) t := by
  let c : ℝ := Real.exp (rate * t - center)
  have hc : 0 < c := Real.exp_pos _
  have hspace : ∀ᶠ y in 𝓝 x,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (I := I) (I' := 𝓘(ℝ, ℝ))
      (n := 2) (by norm_num)).mp hu_space).mono
      (fun y hy => hy.mdifferentiableAt (by norm_num))
  have hgrad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) g (u t) y) x :=
    (gradientFun_contMDiffAt_one (I := I) g hu_space).mdifferentiableAt
      (by norm_num)
  have hlap :
      laplacian (I := I) (leviCivitaConnection (I := I) g) g
          (fun y => c * u t y) x =
        c * laplacian (I := I) (leviCivitaConnection (I := I) g) g (u t) x := by
    have hsmul : (fun y : M => c * u t y) = c • u t := by
      funext y
      rw [Pi.smul_apply, smul_eq_mul]
    rw [hsmul]
    exact laplacian_smul_at (I := I) (leviCivitaConnection (I := I) g) g c hspace hgrad
  have hscale : HasDerivAt (fun s : ℝ => Real.exp (rate * s - center))
      (rate * c) t := by
    simpa only [c, id_eq, mul_one, mul_comm] using
      (((hasDerivAt_id t).const_mul rate).sub_const center).exp
  have hderiv :
      deriv (fun s => Real.exp (rate * s - center) * u s x) t =
        c * (deriv (fun s => u s x) t + rate * u t x) := by
    have hmul : (fun s : ℝ => Real.exp (rate * s - center) * u s x) =
        (fun s : ℝ => Real.exp (rate * s - center)) * fun s : ℝ => u s x := rfl
    rw [hmul, (hscale.mul hu_time).deriv]
    ring
  rw [hlap, hderiv]
  exact mul_le_mul_of_nonneg_left
    (hpde.trans (le_add_of_nonneg_right (mul_nonneg hrate hpos.le))) hc.le

theorem exponential_time_rescale_supersolution
    (g : SmoothRiemannianMetric I M)
    (rate center : ℝ) (hrate : 0 ≤ rate)
    (u : ℝ → M → ℝ)
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2))
    (hpos : ∀ t x, 0 < u t x)
    {t : ℝ} {x : M}
    (hpde :
      ΔG (I := I) g (smoothScalarSlice (I := I) g u hu t).toContMDiffMap x ≤
        deriv (fun s => u s x) t) :
    ΔG (I := I) g
        (smoothScalarSlice (I := I) g (exponentialTimeRescale rate center u)
          (contMDiff_exponentialTimeRescale rate center u hu) t).toContMDiffMap x ≤
      deriv (fun s => exponentialTimeRescale rate center u s x) t := by
  let c : ℝ := Real.exp (rate * t - center)
  have hu_t : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp (contMDiff_const.prodMk contMDiff_id)
  have htime_contDiff : ContDiff ℝ ∞ (fun s => u s x) :=
    contMDiff_iff_contDiff.mp
      (hu.comp (contMDiff_id.prodMk contMDiff_const))
  have hspace : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (u t) x :=
    hu_t.contMDiffAt.of_le (by norm_num)
  have htime : HasDerivAt (fun s => u s x)
      (deriv (fun s => u s x) t) t :=
    (htime_contDiff.differentiable (by norm_num) t).hasDerivAt
  have hpde_lap :
      laplacian (I := I) (leviCivitaConnection (I := I) g) g (u t) x ≤
        deriv (fun s => u s x) t := by
    have harg : (smoothScalarSlice (I := I) g u hu t).toContMDiffMap =
        (⟨u t, hu_t⟩ : C^∞⟮I, M; ℝ⟯) := by
      ext y
      rfl
    have hlap := laplacian_levi_eq (I := I) g hu_t x
    rw [LeviCivita_eq_leviCivitaConnection] at hlap
    rw [hlap, ← harg]
    exact hpde
  have hlocal :=
    exponential_time_rescale_supersolution_at (I := I) (M := M)
      g rate center hrate u hspace htime (hpos t x) hpde_lap
  have hscaled_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun y => exponentialTimeRescale rate center u t y) :=
    (contMDiff_exponentialTimeRescale rate center u hu).comp
      (contMDiff_const.prodMk contMDiff_id)
  have harg : (smoothScalarSlice (I := I) g (exponentialTimeRescale rate center u)
      (contMDiff_exponentialTimeRescale rate center u hu) t).toContMDiffMap =
      (⟨fun y => exponentialTimeRescale rate center u t y,
        hscaled_smooth⟩ : C^∞⟮I, M; ℝ⟯) := by
    ext y
    rfl
  rw [harg, ← laplacian_levi_eq (I := I) g hscaled_smooth x]
  simpa only [exponentialTimeRescale, LeviCivita_eq_leviCivitaConnection] using hlocal

end DifferentialGeometry.Analysis.Parabolic

end
