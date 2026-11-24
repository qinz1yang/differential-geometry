/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.Calculus.Conformal.InnerProduct
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Separation.Hausdorff
public import DifferentialGeometry.Analysis.InnerProductSpace.Laplacian
public import DifferentialGeometry.Analysis.Complex.ConformalBoundary
public import DifferentialGeometry.Analysis.Complex.ConformalGradientHolder
public import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.TangentialRegularity
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

namespace DifferentialGeometry.Analysis

private theorem laplacian_eq_zero_of_eventually_conformalAt
    {f : ℂ → ℂ} {x : ℂ} (hf : ContDiffAt ℝ 2 f x)
    (hc : ∀ᶠ y in 𝓝 x, ConformalAt f y) :
    Laplacian.laplacian f x = 0 := by
  let p : ℂ → ℂ := fun y => fderiv ℝ f y 1
  let q : ℂ → ℂ := fun y => fderiv ℝ f y Complex.I
  have hdd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hp : DifferentiableAt ℝ p x :=
    hdd.clm_apply (differentiableAt_const (1 : ℂ))
  have hq : DifferentiableAt ℝ q x :=
    hdd.clm_apply (differentiableAt_const Complex.I)
  have hlength : (fun y => ⟪p y, p y⟫_ℝ) =ᶠ[𝓝 x]
      (fun y => ⟪q y, q y⟫_ℝ) := by
    filter_upwards [hc] with y hy
    obtain ⟨c, _, hinner⟩ := conformalAt_iff'.mp hy
    change ⟪fderiv ℝ f y 1, fderiv ℝ f y 1⟫_ℝ =
      ⟪fderiv ℝ f y Complex.I, fderiv ℝ f y Complex.I⟫_ℝ
    rw [hinner 1 1, hinner Complex.I Complex.I]
    simp
  have horth : (fun y => ⟪p y, q y⟫_ℝ) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hc] with y hy
    obtain ⟨c, _, hinner⟩ := conformalAt_iff'.mp hy
    change ⟪fderiv ℝ f y 1, fderiv ℝ f y Complex.I⟫_ℝ = 0
    rw [hinner 1 Complex.I]
    simp [Complex.inner]
  have hlengthDeriv (v : ℂ) :
      ⟪p x, fderiv ℝ p x v⟫_ℝ = ⟪q x, fderiv ℝ q x v⟫_ℝ := by
    have he := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hlength.fderiv_eq
    rw [fderiv_inner_apply ℝ hp hp, fderiv_inner_apply ℝ hq hq,
      real_inner_comm (p x) (fderiv ℝ p x v),
      real_inner_comm (q x) (fderiv ℝ q x v)] at he
    linarith
  have horthDeriv (v : ℂ) :
      ⟪p x, fderiv ℝ q x v⟫_ℝ + ⟪fderiv ℝ p x v, q x⟫_ℝ = 0 := by
    have he := congrArg (fun L : ℂ →L[ℝ] ℝ => L v) horth.fderiv_eq
    rw [fderiv_inner_apply ℝ hp hq, fderiv_const_apply] at he
    exact he
  have hcolumn (v w : ℂ) :
      fderiv ℝ (fun y => fderiv ℝ f y v) x w =
        fderiv ℝ (fderiv ℝ f) x w v := by
    rw [fderiv_clm_apply hdd (differentiableAt_const v)]
    simp
  have hmixed : fderiv ℝ p x Complex.I = fderiv ℝ q x 1 := by
    change fderiv ℝ (fun y => fderiv ℝ f y 1) x Complex.I =
      fderiv ℝ (fun y => fderiv ℝ f y Complex.I) x 1
    rw [hcolumn, hcolumn]
    exact (hf.isSymmSndFDerivAt (by norm_num)) Complex.I 1
  let L : ℂ := fderiv ℝ p x 1 + fderiv ℝ q x Complex.I
  have hpL : ⟪p x, L⟫_ℝ = 0 := by
    have hcross := horthDeriv Complex.I
    rw [hmixed, real_inner_comm (q x) (fderiv ℝ q x 1)] at hcross
    change ⟪p x, fderiv ℝ p x 1 + fderiv ℝ q x Complex.I⟫_ℝ = 0
    rw [inner_add_right]
    linarith [hlengthDeriv 1]
  have hqL : ⟪q x, L⟫_ℝ = 0 := by
    have hcross := horthDeriv 1
    rw [real_inner_comm (q x) (fderiv ℝ p x 1)] at hcross
    have hnorm := hlengthDeriv Complex.I
    rw [hmixed] at hnorm
    change ⟪q x, fderiv ℝ p x 1 + fderiv ℝ q x Complex.I⟫_ℝ = 0
    rw [inner_add_right]
    linarith
  have hsurj : Function.Surjective (fderiv ℝ f x) :=
    LinearMap.surjective_of_injective (f := (fderiv ℝ f x).toLinearMap)
      (conformalAt_iff_isConformalMap_fderiv.mp hc.self_of_nhds).injective
  obtain ⟨z, hz⟩ := hsurj L
  have hzsplit : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  have hspan : L = z.re • p x + z.im • q x := by
    calc
      L = fderiv ℝ f x z := hz.symm
      _ = fderiv ℝ f x (z.re • (1 : ℂ) + z.im • Complex.I) :=
        congrArg (fderiv ℝ f x) hzsplit
      _ = z.re • p x + z.im • q x := by
        simp only [ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, p, q]
  have hLL : ⟪L, L⟫_ℝ = 0 := by
    calc
      ⟪L, L⟫_ℝ = ⟪z.re • p x + z.im • q x, L⟫_ℝ :=
        congrArg (fun v => ⟪v, L⟫_ℝ) hspan
      _ = 0 := by simp only [inner_add_left, real_inner_smul_left, hpL, hqL,
        mul_zero, add_zero]
  have hL : L = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp hLL
  calc
    Laplacian.laplacian f x =
        fderiv ℝ (fderiv ℝ f) x 1 1 +
          fderiv ℝ (fderiv ℝ f) x Complex.I Complex.I := by
      simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    _ = L := by simp only [L, p, q, hcolumn]
    _ = 0 := hL

theorem harmonicOnNhd_of_contDiffOn_of_dense_conformalAt
    {f : ℂ → ℂ} {D Ω : Set ℂ}
    (hD : IsOpen D) (hΩ : IsOpen Ω) (hΩD : Ω ⊆ D)
    (hDense : D ⊆ closure Ω) (hf : ContDiffOn ℝ 2 f D)
    (hconf : ∀ z ∈ Ω, ConformalAt f z) :
    InnerProductSpace.HarmonicOnNhd f D := by
  have hzeroΩ (x : ℂ) (hx : x ∈ Ω) : Laplacian.laplacian f x = 0 := by
    apply laplacian_eq_zero_of_eventually_conformalAt
      ((hf x (hΩD hx)).contDiffAt (hD.mem_nhds (hΩD hx)))
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hconf y hy
  have hzeroD (x : ℂ) (hx : x ∈ D) : Laplacian.laplacian f x = 0 := by
    have hzeroWithin : Laplacian.laplacian f =ᶠ[𝓝[Ω] x] (fun _ => (0 : ℂ)) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hzeroΩ y hy
    have hlimit : Tendsto (Laplacian.laplacian f) (𝓝[Ω] x)
        (𝓝 (Laplacian.laplacian f x)) :=
      ((hf x hx).contDiffAt (hD.mem_nhds hx)).continuousAt_laplacian.mono_left
        nhdsWithin_le_nhds
    have hzeroLimit : Tendsto (Laplacian.laplacian f) (𝓝[Ω] x) (𝓝 (0 : ℂ)) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℂ => (0 : ℂ))
        (𝓝[Ω] x) (𝓝 (0 : ℂ))).congr' hzeroWithin.symm
    exact tendsto_nhds_unique' (mem_closure_iff_nhdsWithin_neBot.mp (hDense hx))
      hlimit hzeroLimit
  intro x hx
  refine ⟨(hf x hx).contDiffAt (hD.mem_nhds hx), ?_⟩
  filter_upwards [hD.mem_nhds hx] with y hy
  exact hzeroD y hy

end DifferentialGeometry.Analysis

section ConformalBoundaryRegularitySource

noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.Analysis

private theorem contDiffOn_one_and_holder_halfDisk_of_conformal_transverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : ℂ → E} (l : E →L[ℝ] ℝ) (t : E) {R β : ℝ} (hR : 0 < R) (hβ : 0 ≤ β)
    (hX : ContinuousOn X {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hXi : ContDiffOn ℝ ∞ X {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    (htrace : ∀ z : ℂ, ‖z‖ ≤ R → z.im = 0 → X z - l (X z) • t = 0)
    (hΔ : ∀ z : ℂ, ‖z‖ < R → 0 < z.im →
      ‖Laplacian.laplacian (fun w => X w - l (X w) • t) z‖ ≤
        β * ‖fderiv ℝ (fun w => X w - l (X w) • t) z‖ ^ 2)
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hB : ContDiffOn ℝ 1 B Ω) (hXs : MapsTo X {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} Ω)
    (hBs : ∀ x ∈ Ω, (B x).toBilinForm.IsSymm)
    (hBt : ∀ z ∈ {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}, 0 < B (X z) t t)
    (ho : ∀ z ∈ {z : ℂ | ‖z‖ < R ∧ 0 < z.im},
      B (X z) (fderiv ℝ X z 1) (fderiv ℝ X z Complex.I) = 0)
    (he : ∀ z ∈ {z : ℂ | ‖z‖ < R ∧ 0 < z.im},
      B (X z) (fderiv ℝ X z 1) (fderiv ℝ X z 1) =
        B (X z) (fderiv ℝ X z Complex.I) (fderiv ℝ X z Complex.I)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧
      ContDiffOn ℝ 1 X {z : ℂ | ‖z‖ ≤ ρ ∧ 0 ≤ z.im} ∧
      ∃ C : ℝ≥0, HolderOnWith C (1 / 4) (fderivWithin ℝ X
        {z : ℂ | ‖z‖ ≤ ρ ∧ 0 ≤ z.im}) {z : ℂ | ‖z‖ ≤ ρ ∧ 0 ≤ z.im} := by
  let Y := fun z => X z - l (X z) • t
  let K : Set ℂ := {z | ‖z‖ ≤ R ∧ 0 ≤ z.im}
  let S : Set ℂ := {z | ‖z‖ < R ∧ 0 < z.im}
  have hSO : IsOpen S := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have hYi : ∀ z : ℂ, ‖z‖ < R → 0 < z.im → ContDiffAt ℝ 2 Y z := by
    intro z hz hi
    have hd : ContDiffAt ℝ 2 X z :=
      ((contDiffOn_infty.mp hXi 2).contDiffAt (hSO.mem_nhds ⟨hz, hi⟩))
    exact hd.sub ((l.contDiff.contDiffAt.comp z hd).smul contDiffAt_const)
  obtain ⟨ρ, hρ, hρR, u, C, hu, hDu, hue⟩ :=
    exists_contDiff_one_extension_of_norm_laplacian_le_mul_norm_fderiv_sq hR hβ
      (hX.sub ((l.continuous.comp_continuousOn hX).smul continuousOn_const)) hYi hΔ htrace
      (α := 1 / 2) (by norm_num) (by norm_num)
  let Kρ : Set ℂ := {z | ‖z‖ ≤ ρ ∧ 0 ≤ z.im}
  let Sρ : Set ℂ := {z | ‖z‖ < ρ ∧ 0 < z.im}
  have hKD : UniqueDiffOn ℝ Kρ := (halfDisk_convex_uniqueDiffOn_closure hρ).2.1
  have hcl : closure Sρ = Kρ := (halfDisk_convex_uniqueDiffOn_closure hρ).2.2
  have hKsub : Kρ ⊆ K := fun z hz => ⟨hz.1.trans hρR.le, hz.2⟩
  have hSsub : Sρ ⊆ S := fun z hz => ⟨hz.1.trans hρR, hz.2⟩
  have hSρO : IsOpen Sρ := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have hSρC : Convex ℝ Sρ := by
    have hs : Sρ = ball (0 : ℂ) ρ ∩ {z : ℂ | 0 < z.im} := by ext z; simp [Sρ]
    rw [hs]
    exact (convex_ball (0 : ℂ) ρ).inter (convex_halfSpace_im_gt 0)
  have hKcompact : IsCompact Kρ := by
    apply (isCompact_closedBall (0 : ℂ) ρ).of_isClosed_subset
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_im))
    intro z hz
    simpa using hz.1
  change EqOn u Y Kρ at hue
  have hY : ContDiffOn ℝ 1 Y Kρ := hu.contDiffOn.congr hue.symm
  have hYH : HolderOnWith C (1 / 2) (fderivWithin ℝ Y Kρ) Kρ := by
    have hder (z : ℂ) (hz : z ∈ Kρ) : fderivWithin ℝ Y Kρ z = fderiv ℝ u z := by
      rw [fderivWithin_congr hue.symm (hue hz).symm]
      exact (hu.differentiable (by norm_num) z).fderivWithin (hKD z hz)
    intro x hx y hy
    rw [hder x hx, hder y hy]
    exact hDu x y
  have hrec := contDiffOn_one_closure_and_holderOnWith_of_conformal_transverse
    hSρC hSρO (by rwa [hcl])
    (f := fun z => l (X z)) (t := t)
    (by rw [hcl]; exact l.continuous.comp_continuousOn (hX.mono hKsub))
    (l.contDiff.comp_contDiffOn ((contDiffOn_infty.mp hXi 1).mono hSsub))
    (by rwa [hcl]) hΩ hB (by rw [hcl]; exact hXs.mono hKsub (Subset.refl _)) hBs
    (by rw [hcl]; exact fun z hz => hBt z (hKsub hz))
    (by norm_num : (0 : ℝ≥0) < 1 / 2) (by norm_num) (by rwa [hcl])
    (fun z hz => ho z (hSsub hz)) (fun z hz => he z (hSsub hz))
  rw [hcl] at hrec
  obtain ⟨_, hXC, D, hD⟩ := hrec
  refine ⟨ρ, hρ, hρR, hXC, D, ?_⟩
  norm_num at hD ⊢
  exact hD

theorem exists_contDiffOn_halfDisk_of_conformal_transverse
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {X : ℂ → E} (l : E →L[ℝ] ℝ) (t : E) {R β : ℝ} (hR : 0 < R) (hβ : 0 ≤ β)
    (hX : ContinuousOn X {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im})
    (hXi : ContDiffOn ℝ ∞ X {z : ℂ | ‖z‖ < R ∧ 0 < z.im})
    (htrace : ∀ z : ℂ, ‖z‖ ≤ R → z.im = 0 → X z - l (X z) • t = 0)
    (hΔ : ∀ z : ℂ, ‖z‖ < R → 0 < z.im →
      ‖Laplacian.laplacian (fun w => X w - l (X w) • t) z‖ ≤
        β * ‖fderiv ℝ (fun w => X w - l (X w) • t) z‖ ^ 2)
    {B : E → E →L[ℝ] E →L[ℝ] ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hB : ContDiffOn ℝ 1 B Ω) (hXs : MapsTo X {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} Ω)
    (hBp : ∀ x ∈ Ω, LinearMap.IsPosSemidef (B x).toBilinForm)
    (hBt : ∀ z ∈ {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im}, 0 < B (X z) t t)
    (hBa : ∀ x : ℝ, |x| ≤ R → ∀ v : E,
      B (X (x : ℂ)) t v = B (X (x : ℂ)) t t * l v)
    (ho : ∀ z ∈ {z : ℂ | ‖z‖ < R ∧ 0 < z.im},
      B (X z) (fderiv ℝ X z 1) (fderiv ℝ X z Complex.I) = 0)
    (he : ∀ z ∈ {z : ℂ | ‖z‖ < R ∧ 0 < z.im},
      B (X z) (fderiv ℝ X z 1) (fderiv ℝ X z 1) =
        B (X z) (fderiv ℝ X z Complex.I) (fderiv ℝ X z Complex.I))
    {F : (E × (ℂ →L[ℝ] E)) → E} (hF : ContDiffOn ℝ ∞ F (Ω ×ˢ univ))
    (hPDE : EqOn (Laplacian.laplacian X) (fun z => F (X z, fderiv ℝ X z))
      {z : ℂ | ‖z‖ < R ∧ 0 < z.im}) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧
      ContDiffOn ℝ ∞ X {z : ℂ | ‖z‖ ≤ ρ ∧ 0 ≤ z.im} := by
  obtain ⟨ρ, hρ, hρR, hXC, C, hDC⟩ :=
    contDiffOn_one_and_holder_halfDisk_of_conformal_transverse l t hR hβ hX hXi htrace hΔ
      hΩ hB hXs (fun x hx => LinearMap.BilinForm.isSymm_iff.mpr (hBp x hx).1) hBt ho he
  let K : Set ℂ := {z | ‖z‖ ≤ ρ ∧ 0 ≤ z.im}
  let S : Set ℂ := {z | ‖z‖ < ρ ∧ 0 < z.im}
  let T : Set ℂ := {z | ‖z‖ ≤ ρ / 2 ∧ 0 ≤ z.im}
  have hhalf : 0 < ρ / 2 := half_pos hρ
  have hquarter : 0 < ρ / 4 := by positivity
  have hqr : ρ / 4 < ρ / 2 := by linarith
  have hSO : IsOpen S := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have hKD : UniqueDiffOn ℝ K := (halfDisk_convex_uniqueDiffOn_closure hρ).2.1
  have hTD : UniqueDiffOn ℝ T := (halfDisk_convex_uniqueDiffOn_closure hhalf).2.1
  have hcl : closure S = K := (halfDisk_convex_uniqueDiffOn_closure hρ).2.2
  have hTK : T ⊆ K := fun z hz => ⟨hz.1.trans (by linarith), hz.2⟩
  have hKR : K ⊆ {z : ℂ | ‖z‖ ≤ R ∧ 0 ≤ z.im} :=
    fun z hz => ⟨hz.1.trans hρR.le, hz.2⟩
  have hTR := hTK.trans hKR
  let Q : E →L[ℝ] E := l.smulRight t
  let P : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - Q
  have hPQ : P + Q = ContinuousLinearMap.id ℝ E := sub_add_cancel _ _
  have hN : ∀ x : ℝ, |x| ≤ ρ / 2 → Q (fderivWithin ℝ X T (x : ℂ) Complex.I) = 0 := by
    intro x hx
    have hxT : (x : ℂ) ∈ T := by simpa [T] using hx
    have hxK := hTK hxT
    have hxi : x ∈ Ioo (-ρ) ρ := by
      have hle := abs_le.mp hx
      constructor <;> linarith
    have hseg : ∀ r ∈ Ioo (-ρ) ρ, (r : ℂ) ∈ closure S := by
      intro r hr
      rw [hcl]
      change ‖(r : ℂ)‖ ≤ ρ ∧ 0 ≤ (r : ℂ).im
      have har : |r| ≤ ρ := abs_le.mpr ⟨hr.1.le, hr.2.le⟩
      simpa using har
    have hscalar := fderivWithin_normal_eq_zero_of_conformal_interior hSO
      (by rwa [hcl]) (by rwa [hcl]) hxi hseg
      (l := l) (t := t) (fun r hr => htrace (r : ℂ)
        (by have hrK := hseg r hr; rw [hcl] at hrK; exact (hKR hrK).1) (by simp))
      (hB.continuousOn.mono (by
        rintro y ⟨z, hz, rfl⟩
        rw [hcl] at hz
        exact hXs (hKR hz)))
      (hBp _ (hXs (hKR hxK))) (hBt _ (hKR hxK)).ne'
      (hBa x ((hx.trans (by linarith : ρ / 2 ≤ ρ)).trans hρR.le))
      (fun z hz => ho z ⟨hz.1.trans hρR, hz.2⟩)
      (fun z hz => he z ⟨hz.1.trans hρR, hz.2⟩)
    rw [hcl] at hscalar
    have hL : fderivWithin ℝ (fun z => l (X z)) K (x : ℂ) =
        l.comp (fderivWithin ℝ X K (x : ℂ)) :=
      (l.hasFDerivAt.comp_hasFDerivWithinAt _
        ((hXC _ hxK).differentiableWithinAt (by norm_num)).hasFDerivWithinAt).fderivWithin
        (hKD _ hxK)
    rw [hL] at hscalar
    change l (fderivWithin ℝ X K (x : ℂ) Complex.I) = 0 at hscalar
    rw [fderivWithin_subset hTK (hTD _ hxT)
      ((hXC _ hxK).differentiableWithinAt (by norm_num))]
    change l (fderivWithin ℝ X K (x : ℂ) Complex.I) • t = 0
    rw [hscalar, zero_smul]
  have hDT : HolderOnWith C (1 / 4) (iteratedFDerivWithin ℝ 1 X T) T := by
    have hD (z : ℂ) (hz : z ∈ T) : fderivWithin ℝ X T z = fderivWithin ℝ X K z :=
      fderivWithin_subset hTK (hTD z hz) ((hXC z (hTK hz)).differentiableWithinAt (by norm_num))
    intro x hx y hy
    simpa only [edist_dist, dist_iteratedFDerivWithin_one X X (hTD x hx) (hTD y hy), hD x hx, hD y hy]
      using hDC x (hTK hx) y (hTK hy)
  let U : Set (ℂ × E × (ℂ →L[ℝ] E)) := univ ×ˢ (Ω ×ˢ univ)
  have hU : IsOpen U := isOpen_univ.prod (hΩ.prod isOpen_univ)
  have hFU : ContDiffOn ℝ ∞ (fun p : ℂ × E × (ℂ →L[ℝ] E) => F p.2) U :=
    hF.comp contDiffOn_snd (fun p hp => hp.2)
  have hTI : {z : ℂ | ‖z‖ < ρ / 2 ∧ 0 < z.im} ⊆
      {z : ℂ | ‖z‖ < R ∧ 0 < z.im} :=
    fun z hz => ⟨hz.1.trans (by linarith), hz.2⟩
  obtain ⟨hnew, _⟩ := contDiffOn_halfDisk_of_semilinear_mixed_boundary P Q hPQ hquarter hqr
    (hXC.mono hTK) (hXi.mono hTI) (by norm_num : (0 : ℝ≥0) < 1 / 4) (by norm_num) hDT
    hU (fun z hz => ⟨mem_univ _, hXs (hTR hz), mem_univ _⟩) hFU (hPDE.mono hTI)
    (fun x hx => by
      change X (x : ℂ) - l (X (x : ℂ)) • t = 0
      exact htrace (x : ℂ) (by simpa using hx.trans (by linarith : ρ / 2 ≤ R)) (by simp)) hN
  exact ⟨ρ / 4, hquarter, by linarith, hnew⟩

end DifferentialGeometry.Analysis
end
end ConformalBoundaryRegularitySource

section HarmonicConformalOrientationSource

open Set Filter InnerProductSpace Complex
open scoped Topology ContDiff RealInnerProductSpace

namespace DifferentialGeometry.Analysis

private theorem complex_partial_re_im_identities {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    let α : ℂ := (fderiv ℝ (reCLM ∘ f) z 1 : ℂ) -
      I * (fderiv ℝ (reCLM ∘ f) z I : ℂ)
    let β : ℂ := (fderiv ℝ (imCLM ∘ f) z 1 : ℂ) -
      I * (fderiv ℝ (imCLM ∘ f) z I : ℂ)
    α + I * β = fderiv ℝ f z 1 - I * fderiv ℝ f z I ∧
      α - I * β = conjCLE (fderiv ℝ f z 1 + I * fderiv ℝ f z I) := by
  have hRe : fderiv ℝ (reCLM ∘ f) z = reCLM.comp (fderiv ℝ f z) :=
    (reCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  have hIm : fderiv ℝ (imCLM ∘ f) z = imCLM.comp (fderiv ℝ f z) :=
    (imCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  dsimp only
  simp only [hRe, hIm, ContinuousLinearMap.comp_apply, reCLM_apply, imCLM_apply]
  constructor <;> apply Complex.ext <;> simp <;> ring

private theorem conformal_partial_product_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : ConformalAt f z) :
    (fderiv ℝ f z 1 - I * fderiv ℝ f z I) *
      conjCLE (fderiv ℝ f z 1 + I * fderiv ℝ f z I) = 0 := by
  obtain ⟨c, _, hc⟩ := conformalAt_iff'.mp hf
  have h11 : ‖fderiv ℝ f z 1‖ ^ 2 = c := by
    simpa only [real_inner_self_eq_norm_sq, norm_one, one_pow, mul_one] using hc (1 : ℂ) 1
  have hII : ‖fderiv ℝ f z I‖ ^ 2 = c := by
    simpa only [real_inner_self_eq_norm_sq, norm_I, one_pow, mul_one] using hc I I
  have h1I := hc 1 I
  simp [real_inner_eq_re_inner ℂ, RCLike.inner_apply] at h1I
  rw [Complex.sq_norm, Complex.normSq_apply] at h11 hII
  apply Complex.ext <;> simp <;> nlinarith [h11, hII, h1I]

theorem analyticOnNhd_or_conj_of_harmonicOnNhd_of_eventually_conformalAt
    {f : ℂ → ℂ} {D : Set ℂ} {x : ℂ}
    (hD : IsOpen D) (hconn : IsPreconnected D)
    (hf : InnerProductSpace.HarmonicOnNhd f D) (hx : x ∈ D)
    (hconf : ∀ᶠ z in 𝓝 x, ConformalAt f z) :
    AnalyticOnNhd ℂ f D ∨
      AnalyticOnNhd ℂ (fun z => Complex.conjCLE (f z)) D := by
  let α : ℂ → ℂ := fun z => (fderiv ℝ (reCLM ∘ f) z 1 : ℂ) -
    I * (fderiv ℝ (reCLM ∘ f) z I : ℂ)
  let β : ℂ → ℂ := fun z => (fderiv ℝ (imCLM ∘ f) z 1 : ℂ) -
    I * (fderiv ℝ (imCLM ∘ f) z I : ℂ)
  let A : ℂ → ℂ := fun z => α z + I * β z
  let B : ℂ → ℂ := fun z => α z - I * β z
  have hα : AnalyticOnNhd ℂ α D := by
    intro z hz
    exact HarmonicAt.analyticAt_complex_partial ((hf.comp_CLM reCLM) z hz)
  have hβ : AnalyticOnNhd ℂ β D := by
    intro z hz
    exact HarmonicAt.analyticAt_complex_partial ((hf.comp_CLM imCLM) z hz)
  have hA : AnalyticOnNhd ℂ A D := fun z hz =>
    (hα z hz).add (analyticAt_const.mul (hβ z hz))
  have hB : AnalyticOnNhd ℂ B D := fun z hz =>
    (hα z hz).sub (analyticAt_const.mul (hβ z hz))
  have hcols (z : ℂ) (hz : z ∈ D) :
      A z = fderiv ℝ f z 1 - I * fderiv ℝ f z I ∧
        B z = conjCLE (fderiv ℝ f z 1 + I * fderiv ℝ f z I) :=
    complex_partial_re_im_identities ((hf z hz).1.differentiableAt two_ne_zero)
  have hnear : (fun z => A z * B z) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hconf, hD.mem_nhds hx] with z hcz hz
    change A z * B z = 0
    rw [(hcols z hz).1, (hcols z hz).2]
    exact conformal_partial_product_zero hcz
  have hprod : ∀ z ∈ D, A z * B z = 0 := by
    have hzero := (hA.mul hB).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      hconn hx hnear
    intro z hz
    exact hzero hz
  rcases hA.eq_zero_or_eq_zero_of_mul_eq_zero hB hprod hconn with hAz | hBz
  · right
    apply DifferentiableOn.analyticOnNhd _ hD
    intro z hz
    have hdf : DifferentiableAt ℝ f z := (hf z hz).1.differentiableAt two_ne_zero
    refine (differentiableAt_complex_iff_differentiableAt_real.mpr
      ⟨conjCLE.differentiableAt.comp z hdf, ?_⟩).differentiableWithinAt
    have hdconj : fderiv ℝ (fun w => conjCLE (f w)) z =
        (conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z) :=
      (conjCLE.hasFDerivAt.comp z hdf.hasFDerivAt).fderiv
    change fderiv ℝ (fun w => conjCLE (f w)) z I =
      I • fderiv ℝ (fun w => conjCLE (f w)) z 1
    rw [hdconj]
    change conjCLE (fderiv ℝ f z I) = I * conjCLE (fderiv ℝ f z 1)
    have hzero : fderiv ℝ f z 1 - I * fderiv ℝ f z I = 0 :=
      (hcols z hz).1.symm.trans (hAz z hz)
    have hre := congrArg Complex.re hzero
    have him := congrArg Complex.im hzero
    apply Complex.ext <;> simp at hre him ⊢ <;> linarith
  · left
    apply DifferentiableOn.analyticOnNhd _ hD
    intro z hz
    have hdf : DifferentiableAt ℝ f z := (hf z hz).1.differentiableAt two_ne_zero
    refine (differentiableAt_complex_iff_differentiableAt_real.mpr
      ⟨hdf, ?_⟩).differentiableWithinAt
    have hzero : conjCLE (fderiv ℝ f z 1 + I * fderiv ℝ f z I) = 0 :=
      (hcols z hz).2.symm.trans (hBz z hz)
    have hsum : fderiv ℝ f z 1 + I * fderiv ℝ f z I = 0 :=
      conjCLE.injective (hzero.trans (map_zero conjCLE).symm)
    have hre := congrArg Complex.re hsum
    have him := congrArg Complex.im hsum
    change fderiv ℝ f z I = I * fderiv ℝ f z 1
    apply Complex.ext <;> simp at hre him ⊢ <;> linarith

end DifferentialGeometry.Analysis
end HarmonicConformalOrientationSource
