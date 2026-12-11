module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Function.Jacobian
public import DifferentialGeometry.Analysis.Calculus.ContDiff.Support
public import DifferentialGeometry.Analysis.Integration.Integral.LocalIntegrationByParts

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

def planarScalarOperator (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ)
    (beta : ℂ → Fin 2 → ℝ) (c w : ℂ → ℝ) (x : ℂ) : ℝ :=
  (∑ i : Fin 2, ∑ j : Fin 2, A x i j * fderiv ℝ (fderiv ℝ w) x
    ((![1, Complex.I] : Fin 2 → ℂ) i) ((![1, Complex.I] : Fin 2 → ℂ) j)) +
  (∑ i : Fin 2, beta x i * fderiv ℝ w x ((![1, Complex.I] : Fin 2 → ℂ) i)) +
  c x * w x

def planarCoordinateDrift (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ)
    (beta : ℂ → Fin 2 → ℝ) (e : ℂ → ℂ) (x : ℂ) : ℂ :=
  (∑ i : Fin 2, ∑ j : Fin 2, A x i j • fderiv ℝ (fderiv ℝ e) x
    ((![1, Complex.I] : Fin 2 → ℂ) i) ((![1, Complex.I] : Fin 2 → ℂ) j)) +
  ∑ i : Fin 2, beta x i • fderiv ℝ e x ((![1, Complex.I] : Fin 2 → ℂ) i)

private theorem second_derivative_comp_apply
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} {e : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f (e x)) (he : ContDiffAt ℝ 2 e x) (u v : E) :
    fderiv ℝ (fderiv ℝ (fun z => f (e z))) x u v =
      fderiv ℝ (fderiv ℝ f) (e x) (fderiv ℝ e x u) (fderiv ℝ e x v) +
      fderiv ℝ f (e x) (fderiv ℝ (fderiv ℝ e) x u v) := by
  have hfd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hed := he.differentiableAt (by norm_num)
  have hedd := (he.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hnear : fderiv ℝ (fun z => f (e z)) =ᶠ[𝓝 x]
      fun z => (fderiv ℝ f (e z)).comp (fderiv ℝ e z) := by
    filter_upwards [he.eventually (by norm_num),
      he.continuousAt (hf.eventually (by norm_num))] with z hez hfz
    change ContDiffAt ℝ 2 f (e z) at hfz
    exact fderiv_fun_comp z (hfz.differentiableAt (by norm_num))
      (hez.differentiableAt (by norm_num))
  have hsecond := ((hfd.hasFDerivAt.comp x hed.hasFDerivAt).clm_comp
    hedd.hasFDerivAt).fderiv
  simp only [Function.comp_def] at hsecond
  rw [hnear.fderiv_eq, hsecond]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply]
  exact add_comm _ _

theorem planarScalarOperator_comp
    (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (beta : ℂ → Fin 2 → ℝ) (c : ℂ → ℝ)
    {v : ℂ → ℝ} {e : ℂ → ℂ} {x : ℂ}
    (hv : ContDiffAt ℝ 2 v (e x)) (he : ContDiffAt ℝ 2 e x) :
    planarScalarOperator A beta c (fun z => v (e z)) x =
      (∑ i : Fin 2, ∑ j : Fin 2, A x i j * fderiv ℝ (fderiv ℝ v) (e x)
        (fderiv ℝ e x ((![1, Complex.I] : Fin 2 → ℂ) i))
        (fderiv ℝ e x ((![1, Complex.I] : Fin 2 → ℂ) j))) +
      fderiv ℝ v (e x) (planarCoordinateDrift A beta e x) + c x * v (e x) := by
  have hfirst := fderiv_fun_comp x (hv.differentiableAt (by norm_num))
    (he.differentiableAt (by norm_num))
  simp only [planarScalarOperator, second_derivative_comp_apply hv he, hfirst,
    ContinuousLinearMap.comp_apply, planarCoordinateDrift, map_add, map_sum, map_smul,
    smul_eq_mul, mul_add, Finset.sum_add_distrib]
  ring

theorem planarScalarOperator_pushforward
    (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (beta : ℂ → Fin 2 → ℝ) (c : ℂ → ℝ)
    {w : ℂ → ℝ} (e : OpenPartialHomeomorph ℂ ℂ)
    (hw : ContDiffOn ℝ 2 w e.source) (he : ContDiffOn ℝ 2 e e.source)
    (hei : ContDiffOn ℝ 2 e.symm e.target) {y : ℂ} (hy : y ∈ e.target) :
    let x := e.symm y
    let v : ℂ → ℝ := fun z => w (e.symm z)
    planarScalarOperator A beta c w x =
      (∑ i : Fin 2, ∑ j : Fin 2, A x i j * fderiv ℝ (fderiv ℝ v) y
        (fderiv ℝ e x ((![1, Complex.I] : Fin 2 → ℂ) i))
        (fderiv ℝ e x ((![1, Complex.I] : Fin 2 → ℂ) j))) +
      fderiv ℝ v y (planarCoordinateDrift A beta e x) + c x * v y := by
  intro x v
  have hx : x ∈ e.source := e.map_target hy
  have hex : e x = y := e.right_inv hy
  have hv : ContDiffOn ℝ 2 v e.target := hw.comp hei (fun z hz => e.map_target hz)
  have hnear : (fun z => v (e z)) =ᶠ[𝓝 x] w := by
    filter_upwards [e.open_source.mem_nhds hx] with z hz
    exact congrArg w (e.left_inv hz)
  have hvalue : v (e x) = w x := hnear.eq_of_nhds
  have hoperator : planarScalarOperator A beta c (fun z => v (e z)) x =
      planarScalarOperator A beta c w x := by
    simp only [planarScalarOperator, hnear.fderiv_eq, hnear.fderiv.fderiv_eq, hvalue]
  rw [← hoperator, planarScalarOperator_comp A beta c
    (hv.contDiffAt (e.open_target.mem_nhds (e.map_source hx)))
    (he.contDiffAt (e.open_source.mem_nhds hx)), hex]

theorem planarCoordinateChange_map_zero_set (w : ℂ → ℝ) (e : OpenPartialHomeomorph ℂ ℂ) :
    (∀ x ∈ e.source, w (e.symm (e x)) = w x) ∧
      e.target ∩ (fun y => w (e.symm y)) ⁻¹' ({0} : Set ℝ) =
        e '' (e.source ∩ w ⁻¹' ({0} : Set ℝ)) := by
  refine ⟨fun x hx => congrArg w (e.left_inv hx), ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hw⟩
    exact ⟨e.symm y, ⟨e.map_target hy, hw⟩, e.right_inv hy⟩
  · rintro ⟨x, ⟨hx, hw⟩, rfl⟩
    exact ⟨e.map_source hx, by simpa only [mem_preimage, e.left_inv hx] using hw⟩

theorem planarScalarOperator_eq_zero_in_isothermal_coordinates
    (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (beta : ℂ → Fin 2 → ℝ) (c w : ℂ → ℝ)
    (e : OpenPartialHomeomorph ℂ ℂ) (lam : ℂ → ℝ)
    (hw : ContDiffOn ℝ 2 w e.source) (he : ContDiffOn ℝ 2 e e.source)
    (hei : ContDiffOn ℝ 2 e.symm e.target)
    (hlam : ∀ x ∈ e.source, 0 < lam x)
    (hprincipal : ∀ x ∈ e.source, ∀ H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ,
      (∑ i : Fin 2, ∑ j : Fin 2, A x i j *
        H (fderiv ℝ e x ((![1, Complex.I] : Fin 2 → ℂ) i))
          (fderiv ℝ e x ((![1, Complex.I] : Fin 2 → ℂ) j))) =
        lam x * (H 1 1 + H Complex.I Complex.I))
    (hpde : ∀ x ∈ e.source, planarScalarOperator A beta c w x = 0) :
    let v : ℂ → ℝ := fun y => w (e.symm y)
    let drift : ℂ → ℂ := fun y => (lam (e.symm y))⁻¹ •
      planarCoordinateDrift A beta e (e.symm y)
    let potential : ℂ → ℝ := fun y => c (e.symm y) / lam (e.symm y)
    ContDiffOn ℝ 2 v e.target ∧
      (∀ y ∈ e.target,
        Laplacian.laplacian v y + fderiv ℝ v y (drift y) + potential y * v y = 0) ∧
      (∀ x ∈ e.source, v (e x) = w x) ∧
      e.target ∩ v ⁻¹' ({0} : Set ℝ) = e '' (e.source ∩ w ⁻¹' ({0} : Set ℝ)) := by
  intro v drift potential
  have hv : ContDiffOn ℝ 2 v e.target := hw.comp hei (fun z hz => e.map_target hz)
  refine ⟨hv, ?_, planarCoordinateChange_map_zero_set w e⟩
  intro y hy
  have hx := e.map_target hy
  have hpush := planarScalarOperator_pushforward A beta c e hw he hei hy
  change planarScalarOperator A beta c w (e.symm y) = _ at hpush
  rw [hpde _ hx, hprincipal _ hx] at hpush
  have hlap : Laplacian.laplacian v y =
      fderiv ℝ (fderiv ℝ v) y 1 1 +
        fderiv ℝ (fderiv ℝ v) y Complex.I Complex.I := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hlap]
  change _ + fderiv ℝ v y ((lam (e.symm y))⁻¹ •
    planarCoordinateDrift A beta e (e.symm y)) +
      (c (e.symm y) / lam (e.symm y)) * v y = 0
  rw [map_smul, smul_eq_mul]
  have hn : lam (e.symm y) ≠ 0 := (hlam _ hx).ne'
  apply (mul_left_cancel₀ hn)
  rw [mul_zero]
  calc
    _ = lam (e.symm y) *
        (fderiv ℝ (fderiv ℝ v) y 1 1 +
          fderiv ℝ (fderiv ℝ v) y Complex.I Complex.I) +
        fderiv ℝ v y (planarCoordinateDrift A beta e (e.symm y)) +
        c (e.symm y) * v y := by field_simp [hn]
    _ = 0 := hpush.symm

theorem contDiffOn_planarCoordinateDrift
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {A : ℂ → Matrix (Fin 2) (Fin 2) ℝ}
    {beta : ℂ → Fin 2 → ℝ} {e : ℂ → ℂ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) Ω)
    (hbeta : ∀ i, ContDiffOn ℝ ∞ (fun x => beta x i) Ω)
    (he : ContDiffOn ℝ ∞ e Ω) :
    ContDiffOn ℝ ∞ (planarCoordinateDrift A beta e) Ω := by
  have hd := he.fderiv_of_isOpen (m := ∞) hΩ (by simp)
  have hdd := hd.fderiv_of_isOpen (m := ∞) hΩ (by simp)
  apply ContDiffOn.add
  · apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    exact (hA i j).smul ((hdd.clm_apply
      (contDiffOn_const (c := (![1, Complex.I] : Fin 2 → ℂ) i))).clm_apply
        (contDiffOn_const (c := (![1, Complex.I] : Fin 2 → ℂ) j)))
  · apply ContDiffOn.sum
    intro i _
    exact (hbeta i).smul (hd.clm_apply
      (contDiffOn_const (c := (![1, Complex.I] : Fin 2 → ℂ) i)))

end DifferentialGeometry.Analysis

section WeakCoordinateChangeSource

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

private theorem exists_compact_contDiff_test_pullback
    (e : OpenPartialHomeomorph ℂ ℂ)
    (he : ContDiffOn ℝ 1 e e.source)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ e.target) :
    ∃ ψ : ℂ → ℝ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ e.source ∧ EqOn ψ (fun x => φ (e x)) e.source := by
  classical
  let ψ : ℂ → ℝ := e.source.indicator (fun x => φ (e x))
  let K : Set ℂ := e.symm '' tsupport φ
  have hK : IsCompact K := hφc.image_of_continuousOn (e.continuousOn_symm.mono hφs)
  have hKs : K ⊆ e.source := by
    rintro x ⟨y, hy, rfl⟩
    exact e.map_target (hφs hy)
  have hsupp : Function.support ψ ⊆ K := by
    intro x hx
    change ψ x ≠ 0 at hx
    have hxs : x ∈ e.source := by
      by_contra hh
      exact hx (by simp [ψ, hh])
    have hvalue : φ (e x) ≠ 0 := by simpa only [ψ, indicator_of_mem hxs] using hx
    exact ⟨e x, subset_tsupport φ hvalue, e.left_inv hxs⟩
  have hts : tsupport ψ ⊆ K := closure_minimal hsupp hK.isClosed
  have heq : EqOn ψ (fun x => φ (e x)) e.source := by
    intro x hx
    exact indicator_of_mem hx _
  have hψ : ContDiffOn ℝ 1 ψ e.source :=
    (hφ.comp_contDiffOn he).congr heq
  exact ⟨ψ, hψ.contDiff_of_tsupport_subset e.open_source (hts.trans hKs),
    hK.of_isClosed_subset (isClosed_tsupport ψ) hts, hts.trans hKs, heq⟩

theorem planar_weak_divergence_pushforward
    (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (d : ℂ → Fin 2 → ℝ) (c w : ℂ → ℝ)
    (e : OpenPartialHomeomorph ℂ ℂ)
    (hw : ContDiffOn ℝ 1 w e.source)
    (he : ContDiffOn ℝ 1 e e.source)
    (hei : ContDiffOn ℝ 1 e.symm e.target)
    (hdet : ∀ x ∈ e.source, 0 < (fderiv ℝ e x).det)
    (hprincipal : ∀ x ∈ e.source, ∀ H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ,
      (∑ i : Fin 2, ∑ j : Fin 2, A x i j *
        H (fderiv ℝ e x ((![1, Complex.I] : Fin 2 → ℂ) i))
          (fderiv ℝ e x ((![1, Complex.I] : Fin 2 → ℂ) j))) =
        (fderiv ℝ e x).det * (H 1 1 + H Complex.I Complex.I))
    (hweak : ∀ ψ : ℂ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ e.source →
      (∫ x in e.source, ∑ i : Fin 2, ∑ j : Fin 2, A x i j *
        fderiv ℝ w x ((![1, Complex.I] : Fin 2 → ℂ) j) *
        fderiv ℝ ψ x ((![1, Complex.I] : Fin 2 → ℂ) i)) =
      ∫ x in e.source, ((∑ j : Fin 2, d x j *
        fderiv ℝ w x ((![1, Complex.I] : Fin 2 → ℂ) j)) + c x * w x) * ψ x) :
    let v : ℂ → ℝ := fun y => w (e.symm y)
    let b : ℂ → ℂ := fun y => ((fderiv ℝ e (e.symm y)).det)⁻¹ •
      (∑ j : Fin 2, d (e.symm y) j •
        fderiv ℝ e (e.symm y) ((![1, Complex.I] : Fin 2 → ℂ) j))
    let q : ℂ → ℝ := fun y => c (e.symm y) / (fderiv ℝ e (e.symm y)).det
    ContDiffOn ℝ 1 v e.target ∧
      (∀ x ∈ e.source, v (e x) = w x) ∧
      ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ e.target →
        (∫ y in e.target, fderiv ℝ v y 1 * fderiv ℝ φ y 1 +
          fderiv ℝ v y Complex.I * fderiv ℝ φ y Complex.I) =
        ∫ y in e.target, (fderiv ℝ v y (b y) + q y * v y) * φ y := by
  intro v b q
  have hv : ContDiffOn ℝ 1 v e.target :=
    hw.comp hei (fun y hy => e.map_target hy)
  have hvw : ∀ x ∈ e.source, v (e x) = w x := by
    intro x hx
    exact congrArg w (e.left_inv hx)
  refine ⟨hv, hvw, ?_⟩
  intro φ hφ hφc hφs
  obtain ⟨ψ, hψ, hψc, hψs, hψeq⟩ :=
    exists_compact_contDiff_test_pullback e he hφ hφc hφs
  have hderiv (x : ℂ) (hx : x ∈ e.source) :
      fderiv ℝ w x = (fderiv ℝ v (e x)).comp (fderiv ℝ e x) := by
    have heq : w =ᶠ[𝓝 x] fun z => v (e z) := by
      filter_upwards [e.open_source.mem_nhds hx] with z hz
      exact (hvw z hz).symm
    rw [heq.fderiv_eq]
    exact fderiv_fun_comp x
      ((hv.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt one_ne_zero)
      ((he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt one_ne_zero)
  have htest (x : ℂ) (hx : x ∈ e.source) :
      fderiv ℝ ψ x = (fderiv ℝ φ (e x)).comp (fderiv ℝ e x) := by
    have heq : ψ =ᶠ[𝓝 x] fun z => φ (e z) := by
      filter_upwards [e.open_source.mem_nhds hx] with z hz
      exact hψeq hz
    rw [heq.fderiv_eq]
    exact fderiv_fun_comp x (hφ.differentiable one_ne_zero (e x))
      ((he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt one_ne_zero)
  have hleft (x : ℂ) (hx : x ∈ e.source) :
      (∑ i : Fin 2, ∑ j : Fin 2, A x i j *
        fderiv ℝ w x ((![1, Complex.I] : Fin 2 → ℂ) j) *
        fderiv ℝ ψ x ((![1, Complex.I] : Fin 2 → ℂ) i)) =
      (fderiv ℝ e x).det *
        (fderiv ℝ v (e x) 1 * fderiv ℝ φ (e x) 1 +
          fderiv ℝ v (e x) Complex.I * fderiv ℝ φ (e x) Complex.I) := by
    have hp := hprincipal x hx
      ((fderiv ℝ φ (e x)).smulRight (fderiv ℝ v (e x)))
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul] at hp
    rw [hderiv x hx, htest x hx]
    simp only [ContinuousLinearMap.comp_apply]
    simp only [Fin.sum_univ_two] at hp ⊢
    convert hp using 1 <;> ring
  have hright (x : ℂ) (hx : x ∈ e.source) :
      ((∑ j : Fin 2, d x j * fderiv ℝ w x ((![1, Complex.I] : Fin 2 → ℂ) j)) +
        c x * w x) * ψ x =
      (fderiv ℝ e x).det *
        ((fderiv ℝ v (e x) (b (e x)) + q (e x) * v (e x)) * φ (e x)) := by
    rw [hψeq hx, ← hvw x hx, hderiv x hx]
    simp only [b, q, e.left_inv hx, map_smul, map_sum,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
    field_simp [(hdet x hx).ne']
  have hederiv : ∀ x ∈ e.source, HasFDerivAt e (fderiv ℝ e x) x := by
    intro x hx
    exact ((he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hsource := hweak ψ hψ hψc hψs
  rw [integral_target_eq_integral_abs_det_fderiv_smul volume hederiv,
    integral_target_eq_integral_abs_det_fderiv_smul volume hederiv]
  calc
    _ = ∫ x in e.source, ∑ i : Fin 2, ∑ j : Fin 2, A x i j *
        fderiv ℝ w x ((![1, Complex.I] : Fin 2 → ℂ) j) *
        fderiv ℝ ψ x ((![1, Complex.I] : Fin 2 → ℂ) i) := by
      apply setIntegral_congr_fun e.open_source.measurableSet
      intro x hx
      simpa only [abs_of_pos (hdet x hx), smul_eq_mul] using (hleft x hx).symm
    _ = _ := hsource
    _ = _ := by
      apply setIntegral_congr_fun e.open_source.measurableSet
      intro x hx
      simpa only [abs_of_pos (hdet x hx), smul_eq_mul] using hright x hx

end DifferentialGeometry.Analysis

end
end WeakCoordinateChangeSource

section WeakEquationSource

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

private theorem planar_flux_divergence
    (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ) {w : ℂ → ℝ} {x : ℂ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x)
    (hw : ContDiffAt ℝ 2 w x) :
    (∑ i : Fin 2, fderiv ℝ (fun y => ∑ j : Fin 2,
      A y i j * fderiv ℝ w y ((![1, Complex.I] : Fin 2 → ℂ) j)) x
        ((![1, Complex.I] : Fin 2 → ℂ) i)) =
      (∑ i : Fin 2, ∑ j : Fin 2, A x i j * fderiv ℝ (fderiv ℝ w) x
        ((![1, Complex.I] : Fin 2 → ℂ) i) ((![1, Complex.I] : Fin 2 → ℂ) j)) +
      ∑ j : Fin 2, (∑ i : Fin 2, fderiv ℝ (fun y => A y i j) x
        ((![1, Complex.I] : Fin 2 → ℂ) i)) *
          fderiv ℝ w x ((![1, Complex.I] : Fin 2 → ℂ) j) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ w) x :=
    (hw.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hG (j : Fin 2) : DifferentiableAt ℝ
      (fun y => fderiv ℝ w y ((![1, Complex.I] : Fin 2 → ℂ) j)) x :=
    hD.clm_apply (differentiableAt_const _)
  have hflux (i : Fin 2) :
      fderiv ℝ (fun y => ∑ j : Fin 2,
        A y i j * fderiv ℝ w y ((![1, Complex.I] : Fin 2 → ℂ) j)) x
          ((![1, Complex.I] : Fin 2 → ℂ) i) =
        ∑ j : Fin 2, (fderiv ℝ (fun y => A y i j) x
          ((![1, Complex.I] : Fin 2 → ℂ) i) *
            fderiv ℝ w x ((![1, Complex.I] : Fin 2 → ℂ) j) +
          A x i j * fderiv ℝ (fderiv ℝ w) x
            ((![1, Complex.I] : Fin 2 → ℂ) i) ((![1, Complex.I] : Fin 2 → ℂ) j)) := by
    rw [fderiv_fun_sum (fun j _ => (hA i j).fun_mul (hG j))]
    simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_fun_mul (hA i j) (hG j),
      fderiv_clm_apply hD (differentiableAt_const _)]
    simp only [add_apply, smul_apply, smul_eq_mul, fderiv_const_apply,
      ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    ring
  simp_rw [hflux]
  simp only [Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j =>
    fderiv ℝ (fun y => A y i j) x ((![1, Complex.I] : Fin 2 → ℂ) i) *
      fderiv ℝ w x ((![1, Complex.I] : Fin 2 → ℂ) j))]
  ring

theorem planarScalarOperator_eq_divergenceForm
    (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (beta : ℂ → Fin 2 → ℝ) (c : ℂ → ℝ)
    {w : ℂ → ℝ} {x : ℂ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x)
    (hw : ContDiffAt ℝ 2 w x) :
    planarScalarOperator A beta c w x =
      (∑ i : Fin 2, fderiv ℝ (fun y => ∑ j : Fin 2,
        A y i j * fderiv ℝ w y ((![1, Complex.I] : Fin 2 → ℂ) j)) x
          ((![1, Complex.I] : Fin 2 → ℂ) i)) +
      (∑ j : Fin 2, (beta x j - ∑ i : Fin 2,
        fderiv ℝ (fun y => A y i j) x ((![1, Complex.I] : Fin 2 → ℂ) i)) *
          fderiv ℝ w x ((![1, Complex.I] : Fin 2 → ℂ) j)) + c x * w x := by
  rw [planar_flux_divergence A hA hw]
  simp only [planarScalarOperator, sub_mul, Finset.sum_sub_distrib]
  ring

theorem planarScalarOperator_zero_weak_divergence
    {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (A : ℂ → Matrix (Fin 2) (Fin 2) ℝ) (beta : ℂ → Fin 2 → ℝ) (c : ℂ → ℝ)
    {w : ℂ → ℝ} (hA : ∀ i j, ContDiffOn ℝ 1 (fun x => A x i j) Ω)
    (hw : ContDiffOn ℝ 2 w Ω)
    (hpde : ∀ x ∈ Ω, planarScalarOperator A beta c w x = 0)
    (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) :
    (∫ x in Ω, ∑ i : Fin 2, (∑ j : Fin 2,
      A x i j * fderiv ℝ w x ((![1, Complex.I] : Fin 2 → ℂ) j)) *
        fderiv ℝ φ x ((![1, Complex.I] : Fin 2 → ℂ) i)) =
      ∫ x in Ω, ((∑ j : Fin 2, (beta x j - ∑ i : Fin 2,
        fderiv ℝ (fun y => A y i j) x ((![1, Complex.I] : Fin 2 → ℂ) i)) *
          fderiv ℝ w x ((![1, Complex.I] : Fin 2 → ℂ) j)) + c x * w x) * φ x := by
  let F (i : Fin 2) (x : ℂ) := ∑ j : Fin 2,
    A x i j * fderiv ℝ w x ((![1, Complex.I] : Fin 2 → ℂ) j)
  have hF (i : Fin 2) : ContDiffOn ℝ 1 (F i) Ω := by
    apply ContDiffOn.sum
    intro j _
    exact (hA i j).mul
      ((hw.fderiv_of_isOpen (m := 1) hΩ (by norm_num)).clm_apply contDiffOn_const)
  have hI (i : Fin 2) : Integrable (fun x =>
      F i x * fderiv ℝ φ x ((![1, Complex.I] : Fin 2 → ℂ) i)) (volume.restrict Ω) := by
    have hdφ : Continuous (fun x =>
        fderiv ℝ φ x ((![1, Complex.I] : Fin 2 → ℂ) i)) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdφs : tsupport (fun x => fderiv ℝ φ x ((![1, Complex.I] : Fin 2 → ℂ) i)) ⊆ Ω :=
      (tsupport_fderiv_apply_subset ℝ _).trans hφs
    exact (((hF i).continuousOn.mul hdφ.continuousOn).continuous_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans hdφs)).integrable_of_hasCompactSupport
        (hφc.fderiv_apply (𝕜 := ℝ) _).mul_left |>.restrict
  have hD (i : Fin 2) : Integrable (fun x =>
      fderiv ℝ (F i) x ((![1, Complex.I] : Fin 2 → ℂ) i) * φ x) (volume.restrict Ω) := by
    have hdc := ((hF i).continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply
      (continuousOn_const (c := ((![1, Complex.I] : Fin 2 → ℂ) i)))
    exact ((hdc.mul hφ.continuous.continuousOn).continuous_of_tsupport_subset hΩ
      (tsupport_mul_subset_right.trans hφs)).integrable_of_hasCompactSupport hφc.mul_left
        |>.restrict
  have hweak : (∫ x in Ω, ∑ i : Fin 2,
      F i x * fderiv ℝ φ x ((![1, Complex.I] : Fin 2 → ℂ) i)) =
      -∫ x in Ω, (∑ i : Fin 2,
        fderiv ℝ (F i) x ((![1, Complex.I] : Fin 2 → ℂ) i)) * φ x := by
    rw [integral_finsetSum _ (fun i _ => hI i)]
    simp_rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_contDiffOn hΩ (hF _)
      hφ hφc hφs]
    rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hD i)]
    simp only [Finset.sum_mul]
  change (∫ x in Ω, ∑ i : Fin 2,
    F i x * fderiv ℝ φ x ((![1, Complex.I] : Fin 2 → ℂ) i)) = _
  rw [hweak, ← integral_neg]
  apply setIntegral_congr_fun hΩ.measurableSet
  intro x hx
  have he := planarScalarOperator_eq_divergenceForm A beta c
    (fun i j => ((hA i j).contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero)
    (hw.contDiffAt (hΩ.mem_nhds hx))
  rw [hpde x hx] at he
  change 0 = (∑ i : Fin 2,
    fderiv ℝ (F i) x ((![1, Complex.I] : Fin 2 → ℂ) i)) + _ + _ at he
  nlinarith only [congrArg (fun t : ℝ => t * φ x) he]

end DifferentialGeometry.Analysis

end
end WeakEquationSource
