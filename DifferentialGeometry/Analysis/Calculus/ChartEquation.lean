module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Normed.Operator.Prod
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Derivative

@[expose] public section

section

set_option autoImplicit false

open Set
open scoped ContDiff
open DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.Geometry.Connection

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def koszul (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  T + T.flip -
    (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp T.flip

theorem koszul_apply (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (a b c : E) :
    koszul T a b c = T a b c + T b a c - T c a b := by
  simp [koszul]

theorem fderiv_pullbackForm_comp {P : F → F →L[ℝ] F →L[ℝ] ℝ} {Ψ : E → F} {y : E}
    (hP : DifferentiableAt ℝ P (Ψ y)) (hΨ : ContDiffAt ℝ 2 Ψ y) (e a b : E) :
    fderiv ℝ (fun x => pullbackForm (P (Ψ x), fderiv ℝ Ψ x)) y e a b =
      fderiv ℝ P (Ψ y) (fderiv ℝ Ψ y e) (fderiv ℝ Ψ y a) (fderiv ℝ Ψ y b) +
      P (Ψ y) (fderiv ℝ (fderiv ℝ Ψ) y e a) (fderiv ℝ Ψ y b) +
      P (Ψ y) (fderiv ℝ Ψ y a) (fderiv ℝ (fderiv ℝ Ψ) y e b) := by
  have hΨd : DifferentiableAt ℝ Ψ y := hΨ.differentiableAt (by norm_num)
  have hMd : DifferentiableAt ℝ (fderiv ℝ Ψ) y :=
    (hΨ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hc : HasFDerivAt (fun x => P (Ψ x)) ((fderiv ℝ P (Ψ y)).comp (fderiv ℝ Ψ y)) y :=
    hP.hasFDerivAt.comp y hΨd.hasFDerivAt
  have hGd : DifferentiableAt ℝ (fun x => pullbackForm (P (Ψ x), fderiv ℝ Ψ x)) y :=
    ((pullbackForm.contDiff (E := E) (F := F)).differentiable (by simp) _).comp y
      (hc.differentiableAt.prodMk hMd)
  have h1 : HasFDerivAt (fun x => pullbackForm (P (Ψ x), fderiv ℝ Ψ x) a)
      ((fderiv ℝ (fun x => pullbackForm (P (Ψ x), fderiv ℝ Ψ x)) y).flip a) y := by
    have := hGd.hasFDerivAt.clm_apply (hasFDerivAt_const a y)
    convert this using 1
    ext e' c
    simp
  have h2 : HasFDerivAt (fun x => pullbackForm (P (Ψ x), fderiv ℝ Ψ x) a b)
      (((fderiv ℝ (fun x => pullbackForm (P (Ψ x), fderiv ℝ Ψ x)) y).flip a).flip b) y := by
    have := h1.clm_apply (hasFDerivAt_const b y)
    convert this using 1
    ext e'
    simp
  have hMa : HasFDerivAt (fun x => fderiv ℝ Ψ x a) ((fderiv ℝ (fderiv ℝ Ψ) y).flip a) y := by
    have := hMd.hasFDerivAt.clm_apply (hasFDerivAt_const a y)
    convert this using 1
    ext e'
    simp
  have hMb : HasFDerivAt (fun x => fderiv ℝ Ψ x b) ((fderiv ℝ (fderiv ℝ Ψ) y).flip b) y := by
    have := hMd.hasFDerivAt.clm_apply (hasFDerivAt_const b y)
    convert this using 1
    ext e'
    simp
  have h3 := (hc.clm_apply hMa).clm_apply hMb
  have h4 := congrArg (fun L => L e) (h2.unique h3)
  simp only [ContinuousLinearMap.flip_apply, _root_.add_apply,
    ContinuousLinearMap.comp_apply] at h4
  rw [h4]
  ring

theorem koszul_pullback {P : F → F →L[ℝ] F →L[ℝ] ℝ} {Ψ : E → F} {y : E}
    (hP : DifferentiableAt ℝ P (Ψ y)) (hΨ : ContDiffAt ℝ 2 Ψ y)
    (hsym : ∀ v w, P (Ψ y) v w = P (Ψ y) w v) (a b c : E) :
    koszul (fderiv ℝ (fun x => pullbackForm (P (Ψ x), fderiv ℝ Ψ x)) y) a b c =
      koszul (fderiv ℝ P (Ψ y)) (fderiv ℝ Ψ y a) (fderiv ℝ Ψ y b) (fderiv ℝ Ψ y c) +
        2 * P (Ψ y) (fderiv ℝ (fderiv ℝ Ψ) y a b) (fderiv ℝ Ψ y c) := by
  have hsymm : IsSymmSndFDerivAt ℝ Ψ y := hΨ.isSymmSndFDerivAt (by simp)
  rw [koszul_apply, koszul_apply, fderiv_pullbackForm_comp hP hΨ,
    fderiv_pullbackForm_comp hP hΨ, fderiv_pullbackForm_comp hP hΨ,
    hsymm b a, hsymm c a, hsymm c b,
    hsym (fderiv ℝ (fderiv ℝ Ψ) y a c) (fderiv ℝ Ψ y b)]
  ring

theorem secondDeriv_eq [FiniteDimensional ℝ E] {P : E → E →L[ℝ] E →L[ℝ] ℝ} {Ψ : E → E}
    {y : E} (hP : DifferentiableAt ℝ P (Ψ y)) (hΨ : ContDiffAt ℝ 2 Ψ y)
    (hsym : ∀ v w, P (Ψ y) v w = P (Ψ y) w v)
    (hA : (pullbackForm (P (Ψ y), fderiv ℝ Ψ y)).IsInvertible) (a b : E) :
    fderiv ℝ (fderiv ℝ Ψ) y a b = fderiv ℝ Ψ y ((pullbackForm (P (Ψ y), fderiv ℝ Ψ y)).inverse
      ((1 / 2 : ℝ) • (koszul (fderiv ℝ (fun x => pullbackForm (P (Ψ x), fderiv ℝ Ψ x)) y) a b -
        (koszul (fderiv ℝ P (Ψ y)) (fderiv ℝ Ψ y a) (fderiv ℝ Ψ y b)).comp
          (fderiv ℝ Ψ y)))) := by
  have hAinj : Function.Injective (pullbackForm (P (Ψ y), fderiv ℝ Ψ y)) := hA.injective
  have hMinj : Function.Injective (fderiv ℝ Ψ y) := by
    intro v w hvw
    apply hAinj
    ext c
    simp [pullbackForm_apply, hvw]
  have hMsurj : Function.Surjective (fderiv ℝ Ψ y) :=
    (LinearMap.injective_iff_surjective (f := ((fderiv ℝ Ψ y : E →L[ℝ] E) : E →ₗ[ℝ] E))).1 hMinj
  have hPinj : ∀ v : E, (∀ c : E, P (Ψ y) v (fderiv ℝ Ψ y c) = 0) → v = 0 := by
    intro v hv
    obtain ⟨v', rfl⟩ := hMsurj v
    have h0 : pullbackForm (P (Ψ y), fderiv ℝ Ψ y) v' = 0 := by
      ext c
      simpa [pullbackForm_apply] using hv c
    have : v' = 0 := hAinj (by rw [h0, map_zero])
    simp [this]
  set R : E →L[ℝ] ℝ := (1 / 2 : ℝ) •
    (koszul (fderiv ℝ (fun x => pullbackForm (P (Ψ x), fderiv ℝ Ψ x)) y) a b -
      (koszul (fderiv ℝ P (Ψ y)) (fderiv ℝ Ψ y a) (fderiv ℝ Ψ y b)).comp (fderiv ℝ Ψ y))
    with hR
  have hx := hA.self_apply_inverse R
  have key : ∀ c, P (Ψ y) (fderiv ℝ Ψ y ((pullbackForm (P (Ψ y), fderiv ℝ Ψ y)).inverse R))
      (fderiv ℝ Ψ y c) = P (Ψ y) (fderiv ℝ (fderiv ℝ Ψ) y a b) (fderiv ℝ Ψ y c) := by
    intro c
    have h1 : P (Ψ y) (fderiv ℝ Ψ y ((pullbackForm (P (Ψ y), fderiv ℝ Ψ y)).inverse R))
        (fderiv ℝ Ψ y c) = R c := congrArg (fun L => L c) hx
    have h2 := koszul_pullback hP hΨ hsym a b c
    have hRc : R c = 1 / 2 * (koszul (fderiv ℝ (fun x => pullbackForm (P (Ψ x),
        fderiv ℝ Ψ x)) y) a b c - koszul (fderiv ℝ P (Ψ y)) (fderiv ℝ Ψ y a)
          (fderiv ℝ Ψ y b) (fderiv ℝ Ψ y c)) := by
      rw [hR]
      simp
    rw [h1, hRc, h2]
    ring
  have h := hPinj (fderiv ℝ Ψ y ((pullbackForm (P (Ψ y), fderiv ℝ Ψ y)).inverse R) -
    fderiv ℝ (fderiv ℝ Ψ) y a b) (fun c => by simp [key c])
  exact (sub_eq_zero.1 h).symm

end DifferentialGeometry.Geometry.Connection

end




set_option autoImplicit false

open Set
open scoped ContDiff
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def chartODE (P : E → E →L[ℝ] E →L[ℝ] ℝ)
    (q : ((E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) × (E × (E →L[ℝ] E))) :
    E →L[ℝ] (E × (E →L[ℝ] E)) :=
  q.2.2.prod ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E (q.2.2.comp q.1.1.inverse)).comp
    ((1 / 2 : ℝ) • (koszul q.1.2 -
      (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ)
          ((ContinuousLinearMap.compL ℝ E E ℝ).flip q.2.2)).comp
        (((ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)).flip q.2.2).comp
          ((koszul (fderiv ℝ P q.2.1)).comp q.2.2)))))

theorem chartODE_apply_fst (P : E → E →L[ℝ] E →L[ℝ] ℝ)
    (q : ((E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) × (E × (E →L[ℝ] E))) (a : E) :
    (chartODE P q a).1 = q.2.2 a := rfl

theorem chartODE_apply_snd (P : E → E →L[ℝ] E →L[ℝ] ℝ)
    (q : ((E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) × (E × (E →L[ℝ] E))) (a b : E) :
    (chartODE P q a).2 b = q.2.2 (q.1.1.inverse ((1 / 2 : ℝ) • (koszul q.1.2 a b -
      (koszul (fderiv ℝ P q.2.1) (q.2.2 a) (q.2.2 b)).comp q.2.2))) := by
  simp [chartODE]

theorem contDiff_koszul : ContDiff ℝ ∞ (koszul (E := E)) := by
  let fl := (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  let L := (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have h : (koszul (E := E)) = fun T => T + fl T - L.comp (fl T) := rfl
  rw [h]
  exact (contDiff_id.add fl.contDiff).sub (contDiff_const.clm_comp fl.contDiff)

end DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace DifferentialGeometry.Analysis.Calculus

open DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiffOn_chartEquation [FiniteDimensional ℝ E] {P : E → E →L[ℝ] E →L[ℝ] ℝ} {T : Set E}
    (hT : IsOpen T) (hP : ContDiffOn ℝ ∞ P T) :
    ContDiffOn ℝ ∞ (chartODE P)
      (({A | A.IsInvertible} ×ˢ univ) ×ˢ (T ×ˢ univ)) := by
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨⟨hA, -⟩, hz, -⟩ := hq
  have hN : ContDiffAt ℝ ∞ (fun q :
      ((E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) × (E × (E →L[ℝ] E)) => q.2.2) q :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have hA' : ContDiffAt ℝ ∞ (fun q :
      ((E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) × (E × (E →L[ℝ] E)) =>
        q.1.1.inverse) q :=
    (hA.contDiffAt_map_inverse).comp q (contDiff_fst.comp contDiff_fst).contDiffAt
  have hA'' : ContDiffAt ℝ ∞ (fun q :
      ((E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) × (E × (E →L[ℝ] E)) => q.1.2) q :=
    (contDiff_snd.comp contDiff_fst).contDiffAt
  have hDP : ContDiffAt ℝ ∞ (fun q :
      ((E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) × (E × (E →L[ℝ] E)) =>
        fderiv ℝ P q.2.1) q := by
    have h1 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ P z) T :=
      hP.fderiv_of_isOpen hT (by exact_mod_cast le_top)
    exact (h1.contDiffAt (hT.mem_nhds hz)).comp q (contDiff_fst.comp contDiff_snd).contDiffAt
  have hK1 := contDiff_koszul.contDiffAt.comp q hA''
  have hK2 := contDiff_koszul.contDiffAt.comp q hDP
  have hpre : ContDiffAt ℝ ∞ (fun q :
      ((E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) × (E × (E →L[ℝ] E)) =>
        ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ)
          ((ContinuousLinearMap.compL ℝ E E ℝ).flip q.2.2)) q :=
    contDiffAt_const.clm_apply (contDiffAt_const.clm_apply hN)
  have hfl : ContDiffAt ℝ ∞ (fun q :
      ((E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) × (E × (E →L[ℝ] E)) =>
        (ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)).flip q.2.2) q :=
    contDiffAt_const.clm_apply hN
  have hY := hpre.clm_comp (hfl.clm_comp (hK2.clm_comp hN))
  have hX := (contDiffAt_const (c := (1 / 2 : ℝ))).smul (hK1.sub hY)
  have hpost : ContDiffAt ℝ ∞ (fun q :
      ((E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) × (E × (E →L[ℝ] E)) =>
        ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E (q.2.2.comp q.1.1.inverse)) q :=
    contDiffAt_const.clm_apply (hN.clm_comp hA')
  have hS := hpost.clm_comp hX
  have hprod := (contDiffAt_const (c := (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := E) (F := E)
    (G := E →L[ℝ] E) ℝ).toContinuousLinearEquiv.toContinuousLinearMap)).clm_apply
      (hN.prodMk hS)
  exact hprod

end DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fderiv_chartPair_eq [FiniteDimensional ℝ E] {P : E → E →L[ℝ] E →L[ℝ] ℝ}
    {Ψ : E → E} {y : E} (hP : DifferentiableAt ℝ P (Ψ y)) (hΨ : ContDiffAt ℝ ∞ Ψ y)
    (hsym : ∀ v w, P (Ψ y) v w = P (Ψ y) w v)
    (hA : (pullbackForm (P (Ψ y), fderiv ℝ Ψ y)).IsInvertible) :
    fderiv ℝ (fun x => (Ψ x, fderiv ℝ Ψ x)) y =
      chartODE P ((pullbackForm (P (Ψ y), fderiv ℝ Ψ y),
        fderiv ℝ (fun x => pullbackForm (P (Ψ x), fderiv ℝ Ψ x)) y), (Ψ y, fderiv ℝ Ψ y)) := by
  have hΨ2 : ContDiffAt ℝ 2 Ψ y := hΨ.of_le (by simp)
  have hΨd : DifferentiableAt ℝ Ψ y := hΨ2.differentiableAt (by norm_num)
  have hMd : DifferentiableAt ℝ (fderiv ℝ Ψ) y :=
    (hΨ2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [DifferentiableAt.fderiv_prodMk hΨd hMd]
  ext a : 1
  refine Prod.ext rfl ?_
  ext b : 1
  rw [chartODE_apply_snd]
  exact secondDeriv_eq hP hΨ2 hsym hA a b

end DifferentialGeometry.Geometry.Riemannian.Geodesic
