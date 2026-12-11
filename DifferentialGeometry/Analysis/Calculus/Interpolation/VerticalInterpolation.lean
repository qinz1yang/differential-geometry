module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Analysis.Calculus.Inverse.InjectiveParameterizedInverse

@[expose] public section

section

noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

def intervalInterpolation {P : Type*} (f : P × ℝ → ℝ) (β : P → ℝ) (q : P × ℝ) : ℝ :=
  (1 - β q.1) * q.2 + β q.1 * f q

theorem exists_diffeomorph_intervalInterpolation
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {S : Set P} (hS : IsOpen S) {f : P × ℝ → ℝ} {β : P → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ univ)) (hβ : ContDiffOn ℝ ∞ β S)
    (hβrange : ∀ p ∈ S, β p ∈ Icc (0 : ℝ) 1)
    (hfpos : ∀ p ∈ S, ∀ y, 0 < deriv (fun y ↦ f (p, y)) y)
    (hfixed : ∀ p ∈ S, ∀ y, y ≤ a ∨ b ≤ y → f (p, y) = y) :
    ∃ D : P → Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞,
      ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ D q.1 q.2) (S ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ (D q.1).symm q.2) (S ×ˢ univ) ∧
      ∀ p ∈ S,
        (∀ y, D p y = intervalInterpolation f β (p, y)) ∧
        (∀ y, 0 < deriv (D p) y) ∧ BijOn (D p) (Icc a b) (Icc a b) ∧
        ∀ y, y ≤ a ∨ b ≤ y → D p y = y := by
  classical
  let H := intervalInterpolation f β
  have hB : ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ β q.1) (S ×ˢ univ) :=
    hβ.comp contDiffOn_fst (fun _ hq ↦ hq.1)
  have hH : ContDiffOn ℝ ∞ H (S ×ˢ univ) :=
    ((contDiffOn_const.sub hB).mul contDiffOn_snd).add (hB.mul hf)
  have hfs (p : P) (hp : p ∈ S) : ContDiff ℝ ∞ (fun y ↦ f (p, y)) :=
    contDiffOn_univ.mp (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ ↦ ⟨hp, mem_univ _⟩))
  have hhs (p : P) (hp : p ∈ S) : ContDiff ℝ ∞ (fun y ↦ H (p, y)) :=
    contDiffOn_univ.mp (hH.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ ↦ ⟨hp, mem_univ _⟩))
  have hd (p : P) (hp : p ∈ S) (y : ℝ) :
      HasDerivAt (fun y ↦ H (p, y)) (1 - β p + β p * deriv (fun y ↦ f (p, y)) y) y := by
    convert
      ((hasDerivAt_id y).const_mul (1 - β p)).add
        (((hfs p hp).differentiable (by simp) y).hasDerivAt.const_mul (β p)) using 1 <;>
      first | rfl | simp only [mul_one]
  have hpos (p : P) (hp : p ∈ S) (y : ℝ) : 0 < deriv (fun y ↦ H (p, y)) y := by
    rw [(hd p hp y).deriv]
    have hb := hβrange p hp
    have hf' := hfpos p hp y
    rcases eq_or_lt_of_le hb.2 with he | he
    · rw [he]
      simpa using hf'
    · have hmul := mul_nonneg hb.1 hf'.le
      linarith
  have hfix (p : P) (hp : p ∈ S) (y : ℝ) (hy : y ≤ a ∨ b ≤ y) : H (p, y) = y := by
    dsimp only [H, intervalInterpolation]
    rw [hfixed p hp y hy]
    ring
  have hbij (p : P) (hp : p ∈ S) : Function.Bijective (fun y ↦ H (p, y)) := by
    refine ⟨(strictMono_of_deriv_pos (hpos p hp)).injective, ?_⟩
    apply (hhs p hp).continuous.surjective
    · apply tendsto_id.congr'
      filter_upwards [eventually_ge_atTop b] with y hy
      exact (hfix p hp y (Or.inr hy)).symm
    · apply tendsto_id.congr'
      filter_upwards [eventually_le_atBot a] with y hy
      exact (hfix p hp y (Or.inl hy)).symm
  have hvert (p : P) (hp : p ∈ S) (y : ℝ) : fderiv ℝ H (p, y) (0, 1) ≠ 0 := by
    have hdf : HasDerivAt (fun y ↦ H (p, y)) (fderiv ℝ H (p, y) (0, 1)) y :=
      ((hH.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt y
          ((hasDerivAt_const y p).prodMk (hasDerivAt_id y))
    rw [← hdf.deriv]
    exact (hpos p hp y).ne'
  obtain ⟨R, hR, hleft, hright⟩ := exists_contDiffOn_inverse_of_bijective hS hH hbij hvert
  have hrs (p : P) (hp : p ∈ S) : ContDiff ℝ ∞ (fun y ↦ R (p, y)) :=
    contDiffOn_univ.mp (hR.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ ↦ ⟨hp, mem_univ _⟩))
  let D (p : P) : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞ := if hp : p ∈ S then
    { toEquiv :=
        { toFun := fun y ↦ H (p, y)
          invFun := fun y ↦ R (p, y)
          left_inv := hleft p hp
          right_inv := hright p hp }
      contMDiff_toFun := (hhs p hp).contMDiff
      contMDiff_invFun := (hrs p hp).contMDiff }
    else Diffeomorph.refl 𝓘(ℝ) ℝ ∞
  have hD (p : P) (hp : p ∈ S) (y : ℝ) : D p y = H (p, y) := by
    simp only [D, dite_eq_left hp]; rfl
  have hDi (p : P) (hp : p ∈ S) (y : ℝ) : (D p).symm y = R (p, y) := by
    simp only [D, dite_eq_left hp]; rfl
  refine ⟨D, hH.congr (fun q hq ↦ hD q.1 hq.1 q.2),
    hR.congr (fun q hq ↦ hDi q.1 hq.1 q.2), fun p hp ↦ ?_⟩
  have he : (D p : ℝ → ℝ) = fun y ↦ H (p, y) := funext (hD p hp)
  have hmono := strictMono_of_deriv_pos (hpos p hp)
  have himage : (fun y ↦ H (p, y)) '' Icc a b = Icc a b := by
    rcases le_total a b with hab | hba
    · rw [(hhs p hp).continuous.continuousOn.image_Icc_of_monotoneOn hab (hmono.monotone.monotoneOn _),
        hfix p hp a (Or.inl le_rfl), hfix p hp b (Or.inr le_rfl)]
    · by_cases hab : a = b
      · subst b
        simp only [Icc_self, image_singleton, hfix p hp a (Or.inl le_rfl)]
      · simp only [Icc_eq_empty_of_lt (lt_of_le_of_ne hba (Ne.symm hab)), image_empty]
  refine ⟨hD p hp, fun y ↦ by rw [he]; exact hpos p hp y, ?_,
    fun y hy ↦ (hD p hp y).trans (hfix p hp y hy)⟩
  rw [he]
  refine ⟨fun y hy ↦ himage ▸ mem_image_of_mem _ hy, hmono.injective.injOn, ?_⟩
  intro y hy
  have hm : y ∈ (fun y ↦ H (p, y)) '' Icc a b := by rwa [himage]
  exact hm

end DifferentialGeometry.Analysis

end

end

noncomputable section
open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

theorem exists_vertical_interpolation_diffeomorphs
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {f : P × ℝ → ℝ} {β : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiff ℝ ∞ f) (hβ : ContDiff ℝ ∞ β)
    (hβrange : ∀ x, β x ∈ Icc (0 : ℝ) 1)
    (hfpos : ∀ p y, 0 < deriv (fun y ↦ f (p, y)) y)
    (hfixed : ∀ p y, y ≤ a ∨ b ≤ y → f (p, y) = y) :
    ∃ K : P → Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞,
      ContDiff ℝ ∞ (fun q : P × ℂ ↦ K q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : P × ℂ ↦ (K q.1).symm q.2) ∧
      ∀ p,
        (∀ z : ℂ, K p z = (z.re : ℂ) +
          ((1 - β z.re) * z.im + β z.re * f (p, z.im)) • Complex.I) ∧
        ∀ u w : ℝ, BijOn (K p) (Complex.reProdIm (Icc u w) (Icc a b))
          (Complex.reProdIm (Icc u w) (Icc a b)) := by
  let F : (P × ℝ) × ℝ → ℝ := fun q ↦ f (q.1.1, q.2)
  let B : P × ℝ → ℝ := fun q ↦ β q.2
  obtain ⟨D, hD, hDi, hprop⟩ := exists_diffeomorph_intervalInterpolation
    (S := univ) isOpen_univ (f := F) (β := B) (a := a) (b := b)
    (hf.comp (contDiff_fst.fst.prodMk contDiff_snd)).contDiffOn
    (hβ.comp contDiff_snd).contDiffOn (fun p _ ↦ hβrange p.2)
    (fun p _ y ↦ hfpos p.1 y) (fun p _ y hy ↦ hfixed p.1 y hy)
  have hDs : ContDiff ℝ ∞ (fun q : (P × ℝ) × ℝ ↦ D q.1 q.2) :=
    contDiffOn_univ.mp (by simpa only [univ_prod_univ] using hD)
  have hDis : ContDiff ℝ ∞ (fun q : (P × ℝ) × ℝ ↦ (D q.1).symm q.2) :=
    contDiffOn_univ.mp (by simpa only [univ_prod_univ] using hDi)
  let A : P × ℂ → ℂ := fun q ↦ (q.2.re : ℂ) + D (q.1, q.2.re) q.2.im • Complex.I
  let R : P × ℂ → ℂ := fun q ↦ (q.2.re : ℂ) + (D (q.1, q.2.re)).symm q.2.im • Complex.I
  have hcoords : ContDiff ℝ ∞ (fun q : P × ℂ ↦ ((q.1, q.2.re), q.2.im)) :=
    (contDiff_fst.prodMk (Complex.reCLM.contDiff.comp contDiff_snd)).prodMk
      (Complex.imCLM.contDiff.comp contDiff_snd)
  have hreal : ContDiff ℝ ∞ (fun q : P × ℂ ↦ (q.2.re : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp contDiff_snd)
  have hA : ContDiff ℝ ∞ A := hreal.add ((hDs.comp hcoords).smul contDiff_const)
  have hR : ContDiff ℝ ∞ R := hreal.add ((hDis.comp hcoords).smul contDiff_const)
  have hAre (p : P) (z : ℂ) : (A (p, z)).re = z.re := by simp [A, Complex.real_smul]
  have hAim (p : P) (z : ℂ) : (A (p, z)).im = D (p, z.re) z.im := by simp [A, Complex.real_smul]
  have hRre (p : P) (z : ℂ) : (R (p, z)).re = z.re := by simp [R, Complex.real_smul]
  have hRim (p : P) (z : ℂ) : (R (p, z)).im = (D (p, z.re)).symm z.im := by simp [R, Complex.real_smul]
  have hRA (p : P) (z : ℂ) : R (p, A (p, z)) = z := by
    apply Complex.ext
    · rw [hRre, hAre]
    · rw [hRim, hAre, hAim, Diffeomorph.symm_apply_apply]
  have hAR (p : P) (z : ℂ) : A (p, R (p, z)) = z := by
    apply Complex.ext
    · rw [hAre, hRre]
    · rw [hAim, hRre, hRim, Diffeomorph.apply_symm_apply]
  let K (p : P) : Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞ :=
    { toEquiv :=
        { toFun := fun z ↦ A (p, z)
          invFun := fun z ↦ R (p, z)
          left_inv := hRA p
          right_inv := hAR p }
      contMDiff_toFun := (hA.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hR.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  refine ⟨K, hA, hR, fun p ↦ ⟨fun z ↦ ?_, fun u w ↦ ?_⟩⟩
  · change A (p, z) = _
    dsimp only [A]
    rw [(hprop (p, z.re) (mem_univ _)).1]
    rfl
  · have hmap : MapsTo (fun z ↦ A (p, z)) (Complex.reProdIm (Icc u w) (Icc a b))
        (Complex.reProdIm (Icc u w) (Icc a b)) := by
      intro z hz
      change (A (p, z)).re ∈ Icc u w ∧ (A (p, z)).im ∈ Icc a b
      rw [hAre, hAim]
      exact ⟨hz.1, (hprop (p, z.re) (mem_univ _)).2.2.1.mapsTo hz.2⟩
    refine ⟨hmap, (K p).injective.injOn, fun z hz ↦ ?_⟩
    refine ⟨R (p, z), ?_, hAR p z⟩
    change (R (p, z)).re ∈ Icc u w ∧ (R (p, z)).im ∈ Icc a b
    rw [hRre, hRim]
    refine ⟨hz.1, ?_⟩
    obtain ⟨y, hy, he⟩ := (hprop (p, z.re) (mem_univ _)).2.2.1.surjOn hz.2
    rw [← he, Diffeomorph.symm_apply_apply]
    exact hy

end DifferentialGeometry.Analysis
