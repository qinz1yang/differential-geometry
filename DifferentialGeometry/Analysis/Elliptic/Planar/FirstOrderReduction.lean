module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.Complex.FirstOrderSystems.BoundedCoefficient

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter InnerProductSpace
open scoped Topology ContDiff ComplexConjugate

namespace DifferentialGeometry.Analysis

def planarComplexGradient (v : ℂ → ℝ) (z : ℂ) : ℂ :=
  ⟨fderiv ℝ v z 1 / 2, -fderiv ℝ v z Complex.I / 2⟩

def planarGradientSection (v : ℂ → ℝ) (z : ℂ) : ℂ × ℂ :=
  (planarComplexGradient v z, (v z : ℂ))

def planarGradientLinearCoefficient (B : ℂ) (q : ℝ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (-(1 / 4 : ℂ) * B) •
    ((ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ ℂ ℂ)) +
  (-(1 / 4 : ℂ) * (q : ℂ)) •
    ((ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ))

def planarGradientConjugateCoefficient (B : ℂ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (-(1 / 4 : ℂ) * conj B) •
    ((ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ ℂ ℂ)) +
  (ContinuousLinearMap.inr ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ ℂ ℂ)

private theorem fderiv_planarComplexGradient_apply {v : ℂ → ℝ} {z : ℂ}
    (hv : ContDiffAt ℝ 2 v z) (t : ℂ) :
    fderiv ℝ (planarComplexGradient v) z t =
      ⟨fderiv ℝ (fun y => fderiv ℝ v y 1) z t / 2,
        -fderiv ℝ (fun y => fderiv ℝ v y Complex.I) z t / 2⟩ := by
  have hd := (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have ha := hd.clm_apply (differentiableAt_const (1 : ℂ))
  have hb := hd.clm_apply (differentiableAt_const Complex.I)
  have hp := (ha.hasFDerivAt.mul_const (2 : ℝ)⁻¹).prodMk
    (hb.hasFDerivAt.neg.mul_const (2 : ℝ)⁻¹)
  have hh := Complex.equivRealProdCLM.symm.hasFDerivAt.comp z hp
  change HasFDerivAt (planarComplexGradient v) _ z at hh
  rw [hh.fderiv]
  apply Complex.ext <;>
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_eq_mul, div_eq_mul_inv] <;> ring

theorem planarComplexGradient_dbar_laplacian {v : ℂ → ℝ} {z : ℂ}
    (hv : ContDiffAt ℝ 2 v z) :
    (fderiv ℝ (planarComplexGradient v) z 1 +
      Complex.I * fderiv ℝ (planarComplexGradient v) z Complex.I) / 2 =
        (Laplacian.laplacian v z : ℂ) / 4 := by
  have hd := (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hpartial (s t : ℂ) :
      fderiv ℝ (fun y => fderiv ℝ v y t) z s = fderiv ℝ (fderiv ℝ v) z s t := by
    rw [fderiv_clm_apply hd (differentiableAt_const t)]
    simp
  have hsym := hv.isSymmSndFDerivAt (by norm_num) (1 : ℂ) Complex.I
  rw [fderiv_planarComplexGradient_apply hv, fderiv_planarComplexGradient_apply hv,
    hpartial, hpartial, hpartial, hpartial, laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  apply Complex.ext <;> simp [hsym] <;> ring

private theorem differentiableAt_planarComplexGradient {v : ℂ → ℝ} {z : ℂ}
    (hv : ContDiffAt ℝ 2 v z) : DifferentiableAt ℝ (planarComplexGradient v) z := by
  have hd := (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hp := ((hd.clm_apply (differentiableAt_const (1 : ℂ))).mul
      (differentiableAt_const ((2 : ℝ)⁻¹))).prodMk
    ((hd.clm_apply (differentiableAt_const Complex.I)).neg.mul
      (differentiableAt_const ((2 : ℝ)⁻¹)))
  exact Complex.equivRealProdCLM.symm.differentiableAt.comp z hp

theorem fderiv_eq_planarComplexGradient_pair (v : ℂ → ℝ) (z B : ℂ) :
    (fderiv ℝ v z B : ℂ) =
      B * planarComplexGradient v z + conj B * conj (planarComplexGradient v z) := by
  have hB : B = B.re • (1 : ℂ) + B.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hB, map_add, map_smul, map_smul]
  apply Complex.ext <;>
    simp [planarComplexGradient, Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring

theorem planarGradientSection_dbar_eq {v : ℂ → ℝ} {z : ℂ} (B : ℂ) (q : ℝ)
    (hv : ContDiffAt ℝ 2 v z)
    (hpde : Laplacian.laplacian v z + fderiv ℝ v z B + q * v z = 0) :
    (1 / 2 : ℂ) • (fderiv ℝ (planarGradientSection v) z 1 +
      Complex.I • fderiv ℝ (planarGradientSection v) z Complex.I) =
      planarGradientLinearCoefficient B q (planarGradientSection v z) +
        planarGradientConjugateCoefficient B
          (conj (planarGradientSection v z).1, conj (planarGradientSection v z).2) := by
  have hg := differentiableAt_planarComplexGradient hv
  have hd (t : ℂ) : fderiv ℝ (planarGradientSection v) z t =
      (fderiv ℝ (planarComplexGradient v) z t, (fderiv ℝ v z t : ℂ)) := by
    have hh := (hg.hasFDerivAt.prodMk (Complex.ofRealCLM.hasFDerivAt.comp z
      (hv.differentiableAt (by norm_num)).hasFDerivAt)).fderiv
    exact congrArg (fun L : ℂ →L[ℝ] ℂ × ℂ => L t) hh
  rw [hd, hd]
  apply Prod.ext
  · change (1 / 2 : ℂ) * (fderiv ℝ (planarComplexGradient v) z 1 +
        Complex.I * fderiv ℝ (planarComplexGradient v) z Complex.I) =
      (-(1 / 4 : ℂ) * B * planarComplexGradient v z +
        -(1 / 4 : ℂ) * (q : ℂ) * (v z : ℂ)) +
        (-(1 / 4 : ℂ) * conj B * conj (planarComplexGradient v z) + 0)
    rw [add_zero]
    rw [mul_comm (1 / 2 : ℂ)]
    have hgrad := planarComplexGradient_dbar_laplacian hv
    simp only [div_eq_mul_inv, one_mul] at hgrad ⊢
    rw [hgrad]
    have hh := congrArg (fun r : ℝ => (r : ℂ)) hpde
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_zero] at hh
    rw [fderiv_eq_planarComplexGradient_pair v z B] at hh
    linear_combination (1 / 4 : ℂ) * hh
  · change (1 / 2 : ℂ) * ((fderiv ℝ v z 1 : ℂ) +
        Complex.I * (fderiv ℝ v z Complex.I : ℂ)) =
      (-(1 / 4 : ℂ) * B * 0 + -(1 / 4 : ℂ) * (q : ℂ) * 0) +
        (-(1 / 4 : ℂ) * conj B * 0 + conj (planarComplexGradient v z))
    simp only [mul_zero, zero_add]
    apply Complex.ext <;> simp [planarComplexGradient, Complex.mul_re, Complex.mul_im] <;> ring

theorem planarGradientSection_eq_zero_iff (v : ℂ → ℝ) (z : ℂ) :
    planarGradientSection v z = 0 ↔ v z = 0 ∧ fderiv ℝ v z = 0 := by
  constructor
  · intro h
    have hg : planarComplexGradient v z = 0 := congrArg Prod.fst h
    have hv : (v z : ℂ) = 0 := congrArg Prod.snd h
    have h1 : fderiv ℝ v z 1 = 0 := by
      have hh := congrArg Complex.re hg
      change fderiv ℝ v z 1 / 2 = 0 at hh
      linarith
    have hI : fderiv ℝ v z Complex.I = 0 := by
      have hh := congrArg Complex.im hg
      change -fderiv ℝ v z Complex.I / 2 = 0 at hh
      linarith
    refine ⟨Complex.ofReal_eq_zero.mp hv, ?_⟩
    apply ContinuousLinearMap.ext
    intro t
    have ht : t = t.re • (1 : ℂ) + t.im • Complex.I := by
      apply Complex.ext <;> simp
    rw [ht, map_add, map_smul, map_smul, h1, hI]
    simp
  · rintro ⟨hv, hd⟩
    apply Prod.ext <;> simp [planarGradientSection, planarComplexGradient, hv, hd]
    rfl

theorem contDiffOn_planarGradientSection {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {v : ℂ → ℝ} (hv : ContDiffOn ℝ ∞ v Ω) :
    ContDiffOn ℝ ∞ (planarGradientSection v) Ω := by
  have hd := hv.fderiv_of_isOpen (m := ∞) hΩ (by simp)
  have ha := hd.clm_apply (contDiffOn_const (c := (1 : ℂ)))
  have hb := hd.clm_apply (contDiffOn_const (c := Complex.I))
  have hp := (ha.mul (contDiffOn_const (c := (2 : ℝ)⁻¹))).prodMk
    (hb.neg.mul (contDiffOn_const (c := (2 : ℝ)⁻¹)))
  have hg : ContDiffOn ℝ ∞ (planarComplexGradient v) Ω := by
    refine (Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn hp).congr ?_
    intro z _
    apply Complex.ext <;> simp [planarComplexGradient,
      Complex.equivRealProdCLM_symm_apply, div_eq_mul_inv]
  exact hg.prodMk (Complex.ofRealCLM.contDiff.comp_contDiffOn hv)

theorem contDiffOn_planarGradientCoefficients {Ω : Set ℂ}
    {B : ℂ → ℂ} {q : ℂ → ℝ}
    (hB : ContDiffOn ℝ ∞ B Ω) (hq : ContDiffOn ℝ ∞ q Ω) :
    ContDiffOn ℝ ∞ (fun z => planarGradientLinearCoefficient (B z) (q z)) Ω ∧
      ContDiffOn ℝ ∞ (fun z => planarGradientConjugateCoefficient (B z)) Ω := by
  have hqC := Complex.ofRealCLM.contDiff.comp_contDiffOn hq
  have hBc := Complex.conjCLE.contDiff.comp_contDiffOn hB
  constructor
  · exact ((contDiffOn_const.mul hB).smul contDiffOn_const).add
      ((contDiffOn_const.mul hqC).smul contDiffOn_const)
  · exact ((contDiffOn_const.mul hBc).smul contDiffOn_const).add contDiffOn_const

private theorem planarGradientSection_dbar_norm_le
    {v : ℂ → ℝ} {z : ℂ} (B : ℂ) (q : ℝ) (hv : ContDiffAt ℝ 2 v z)
    (hpde : Laplacian.laplacian v z + fderiv ℝ v z B + q * v z = 0) :
    ‖(1 / 2 : ℂ) • (fderiv ℝ (planarGradientSection v) z 1 +
      Complex.I • fderiv ℝ (planarGradientSection v) z Complex.I)‖ ≤
      (‖planarGradientLinearCoefficient B q‖ + ‖planarGradientConjugateCoefficient B‖) *
        ‖planarGradientSection v z‖ := by
  rw [planarGradientSection_dbar_eq B q hv hpde]
  have hc : ‖(conj (planarGradientSection v z).1, conj (planarGradientSection v z).2)‖ =
      ‖planarGradientSection v z‖ := by simp only [Prod.norm_def, Complex.norm_conj]
  calc
    _ ≤ ‖planarGradientLinearCoefficient B q (planarGradientSection v z)‖ +
        ‖planarGradientConjugateCoefficient B
          (conj (planarGradientSection v z).1, conj (planarGradientSection v z).2)‖ := norm_add_le _ _
    _ ≤ ‖planarGradientLinearCoefficient B q‖ * ‖planarGradientSection v z‖ +
        ‖planarGradientConjugateCoefficient B‖ *
          ‖(conj (planarGradientSection v z).1, conj (planarGradientSection v z).2)‖ :=
      add_le_add ((planarGradientLinearCoefficient B q).le_opNorm _)
        ((planarGradientConjugateCoefficient B).le_opNorm _)
    _ = _ := by rw [hc]; ring

theorem exists_local_planarGradientSection_dbar_bound
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {v : ℂ → ℝ} {B : ℂ → ℂ} {q : ℂ → ℝ}
    (hv : ContDiffOn ℝ ∞ v Ω) (hB : ContDiffOn ℝ ∞ B Ω)
    (hq : ContDiffOn ℝ ∞ q Ω)
    (hpde : ∀ z ∈ Ω, Laplacian.laplacian v z + fderiv ℝ v z (B z) + q z * v z = 0)
    {p : ℂ} (hp : p ∈ Ω) :
    ∃ (U : Set ℂ) (C : ℝ), IsOpen U ∧ p ∈ U ∧ U ⊆ Ω ∧ 0 < C ∧
      ∀ z ∈ U, ‖(1 / 2 : ℂ) • (fderiv ℝ (planarGradientSection v) z 1 +
        Complex.I • fderiv ℝ (planarGradientSection v) z Complex.I)‖ ≤
          C * ‖planarGradientSection v z‖ := by
  obtain ⟨hA, hK⟩ := contDiffOn_planarGradientCoefficients hB hq
  let C := ‖planarGradientLinearCoefficient (B p) (q p)‖ +
    ‖planarGradientConjugateCoefficient (B p)‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hcont : ContinuousAt (fun z => ‖planarGradientLinearCoefficient (B z) (q z)‖ +
      ‖planarGradientConjugateCoefficient (B z)‖) p :=
    ((hA.continuousOn p hp).continuousAt (hΩ.mem_nhds hp)).norm.add
      (((hK.continuousOn p hp).continuousAt (hΩ.mem_nhds hp)).norm)
  have hnear : ∀ᶠ z in 𝓝 p,
      ‖planarGradientLinearCoefficient (B z) (q z)‖ +
        ‖planarGradientConjugateCoefficient (B z)‖ < C :=
    hcont.eventually_lt continuousAt_const (by dsimp [C]; linarith)
  have hboth : ∀ᶠ z in 𝓝 p, z ∈ Ω ∧
      ‖planarGradientLinearCoefficient (B z) (q z)‖ +
        ‖planarGradientConjugateCoefficient (B z)‖ < C := by
    filter_upwards [hΩ.mem_nhds hp, hnear] with z hz hbound
    exact ⟨hz, hbound⟩
  obtain ⟨U, hUsub, hUo, hpU⟩ := mem_nhds_iff.mp hboth
  refine ⟨U, C, hUo, hpU, fun z hz => (hUsub hz).1, hC, ?_⟩
  intro z hz
  have hzΩ := (hUsub hz).1
  exact (planarGradientSection_dbar_norm_le (B z) (q z)
    ((hv.contDiffAt (hΩ.mem_nhds hzΩ)).of_le (by simp)) (hpde z hzΩ)).trans
      (mul_le_mul_of_nonneg_right (hUsub hz).2.le (norm_nonneg _))

end DifferentialGeometry.Analysis

section WeakFirstOrderCoefficientSource

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped ContDiff ComplexConjugate

namespace DifferentialGeometry.Analysis

theorem planarGradientSection_weak_rhs_eq (v : ℂ → ℝ) (z B : ℂ) (q : ℝ) :
    (-((fderiv ℝ v z B + q * v z : ℝ) : ℂ) / 4,
      conj (planarComplexGradient v z)) =
      planarGradientLinearCoefficient B q (planarGradientSection v z) +
        planarGradientConjugateCoefficient B
          (conj (planarGradientSection v z).1, conj (planarGradientSection v z).2) := by
  apply Prod.ext
  · change -((fderiv ℝ v z B + q * v z : ℝ) : ℂ) / 4 =
      (-(1 / 4 : ℂ) * B * planarComplexGradient v z +
        -(1 / 4 : ℂ) * (q : ℂ) * (v z : ℂ)) +
      (-(1 / 4 : ℂ) * conj B * conj (planarComplexGradient v z) + 0)
    simp only [Complex.ofReal_add, Complex.ofReal_mul]
    rw [fderiv_eq_planarComplexGradient_pair v z B]
    ring
  · change conj (planarComplexGradient v z) =
      (-(1 / 4 : ℂ) * B * 0 + -(1 / 4 : ℂ) * (q : ℂ) * 0) +
      (-(1 / 4 : ℂ) * conj B * 0 + conj (planarComplexGradient v z))
    simp

theorem norm_planarGradientCoefficients_le (B : ℂ) (q : ℝ) :
    ‖planarGradientLinearCoefficient B q‖ + ‖planarGradientConjugateCoefficient B‖ ≤
      ‖B‖ / 2 + |q| / 4 + 1 := by
  let L₁ := (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ ℂ ℂ)
  let L₂ := (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)
  let L₃ := (ContinuousLinearMap.inr ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ ℂ ℂ)
  have hL₁ : ‖L₁‖ ≤ 1 := by
    simpa only [L₁, ContinuousLinearMap.norm_inl, ContinuousLinearMap.norm_fst,
      one_mul] using
      (ContinuousLinearMap.inl ℂ ℂ ℂ).opNorm_comp_le (ContinuousLinearMap.fst ℂ ℂ ℂ)
  have hL₂ : ‖L₂‖ ≤ 1 := by
    simpa only [L₂, ContinuousLinearMap.norm_inl, ContinuousLinearMap.norm_snd,
      one_mul] using
      (ContinuousLinearMap.inl ℂ ℂ ℂ).opNorm_comp_le (ContinuousLinearMap.snd ℂ ℂ ℂ)
  have hL₃ : ‖L₃‖ ≤ 1 := by
    simpa only [L₃, ContinuousLinearMap.norm_inr, ContinuousLinearMap.norm_fst,
      one_mul] using
      (ContinuousLinearMap.inr ℂ ℂ ℂ).opNorm_comp_le (ContinuousLinearMap.fst ℂ ℂ ℂ)
  have hM : ‖planarGradientLinearCoefficient B q‖ ≤ ‖B‖ / 4 + |q| / 4 := by
    change ‖(-(1 / 4 : ℂ) * B) • L₁ + (-(1 / 4 : ℂ) * (q : ℂ)) • L₂‖ ≤ _
    calc
      _ ≤ ‖(-(1 / 4 : ℂ) * B) • L₁‖ +
          ‖(-(1 / 4 : ℂ) * (q : ℂ)) • L₂‖ := norm_add_le _ _
      _ = ‖-(1 / 4 : ℂ) * B‖ * ‖L₁‖ +
          ‖-(1 / 4 : ℂ) * (q : ℂ)‖ * ‖L₂‖ := by rw [norm_smul, norm_smul]
      _ ≤ ‖-(1 / 4 : ℂ) * B‖ * 1 +
          ‖-(1 / 4 : ℂ) * (q : ℂ)‖ * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hL₁ (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hL₂ (norm_nonneg _))
      _ = _ := by
        norm_num [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs] ; ring
  have hN : ‖planarGradientConjugateCoefficient B‖ ≤ ‖B‖ / 4 + 1 := by
    change ‖(-(1 / 4 : ℂ) * conj B) • L₁ + L₃‖ ≤ _
    calc
      _ ≤ ‖(-(1 / 4 : ℂ) * conj B) • L₁‖ + ‖L₃‖ := norm_add_le _ _
      _ = ‖-(1 / 4 : ℂ) * conj B‖ * ‖L₁‖ + ‖L₃‖ := by rw [norm_smul]
      _ ≤ ‖-(1 / 4 : ℂ) * conj B‖ * 1 + 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hL₁ (norm_nonneg _)) hL₃
      _ = _ := by norm_num [norm_mul, norm_div] ; ring
  calc
    _ ≤ (‖B‖ / 4 + |q| / 4) + (‖B‖ / 4 + 1) := add_le_add hM hN
    _ = _ := by ring

theorem planarGradientSection_weak_rhs_norm_le (v : ℂ → ℝ) (z B : ℂ) (q : ℝ) :
    ‖(-((fderiv ℝ v z B + q * v z : ℝ) : ℂ) / 4,
      conj (planarComplexGradient v z))‖ ≤
      (‖B‖ / 2 + |q| / 4 + 1) * ‖planarGradientSection v z‖ := by
  rw [planarGradientSection_weak_rhs_eq]
  have hc : ‖(conj (planarGradientSection v z).1,
      conj (planarGradientSection v z).2)‖ = ‖planarGradientSection v z‖ := by
    simp only [Prod.norm_def, Complex.norm_conj]
  calc
    _ ≤ ‖planarGradientLinearCoefficient B q (planarGradientSection v z)‖ +
        ‖planarGradientConjugateCoefficient B
          (conj (planarGradientSection v z).1, conj (planarGradientSection v z).2)‖ :=
      norm_add_le _ _
    _ ≤ ‖planarGradientLinearCoefficient B q‖ * ‖planarGradientSection v z‖ +
        ‖planarGradientConjugateCoefficient B‖ *
          ‖(conj (planarGradientSection v z).1, conj (planarGradientSection v z).2)‖ :=
      add_le_add ((planarGradientLinearCoefficient B q).le_opNorm _)
        ((planarGradientConjugateCoefficient B).le_opNorm _)
    _ = (‖planarGradientLinearCoefficient B q‖ +
        ‖planarGradientConjugateCoefficient B‖) * ‖planarGradientSection v z‖ := by
      rw [hc]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (norm_planarGradientCoefficients_le B q)
      (norm_nonneg _)

theorem continuousOn_planarGradientSection_of_contDiffOn_one
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {v : ℂ → ℝ} (hv : ContDiffOn ℝ 1 v Ω) :
    ContinuousOn (planarGradientSection v) Ω := by
  have hd := hv.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have ha := hd.clm_apply (continuousOn_const (c := (1 : ℂ)))
  have hb := hd.clm_apply (continuousOn_const (c := Complex.I))
  have hp := (ha.mul (continuousOn_const (c := (2 : ℝ)⁻¹))).prodMk
    (hb.neg.mul (continuousOn_const (c := (2 : ℝ)⁻¹)))
  have hg : ContinuousOn (planarComplexGradient v) Ω := by
    refine (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn hp).congr ?_
    intro z _
    apply Complex.ext <;> simp [planarComplexGradient,
      Complex.equivRealProdCLM_symm_apply, div_eq_mul_inv]
  exact hg.prodMk (Complex.ofRealCLM.continuous.comp_continuousOn hv.continuousOn)

theorem exists_measurable_planarGradientSection_weak_coefficient
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {v : ℂ → ℝ} (hv : ContDiffOn ℝ 1 v Ω)
    {B : ℂ → ℂ} {q : ℂ → ℝ}
    (hB : Measurable (fun z : Ω => B z)) (hq : Measurable (fun z : Ω => q z))
    {b₀ q₀ : ℝ} (hb₀ : 0 ≤ b₀) (hq₀ : 0 ≤ q₀)
    (hBbound : ∀ z ∈ Ω, ‖B z‖ ≤ b₀) (hqbound : ∀ z ∈ Ω, |q z| ≤ q₀) :
    ∃ A : ℂ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ),
      Measurable A ∧
      (∀ z ∈ Ω, A z (planarGradientSection v z) =
        (-((fderiv ℝ v z (B z) + q z * v z : ℝ) : ℂ) / 4,
          conj (planarComplexGradient v z))) ∧
      (∀ z, ‖A z‖ ≤ b₀ / 2 + q₀ / 4 + 1) ∧ (∀ z ∉ Ω, A z = 0) := by
  have hξ : Measurable (fun z : Ω => planarGradientSection v z) :=
    (continuousOn_planarGradientSection_of_contDiffOn_one hΩ hv).domRestrict.measurable
  have hd : Measurable (fun z : Ω => fderiv ℝ v z) :=
    (hv.continuousOn_fderiv_of_isOpen hΩ le_rfl).domRestrict.measurable
  have heval : Continuous (fun p : (ℂ →L[ℝ] ℝ) × ℂ => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hS : Measurable (fun z : Ω => fderiv ℝ v z (B z) + q z * v z) :=
    (heval.measurable.comp (hd.prodMk hB)).add
      (hq.mul hv.continuousOn.domRestrict.measurable)
  have hF : Measurable (fun z : Ω =>
      (-((fderiv ℝ v z (B z) + q z * v z : ℝ) : ℂ) / 4,
        conj (planarComplexGradient v z))) :=
    ((Complex.ofRealCLM.measurable.comp hS).neg.div_const 4).prodMk
      (Complex.conjCLE.continuous.measurable.comp hξ.fst)
  apply exists_measurable_pair_coefficient_on hΩ.measurableSet hξ hF
    (by positivity)
  intro z hz
  exact (planarGradientSection_weak_rhs_norm_le v z (B z) (q z)).trans
    (mul_le_mul_of_nonneg_right (by linarith [hBbound z hz, hqbound z hz])
      (norm_nonneg _))

end DifferentialGeometry.Analysis

end

end WeakFirstOrderCoefficientSource
