module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.FiniteIntegral
public import DifferentialGeometry.Analysis.Calculus.Variation.ParametrizedFundamentalTheoremOfCalculus

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ContDiff

attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

namespace DifferentialGeometry.Analysis

private abbrev GraphJet := ℝ × (ℂ →L[ℝ] ℝ)

private theorem graph_jet_partial_derivative
    {D : Set (ℂ × GraphJet)} (hD : IsOpen D)
    {R : ℂ × GraphJet → ℝ} (hR : ContDiffOn ℝ ∞ R D)
    {y : ℂ} {q : GraphJet} (hq : (y, q) ∈ D) :
    fderiv ℝ (fun q' => R (y, q')) q =
      (fderiv ℝ R (y, q)).comp (ContinuousLinearMap.inr ℝ ℂ GraphJet) := by
  have hp : HasFDerivAt (fun q' : GraphJet => (y, q'))
      (ContinuousLinearMap.inr ℝ ℂ GraphJet) q :=
    (hasFDerivAt_const y q).prodMk (hasFDerivAt_id q)
  exact (((hR.contDiffAt (hD.mem_nhds hq)).differentiableAt
    (by simp)).hasFDerivAt.comp q hp).fderiv

private theorem graph_jet_integral_smooth
    {O : Set ℂ} (hO : IsOpen O) {D : Set (ℂ × GraphJet)} (hD : IsOpen D)
    {R : ℂ × GraphJet → ℝ} (hR : ContDiffOn ℝ ∞ R D)
    {J₁ J₂ : ℂ → GraphJet}
    (hJ₁ : ContDiffOn ℝ ∞ J₁ O) (hJ₂ : ContDiffOn ℝ ∞ J₂ O)
    (hsegment : ∀ y ∈ O, ∀ t ∈ Icc (0 : ℝ) 1,
      (y, (1 - t) • J₂ y + t • J₁ y) ∈ D) (v : GraphJet) :
    ContDiffOn ℝ ∞ (fun y => ∫ t in (0 : ℝ)..1,
      fderiv ℝ (fun q => R (y, q)) ((1 - t) • J₂ y + t • J₁ y) v) O := by
  let K : ℂ × ℝ → ℂ × GraphJet :=
    fun t => (t.1, (1 - t.2) • J₂ t.1 + t.2 • J₁ t.1)
  let Ω : Set (ℂ × ℝ) := (O ×ˢ univ) ∩ K ⁻¹' D
  have hK : ContDiffOn ℝ ∞ K (O ×ˢ univ) :=
    contDiffOn_fst.prodMk (((contDiffOn_const.sub contDiffOn_snd).smul
      (hJ₂.comp contDiffOn_fst (fun _ h => h.1))).add
      (contDiffOn_snd.smul (hJ₁.comp contDiffOn_fst (fun _ h => h.1))))
  have hΩ : IsOpen Ω := hK.continuousOn.isOpen_inter_preimage
    (hO.prod isOpen_univ) hD
  have hsub : O ×ˢ Icc (0 : ℝ) 1 ⊆ Ω := by
    intro t ht
    exact ⟨⟨ht.1, mem_univ _⟩, hsegment t.1 ht.1 t.2 ht.2⟩
  let DR : ℂ × GraphJet → GraphJet →L[ℝ] ℝ :=
    fun t => (fderiv ℝ R t).comp (ContinuousLinearMap.inr ℝ ℂ GraphJet)
  have hDR : ContDiffOn ℝ ∞ DR D :=
    (hR.fderiv_of_isOpen (m := ∞) hD (by simp)).clm_comp contDiffOn_const
  have hIntegrand : ContDiffOn ℝ ∞ (fun t => DR (K t) v) Ω :=
    (hDR.comp (hK.mono inter_subset_left) (fun _ h => h.2)).clm_apply contDiffOn_const
  let : IsFiniteMeasure (volume : Measure (Icc (0 : ℝ) 1)) :=
    ⟨by
      rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
      exact isCompact_Icc.measure_lt_top⟩
  have hIntegral := DifferentialGeometry.Integral.Measure.contDiffOn_integral_subtype_of_isCompact
    (⊤ : ℕ∞) isCompact_Icc volume hO hΩ hsub hIntegrand
  apply hIntegral.congr
  intro y hy
  rw [integral_subtype measurableSet_Icc (fun t : ℝ => DR (K (y, t)) v),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    simpa only [uIcc_of_le zero_le_one] using ht
  exact congrArg (fun T : GraphJet →L[ℝ] ℝ => T v)
    (graph_jet_partial_derivative hD hR (hsegment y hy t ht'))

private theorem graph_jet_segment_integrable
    {D : Set (ℂ × GraphJet)} (hD : IsOpen D)
    {R : ℂ × GraphJet → ℝ} (hR : ContDiffOn ℝ ∞ R D)
    (y : ℂ) (q₁ q₂ : GraphJet)
    (hsegment : ∀ t ∈ Icc (0 : ℝ) 1, (y, (1 - t) • q₂ + t • q₁) ∈ D)
    (v : GraphJet) :
    IntervalIntegrable (fun t =>
      fderiv ℝ (fun q => R (y, q)) ((1 - t) • q₂ + t • q₁) v) volume 0 1 := by
  have hc : ContinuousOn (fun t : ℝ =>
      (fderiv ℝ R (y, (1 - t) • q₂ + t • q₁)) (0, v)) (Icc (0 : ℝ) 1) :=
    ((hR.fderiv_of_isOpen (m := ∞) hD (by simp)).continuousOn.comp
      (by fun_prop) (fun t ht => hsegment t ht)).clm_apply continuousOn_const
  have hc' : ContinuousOn (fun t =>
      fderiv ℝ (fun q => R (y, q)) ((1 - t) • q₂ + t • q₁) v) (Icc (0 : ℝ) 1) := by
    apply hc.congr
    intro t ht
    exact congrArg (fun T : GraphJet →L[ℝ] ℝ => T v)
      (graph_jet_partial_derivative hD hR (hsegment t ht))
  have hc'' : ContinuousOn (fun t =>
      fderiv ℝ (fun q => R (y, q)) ((1 - t) • q₂ + t • q₁) v) (uIcc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using hc'
  exact hc''.intervalIntegrable

theorem real_covector_eq_smul_re_add_smul_im (ell : ℂ →L[ℝ] ℝ) :
    ell = ell 1 • Complex.reCLM + ell Complex.I • Complex.imCLM := by
  ext z
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  calc
    ell z = ell (z.re • (1 : ℂ) + z.im • Complex.I) := congrArg ell hz
    _ = (ell 1 • Complex.reCLM + ell Complex.I • Complex.imCLM) z := by
      simp only [map_add, map_smul, add_apply, smul_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
      ring

private theorem graph_jet_difference_coefficients
    {D : Set (ℂ × GraphJet)} (hD : IsOpen D)
    {R : ℂ × GraphJet → ℝ} (hR : ContDiffOn ℝ ∞ R D)
    (y : ℂ) (q₁ q₂ : GraphJet)
    (hsegment : ∀ t ∈ Icc (0 : ℝ) 1, (y, (1 - t) • q₂ + t • q₁) ∈ D) :
    R (y, q₁) - R (y, q₂) =
      (∑ i : Fin 2,
        (∫ t in (0 : ℝ)..1,
          fderiv ℝ (fun q => R (y, q)) ((1 - t) • q₂ + t • q₁)
            (0, ![Complex.reCLM, Complex.imCLM] i)) *
          ((q₁.2 - q₂.2) (![1, Complex.I] i))) +
      (∫ t in (0 : ℝ)..1,
        fderiv ℝ (fun q => R (y, q)) ((1 - t) • q₂ + t • q₁) (1, 0)) *
        (q₁.1 - q₂.1) := by
  let ell := q₁.2 - q₂.2
  have hdelta : q₁ - q₂ =
      ell 1 • (0, Complex.reCLM) + ell Complex.I • (0, Complex.imCLM) +
        (q₁.1 - q₂.1) • (1, (0 : ℂ →L[ℝ] ℝ)) := by
    apply Prod.ext
    · simp
    · change ell = ell 1 • Complex.reCLM + ell Complex.I • Complex.imCLM +
        (q₁.1 - q₂.1) • (0 : ℂ →L[ℝ] ℝ)
      rw [smul_zero, add_zero]
      exact real_covector_eq_smul_re_add_smul_im ell
  let T : ℝ → GraphJet →L[ℝ] ℝ := fun t =>
    fderiv ℝ (fun q => R (y, q)) ((1 - t) • q₂ + t • q₁)
  have hpoint (t : ℝ) : T t (q₁ - q₂) =
      ell 1 * T t (0, Complex.reCLM) + ell Complex.I * T t (0, Complex.imCLM) +
        (q₁.1 - q₂.1) * T t (1, 0) := by
    rw [hdelta]
    simp only [map_add, map_smul, smul_eq_mul]
  have hi (v : GraphJet) : IntervalIntegrable (fun t => T t v) volume 0 1 :=
    graph_jet_segment_integrable hD hR y q₁ q₂ hsegment v
  have hint : (∫ t in (0 : ℝ)..1,
      (fderiv ℝ R (y, (1 - t) • q₂ + t • q₁)) (0, q₁ - q₂)) =
      ∫ t in (0 : ℝ)..1, T t (q₁ - q₂) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le zero_le_one] using ht
    exact (congrArg (fun L : GraphJet →L[ℝ] ℝ => L (q₁ - q₂))
      (graph_jet_partial_derivative hD hR (hsegment t ht'))).symm
  rw [sub_eq_integral_fderiv_snd hD hR hsegment, hint]
  change (∫ t in (0 : ℝ)..1, T t (q₁ - q₂)) = _
  simp_rw [hpoint]
  rw [intervalIntegral.integral_add
      (((hi (0, Complex.reCLM)).const_mul _).add ((hi (0, Complex.imCLM)).const_mul _))
      ((hi (1, 0)).const_mul _),
    intervalIntegral.integral_add ((hi (0, Complex.reCLM)).const_mul _)
      ((hi (0, Complex.imCLM)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  change ell 1 * (∫ t in (0 : ℝ)..1, T t (0, Complex.reCLM)) +
      ell Complex.I * (∫ t in (0 : ℝ)..1, T t (0, Complex.imCLM)) +
      (q₁.1 - q₂.1) * (∫ t in (0 : ℝ)..1, T t (1, 0)) = _
  ring

theorem linearizedEquation_of_quasilinear_equations
    {O : Set ℂ} {h₁ h₂ : ℂ → ℝ} (hO : IsOpen O)
    (hh₁ : ContDiffOn ℝ ∞ h₁ O) (hh₂ : ContDiffOn ℝ ∞ h₂ O)
    (P : ℂ → (ℝ × (ℂ →L[ℝ] ℝ)) → (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) → ℝ)
    (A : ℂ → (ℝ × (ℂ →L[ℝ] ℝ)) → Matrix (Fin 2) (Fin 2) ℝ)
    (hAffine : ∀ y q K₁ K₂, P y q K₁ - P y q K₂ =
      ∑ i : Fin 2, ∑ j : Fin 2, A y q i j *
        (K₁ (![1, Complex.I] i) (![1, Complex.I] j) -
         K₂ (![1, Complex.I] i) (![1, Complex.I] j)))
    {D : Set (ℂ × (ℝ × (ℂ →L[ℝ] ℝ)))} (hD : IsOpen D)
    (hR : ContDiffOn ℝ ∞ (fun t : ℂ × (ℝ × (ℂ →L[ℝ] ℝ)) =>
      P t.1 t.2 (fderiv ℝ (fderiv ℝ h₂) t.1)) D)
    (hsegment : ∀ y ∈ O, ∀ t ∈ Icc (0 : ℝ) 1,
      (y, (1 - t) • (h₂ y, fderiv ℝ h₂ y) + t • (h₁ y, fderiv ℝ h₁ y)) ∈ D)
    {S : Set ℂ} (hSO : S ⊆ O)
    (hEq₁ : ∀ y ∈ S, P y (h₁ y, fderiv ℝ h₁ y) (fderiv ℝ (fderiv ℝ h₁) y) = 0)
    (hEq₂ : ∀ y ∈ S, P y (h₂ y, fderiv ℝ h₂ y) (fderiv ℝ (fderiv ℝ h₂) y) = 0) :
    let beta : ℂ → Fin 2 → ℝ := fun y i =>
      ∫ t in (0 : ℝ)..1, fderiv ℝ
        (fun q : ℝ × (ℂ →L[ℝ] ℝ) => P y q (fderiv ℝ (fderiv ℝ h₂) y))
        ((1 - t) • (h₂ y, fderiv ℝ h₂ y) + t • (h₁ y, fderiv ℝ h₁ y))
        (0, ![Complex.reCLM, Complex.imCLM] i)
    let c : ℂ → ℝ := fun y =>
      ∫ t in (0 : ℝ)..1, fderiv ℝ
        (fun q : ℝ × (ℂ →L[ℝ] ℝ) => P y q (fderiv ℝ (fderiv ℝ h₂) y))
        ((1 - t) • (h₂ y, fderiv ℝ h₂ y) + t • (h₁ y, fderiv ℝ h₁ y))
        (1, 0)
    (∀ i, ContDiffOn ℝ ∞ (fun y => beta y i) O) ∧ ContDiffOn ℝ ∞ c O ∧
      ∀ y ∈ S,
        (∑ i : Fin 2, ∑ j : Fin 2, A y (h₁ y, fderiv ℝ h₁ y) i j *
          fderiv ℝ (fderiv ℝ (h₁ - h₂)) y (![1, Complex.I] i) (![1, Complex.I] j)) +
        (∑ i : Fin 2, beta y i * fderiv ℝ (h₁ - h₂) y (![1, Complex.I] i)) +
        c y * (h₁ - h₂) y = 0 := by
  let w : ℂ → ℝ := fun y => h₁ y - h₂ y
  let J₁ : ℂ → GraphJet := fun y => (h₁ y, fderiv ℝ h₁ y)
  let J₂ : ℂ → GraphJet := fun y => (h₂ y, fderiv ℝ h₂ y)
  let J : ℂ → ℝ → GraphJet := fun y t => (1 - t) • J₂ y + t • J₁ y
  let R : ℂ → GraphJet → ℝ := fun y q => P y q (fderiv ℝ (fderiv ℝ h₂) y)
  let beta : ℂ → Fin 2 → ℝ := fun y i =>
    ∫ t in (0 : ℝ)..1, fderiv ℝ (R y) (J y t) (0, ![Complex.reCLM, Complex.imCLM] i)
  let c : ℂ → ℝ := fun y => ∫ t in (0 : ℝ)..1, fderiv ℝ (R y) (J y t) (1, 0)
  have hJ₁ : ContDiffOn ℝ ∞ J₁ O :=
    hh₁.prodMk (hh₁.fderiv_of_isOpen (m := ∞) hO (by simp))
  have hJ₂ : ContDiffOn ℝ ∞ J₂ O :=
    hh₂.prodMk (hh₂.fderiv_of_isOpen (m := ∞) hO (by simp))
  have hbeta (i : Fin 2) : ContDiffOn ℝ ∞ (fun y => beta y i) O :=
    graph_jet_integral_smooth hO hD hR hJ₁ hJ₂ hsegment (0, ![Complex.reCLM, Complex.imCLM] i)
  have hc : ContDiffOn ℝ ∞ c O :=
    graph_jet_integral_smooth hO hD hR hJ₁ hJ₂ hsegment (1, 0)
  refine ⟨hbeta, hc, ?_⟩
  intro y hyS
  have hy := hSO hyS
  have hDw (q : ℂ) (hq : q ∈ O) :
      fderiv ℝ w q = fderiv ℝ h₁ q - fderiv ℝ h₂ q :=
    fderiv_sub ((hh₁.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp))
      ((hh₂.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp))
  have hD2w : fderiv ℝ (fderiv ℝ w) y =
      fderiv ℝ (fderiv ℝ h₁) y - fderiv ℝ (fderiv ℝ h₂) y := by
    have hn : fderiv ℝ w =ᶠ[𝓝 y] fun q => fderiv ℝ h₁ q - fderiv ℝ h₂ q := by
      filter_upwards [hO.mem_nhds hy] with q hq using hDw q hq
    rw [hn.fderiv_eq]
    exact fderiv_sub
      (((hh₁.fderiv_of_isOpen (m := ∞) hO (by simp)).contDiffAt (hO.mem_nhds hy)).differentiableAt
        (by simp))
      (((hh₂.fderiv_of_isOpen (m := ∞) hO (by simp)).contDiffAt (hO.mem_nhds hy)).differentiableAt
        (by simp))
  have hdiff := graph_jet_difference_coefficients hD hR y (J₁ y) (J₂ y) (hsegment y hy)
  change R y (J₁ y) - R y (J₂ y) =
    (∑ i : Fin 2, beta y i * (fderiv ℝ h₁ y - fderiv ℝ h₂ y) (![1, Complex.I] i)) + c y * w y
      at hdiff
  rw [← hDw y hy] at hdiff
  have hsplitP : P y (J₁ y) (fderiv ℝ (fderiv ℝ h₁) y) - R y (J₁ y) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        A y (J₁ y) i j * fderiv ℝ (fderiv ℝ w) y (![1, Complex.I] i) (![1, Complex.I] j) := by
    rw [hD2w]
    exact hAffine y (J₁ y) _ _
  have hzero₁ : P y (J₁ y) (fderiv ℝ (fderiv ℝ h₁) y) = 0 := hEq₁ y hyS
  have hzero₂ : R y (J₂ y) = 0 := hEq₂ y hyS
  change
    (∑ i : Fin 2, ∑ j : Fin 2, A y (J₁ y) i j *
      fderiv ℝ (fderiv ℝ w) y (![1, Complex.I] i) (![1, Complex.I] j)) +
    (∑ i : Fin 2, beta y i * fderiv ℝ w y (![1, Complex.I] i)) + c y * w y = 0
  linarith

end DifferentialGeometry.Analysis
