module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.FiniteIntegral

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter MeasureTheory
open scoped Topology ContDiff Interval

namespace DifferentialGeometry.Analysis

protected abbrev GraphJet := ℝ × (ℂ →L[ℝ] ℝ)

theorem graph_jet_partial_derivative
    {D : Set (ℂ × DifferentialGeometry.Analysis.GraphJet)} (hD : IsOpen D)
    {R : ℂ × DifferentialGeometry.Analysis.GraphJet → ℝ} (hR : ContDiffOn ℝ ∞ R D)
    {y : ℂ} {q : DifferentialGeometry.Analysis.GraphJet} (hq : (y, q) ∈ D) :
    fderiv ℝ (fun q' => R (y, q')) q =
      (fderiv ℝ R (y, q)).comp (ContinuousLinearMap.inr ℝ ℂ DifferentialGeometry.Analysis.GraphJet) := by
  have hp : HasFDerivAt (fun q' : DifferentialGeometry.Analysis.GraphJet => (y, q'))
      (ContinuousLinearMap.inr ℝ ℂ DifferentialGeometry.Analysis.GraphJet) q :=
    (hasFDerivAt_const y q).prodMk (hasFDerivAt_id q)
  exact (((hR.contDiffAt (hD.mem_nhds hq)).differentiableAt
    (by simp)).hasFDerivAt.comp q hp).fderiv

theorem graph_jet_integral_smooth
    {O : Set ℂ} (hO : IsOpen O) {D : Set (ℂ × DifferentialGeometry.Analysis.GraphJet)} (hD : IsOpen D)
    {R : ℂ × DifferentialGeometry.Analysis.GraphJet → ℝ} (hR : ContDiffOn ℝ ∞ R D)
    {J₁ J₂ : ℂ → DifferentialGeometry.Analysis.GraphJet}
    (hJ₁ : ContDiffOn ℝ ∞ J₁ O) (hJ₂ : ContDiffOn ℝ ∞ J₂ O)
    (hsegment : ∀ y ∈ O, ∀ t ∈ Icc (0 : ℝ) 1,
      (y, (1 - t) • J₂ y + t • J₁ y) ∈ D) (v : DifferentialGeometry.Analysis.GraphJet) :
    ContDiffOn ℝ ∞ (fun y => ∫ t in (0 : ℝ)..1,
      fderiv ℝ (fun q => R (y, q)) ((1 - t) • J₂ y + t • J₁ y) v) O := by
  let K : ℂ × ℝ → ℂ × DifferentialGeometry.Analysis.GraphJet :=
    fun t => (t.1, (1 - t.2) • J₂ t.1 + t.2 • J₁ t.1)
  let Ω : Set (ℂ × ℝ) := (O ×ˢ univ) ∩ K ⁻¹' D
  have hK : ContDiffOn ℝ ∞ K (O ×ˢ univ) :=
    contDiffOn_fst.prodMk (((contDiffOn_const.sub contDiffOn_snd).smul
      (hJ₂.comp contDiffOn_fst Set.mapsTo_fst_prod)).add
      (contDiffOn_snd.smul (hJ₁.comp contDiffOn_fst (fun _ h => h.1))))
  have hΩ : IsOpen Ω := hK.continuousOn.isOpen_inter_preimage
    (hO.prod isOpen_univ) hD
  have hsub : O ×ˢ Icc (0 : ℝ) 1 ⊆ Ω := by
    intro t ht
    exact ⟨⟨ht.1, mem_univ _⟩, hsegment t.1 ht.1 t.2 ht.2⟩
  let DR : ℂ × DifferentialGeometry.Analysis.GraphJet → DifferentialGeometry.Analysis.GraphJet →L[ℝ] ℝ :=
    fun t => (fderiv ℝ R t).comp (ContinuousLinearMap.inr ℝ ℂ DifferentialGeometry.Analysis.GraphJet)
  have hDR : ContDiffOn ℝ ∞ DR D :=
    (hR.fderiv_of_isOpen (m := ∞) hD (by simp)).clm_comp contDiffOn_const
  have hIntegrand : ContDiffOn ℝ ∞ (fun t => DR (K t) v) Ω :=
    (hDR.comp (hK.mono inter_subset_left) (fun _ h => h.2)).clm_apply contDiffOn_const
  have hIntegral := DifferentialGeometry.Analysis.Integration.Measure.Parametric.contDiffOn_integral_subtype_of_isCompact
    (⊤ : ℕ∞) isCompact_Icc (volume : Measure (Icc (0 : ℝ) 1)) hO hΩ hsub hIntegrand
  apply hIntegral.congr
  intro y hy
  rw [integral_subtype measurableSet_Icc (fun t : ℝ => DR (K (y, t)) v),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
  exact congrArg (fun T : DifferentialGeometry.Analysis.GraphJet →L[ℝ] ℝ => T v)
    (graph_jet_partial_derivative hD hR (hsegment y hy t ht'))

private theorem graph_jet_integral_difference
    {D : Set (ℂ × DifferentialGeometry.Analysis.GraphJet)} (hD : IsOpen D)
    {R : ℂ × DifferentialGeometry.Analysis.GraphJet → ℝ} (hR : ContDiffOn ℝ ∞ R D)
    (y : ℂ) (q₁ q₂ : DifferentialGeometry.Analysis.GraphJet)
    (hsegment : ∀ t ∈ Icc (0 : ℝ) 1, (y, (1 - t) • q₂ + t • q₁) ∈ D) :
    R (y, q₁) - R (y, q₂) =
      ∫ t in (0 : ℝ)..1,
        fderiv ℝ (fun q => R (y, q)) ((1 - t) • q₂ + t • q₁) (q₁ - q₂) := by
  let J : ℝ → DifferentialGeometry.Analysis.GraphJet := fun t => (1 - t) • q₂ + t • q₁
  have hJ (t : ℝ) : HasDerivAt J (q₁ - q₂) t := by
    have hd : HasDerivAt (fun x : ℝ => (1 - x) • q₂ + x • q₁)
        ((0 - 1 : ℝ) • q₂ + (1 : ℝ) • q₁) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const q₂).add
        ((hasDerivAt_id t).smul_const q₁)
    exact hd.congr_deriv (by rw [zero_sub, neg_one_smul, one_smul, sub_eq_add_neg, add_comm])
  have hDR : ContinuousOn (fun t =>
      (fderiv ℝ R (y, J t)) (0, q₁ - q₂)) (Icc (0 : ℝ) 1) :=
    (((hR.fderiv_of_isOpen (m := ∞) hD (by simp)).continuousOn.comp
      (continuousOn_const.prodMk (by fun_prop))
      (fun t ht => hsegment t ht)).clm_apply continuousOn_const)
  have hderiv (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t => R (y, J t))
        ((fderiv ℝ R (y, J t)) (0, q₁ - q₂)) t := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
    have hd := ((hR.contDiffAt (hD.mem_nhds (hsegment t ht'))).differentiableAt
      (by simp)).hasFDerivAt
    exact hd.comp_hasDerivAt t ((hasDerivAt_const t y).prodMk (hJ t))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by simpa using hDR : ContinuousOn (fun t =>
      (fderiv ℝ R (y, J t)) (0, q₁ - q₂)) (uIcc (0 : ℝ) 1)).intervalIntegrable)
  have hend : R (y, q₁) - R (y, q₂) =
      ∫ t in (0 : ℝ)..1, (fderiv ℝ R (y, J t)) (0, q₁ - q₂) := by
    simpa only [J, sub_self, zero_smul, one_smul, zero_add, sub_zero, add_zero]
      using hFTC.symm
  rw [hend]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa using ht
  exact (congrArg (fun T : DifferentialGeometry.Analysis.GraphJet →L[ℝ] ℝ => T (q₁ - q₂))
    (graph_jet_partial_derivative hD hR (hsegment t ht'))).symm

theorem graph_jet_segment_integrable
    {D : Set (ℂ × DifferentialGeometry.Analysis.GraphJet)} (hD : IsOpen D)
    {R : ℂ × DifferentialGeometry.Analysis.GraphJet → ℝ} (hR : ContDiffOn ℝ ∞ R D)
    (y : ℂ) (q₁ q₂ : DifferentialGeometry.Analysis.GraphJet)
    (hsegment : ∀ t ∈ Icc (0 : ℝ) 1, (y, (1 - t) • q₂ + t • q₁) ∈ D)
    (v : DifferentialGeometry.Analysis.GraphJet) :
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
    exact congrArg (fun T : DifferentialGeometry.Analysis.GraphJet →L[ℝ] ℝ => T v)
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

theorem graph_jet_difference_coefficients
    {D : Set (ℂ × DifferentialGeometry.Analysis.GraphJet)} (hD : IsOpen D)
    {R : ℂ × DifferentialGeometry.Analysis.GraphJet → ℝ} (hR : ContDiffOn ℝ ∞ R D)
    (y : ℂ) (q₁ q₂ : DifferentialGeometry.Analysis.GraphJet)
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
  let T : ℝ → DifferentialGeometry.Analysis.GraphJet →L[ℝ] ℝ := fun t =>
    fderiv ℝ (fun q => R (y, q)) ((1 - t) • q₂ + t • q₁)
  have hpoint (t : ℝ) : T t (q₁ - q₂) =
      ell 1 * T t (0, Complex.reCLM) + ell Complex.I * T t (0, Complex.imCLM) +
        (q₁.1 - q₂.1) * T t (1, 0) := by
    rw [hdelta]
    simp only [map_add, map_smul, smul_eq_mul]
  have hi (v : DifferentialGeometry.Analysis.GraphJet) : IntervalIntegrable (fun t => T t v) volume 0 1 :=
    graph_jet_segment_integrable hD hR y q₁ q₂ hsegment v
  rw [graph_jet_integral_difference hD hR y q₁ q₂ hsegment]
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

theorem exists_linearized_quasilinear_equation
    {O : Set ℂ} (hO : IsOpen O) {h₁ h₂ : ℂ → ℝ}
    (hh₁ : ContDiffOn ℝ ∞ h₁ O) (hh₂ : ContDiffOn ℝ ∞ h₂ O)
    (P : ℂ → (ℝ × (ℂ →L[ℝ] ℝ)) → (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) → ℝ)
    (A : ℂ → (ℝ × (ℂ →L[ℝ] ℝ)) → Matrix (Fin 2) (Fin 2) ℝ)
    (hAffine : ∀ y q K₁ K₂, P y q K₁ - P y q K₂ =
      ∑ i : Fin 2, ∑ j : Fin 2, A y q i j *
        (K₁ (![1, Complex.I] i) (![1, Complex.I] j) -
          K₂ (![1, Complex.I] i) (![1, Complex.I] j)))
    {D : Set (ℂ × (ℝ × (ℂ →L[ℝ] ℝ)))} (hD : IsOpen D)
    (hR : ContDiffOn ℝ ∞
      (fun t : ℂ × (ℝ × (ℂ →L[ℝ] ℝ)) => P t.1 t.2 (fderiv ℝ (fderiv ℝ h₂) t.1)) D)
    (hsegment : ∀ y ∈ O, ∀ t ∈ Icc (0 : ℝ) 1,
      (y, (1 - t) • (h₂ y, fderiv ℝ h₂ y) + t • (h₁ y, fderiv ℝ h₁ y)) ∈ D)
    (hEq₁ : ∀ y ∈ O, P y (h₁ y, fderiv ℝ h₁ y) (fderiv ℝ (fderiv ℝ h₁) y) = 0)
    (hEq₂ : ∀ y ∈ O, P y (h₂ y, fderiv ℝ h₂ y) (fderiv ℝ (fderiv ℝ h₂) y) = 0) :
    let w : ℂ → ℝ := fun y => h₁ y - h₂ y
    let J₁ : ℂ → (ℝ × (ℂ →L[ℝ] ℝ)) := fun y => (h₁ y, fderiv ℝ h₁ y)
    let J₂ : ℂ → (ℝ × (ℂ →L[ℝ] ℝ)) := fun y => (h₂ y, fderiv ℝ h₂ y)
    let J : ℂ → ℝ → (ℝ × (ℂ →L[ℝ] ℝ)) := fun y t => (1 - t) • J₂ y + t • J₁ y
    let R : ℂ → (ℝ × (ℂ →L[ℝ] ℝ)) → ℝ := fun y q => P y q (fderiv ℝ (fderiv ℝ h₂) y)
    let beta : ℂ → Fin 2 → ℝ := fun y i =>
      ∫ t in (0 : ℝ)..1, fderiv ℝ (R y) (J y t) (0, ![Complex.reCLM, Complex.imCLM] i)
    let c : ℂ → ℝ := fun y => ∫ t in (0 : ℝ)..1, fderiv ℝ (R y) (J y t) (1, 0)
    (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun y => beta y i) O) ∧ ContDiffOn ℝ ∞ c O ∧
      ∀ y ∈ O,
        (∑ i : Fin 2, ∑ j : Fin 2,
          A y (J₁ y) i j * fderiv ℝ (fderiv ℝ w) y (![1, Complex.I] i) (![1, Complex.I] j)) +
          (∑ i : Fin 2, beta y i * fderiv ℝ w y (![1, Complex.I] i)) + c y * w y = 0 := by
  let w : ℂ → ℝ := fun y => h₁ y - h₂ y
  let J₁ : ℂ → DifferentialGeometry.Analysis.GraphJet := fun y => (h₁ y, fderiv ℝ h₁ y)
  let J₂ : ℂ → DifferentialGeometry.Analysis.GraphJet := fun y => (h₂ y, fderiv ℝ h₂ y)
  let J : ℂ → ℝ → DifferentialGeometry.Analysis.GraphJet := fun y t => (1 - t) • J₂ y + t • J₁ y
  let R : ℂ → DifferentialGeometry.Analysis.GraphJet → ℝ := fun y q => P y q (fderiv ℝ (fderiv ℝ h₂) y)
  let beta : ℂ → Fin 2 → ℝ := fun y i =>
    ∫ t in (0 : ℝ)..1, fderiv ℝ (R y) (J y t) (0, ![Complex.reCLM, Complex.imCLM] i)
  let c : ℂ → ℝ := fun y => ∫ t in (0 : ℝ)..1, fderiv ℝ (R y) (J y t) (1, 0)
  have hJ₁ : ContDiffOn ℝ ∞ J₁ O :=
    hh₁.prodMk (hh₁.fderiv_of_isOpen (m := ∞) hO (by simp))
  have hJ₂ : ContDiffOn ℝ ∞ J₂ O :=
    hh₂.prodMk (hh₂.fderiv_of_isOpen (m := ∞) hO (by simp))
  have hbeta (i : Fin 2) : ContDiffOn ℝ ∞ (fun y => beta y i) O := by
    with_reducible
      exact graph_jet_integral_smooth hO hD hR hJ₁ hJ₂ hsegment (0, ![Complex.reCLM, Complex.imCLM] i)
  have hc : ContDiffOn ℝ ∞ c O := by
    with_reducible
      exact graph_jet_integral_smooth hO hD hR hJ₁ hJ₂ hsegment (1, 0)
  refine ⟨hbeta, hc, ?_⟩
  intro y hy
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
  have : P y (J₁ y) (fderiv ℝ (fderiv ℝ h₁) y) - R y (J₁ y) =
      ∑ i : Fin 2, ∑ j : Fin 2,
        A y (J₁ y) i j * fderiv ℝ (fderiv ℝ w) y (![1, Complex.I] i) (![1, Complex.I] j) := by
    rw [hD2w]
    exact hAffine y (J₁ y) _ _
  have : P y (J₁ y) (fderiv ℝ (fderiv ℝ h₁) y) = 0 := hEq₁ y hy
  have : R y (J₂ y) = 0 := hEq₂ y hy
  linarith

end DifferentialGeometry.Analysis
