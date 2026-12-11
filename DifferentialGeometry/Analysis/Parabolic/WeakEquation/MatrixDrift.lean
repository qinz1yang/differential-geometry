module

public import DifferentialGeometry.Analysis.Calculus.Derivative.RankOneContraction
public import DifferentialGeometry.Analysis.Convex.SpacetimeUpperContact
public import DifferentialGeometry.Analysis.Integration.Integral.Prod

public section

section LipschitzProduct

open MeasureTheory Set Filter
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν : Measure ℝ} [IsFiniteMeasureOnCompacts ν]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]

private theorem integral_fderiv_prod_eq_neg_of_lipschitzWith
    {f h : ℝ × E → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hh : ContDiff ℝ 1 h) (hhc : HasCompactSupport h) (v : E) :
    Integrable (fun p => f p * fderiv ℝ h p (0, v)) (ν.prod μ) ∧
      Integrable (fun p => fderiv ℝ (fun x => f (p.1, x)) p.2 v * h p) (ν.prod μ) ∧
      (∫ p, f p * fderiv ℝ h p (0, v) ∂ν.prod μ) =
        -(∫ p, fderiv ℝ (fun x => f (p.1, x)) p.2 v * h p ∂ν.prod μ) := by
  have hf_slice (t : ℝ) : LipschitzWith L (fun x : E => f (t, x)) := by
    simpa only [Function.comp_def, mul_one] using
      hf.comp (LipschitzWith.prodMk_left t)
  have hd : Continuous (fun p => fderiv ℝ h p (0, v)) :=
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hleft : Integrable (fun p => f p * fderiv ℝ h p (0, v)) (ν.prod μ) :=
    (hf.continuous.mul hd).integrable_of_hasCompactSupport
      (hhc.fderiv_apply (𝕜 := ℝ) (0, v)).mul_left
  have hmeas : Measurable (fun p : ℝ × E =>
      fderiv ℝ (fun x => f (p.1, x)) p.2 v) :=
    measurable_fderiv_apply_const_with_param ℝ
      (f := fun t x => f (t, x)) hf.continuous v
  have hright : Integrable
      (fun p => fderiv ℝ (fun x => f (p.1, x)) p.2 v * h p) (ν.prod μ) := by
    apply ((hh.continuous.integrable_of_hasCompactSupport hhc).norm.const_mul
      ((L : ℝ) * ‖v‖)).mono'
        (hmeas.aestronglyMeasurable.mul hh.continuous.aestronglyMeasurable)
    filter_upwards with p
    change ‖fderiv ℝ (fun x => f (p.1, x)) p.2 v * h p‖ ≤
      (L : ℝ) * ‖v‖ * ‖h p‖
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact ((fderiv ℝ (fun x => f (p.1, x)) p.2).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right
        (norm_fderiv_le_of_lipschitz ℝ (hf_slice p.1)) (norm_nonneg v))
  refine ⟨hleft, hright, ?_⟩
  rw [hleft.integral_prod, hright.integral_prod, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with t
  have hs : ContDiff ℝ 1 (fun x : E => h (t, x)) :=
    hh.comp (contDiff_const.prodMk contDiff_id)
  have hsupport : tsupport (fun x : E => h (t, x)) ⊆ Prod.snd '' tsupport h := by
    intro x hx
    exact ⟨(t, x), tsupport_comp_subset_preimage
      (f := fun y : E => (t, y)) h (by fun_prop) hx, rfl⟩
  have hsc : HasCompactSupport (fun x : E => h (t, x)) :=
    IsCompact.of_isClosed_subset (hhc.image continuous_snd) (isClosed_tsupport _) hsupport
  obtain ⟨D, hsl⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsc hs one_ne_zero
  have hderiv (x : E) :
      fderiv ℝ (fun y : E => h (t, y)) x v = fderiv ℝ h (t, x) (0, v) := by
    have hcomp := (hh.differentiable one_ne_zero (t, x)).hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    exact congrArg (fun A => A v) hcomp.fderiv
  have hline (x : E) :
      lineDeriv ℝ (fun y : E => h (t, y)) x (-v) * f (t, x) =
        -(f (t, x) * fderiv ℝ h (t, x) (0, v)) := by
    rw [(hs.differentiable one_ne_zero x).lineDeriv_eq_fderiv, map_neg, hderiv]
    ring
  have hdf :
      (∫ x, fderiv ℝ (fun y => f (t, y)) x v * h (t, x) ∂μ) =
        ∫ x, lineDeriv ℝ (fun y => f (t, y)) x v * h (t, x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [(hf_slice t).ae_differentiableAt (μ := μ)] with x hx
    rw [hx.lineDeriv_eq_fderiv]
  have hibp := (hf_slice t).integral_lineDeriv_mul_eq (μ := μ) hsl hsc v
  simp_rw [hline] at hibp
  rw [integral_neg] at hibp
  have heq := hdf.trans hibp
  calc
    (∫ x, f (t, x) * fderiv ℝ h (t, x) (0, v) ∂μ) =
        -(-(∫ x, f (t, x) * fderiv ℝ h (t, x) (0, v) ∂μ)) := (neg_neg _).symm
    _ = -(∫ x, fderiv ℝ (fun y => f (t, y)) x v * h (t, x) ∂μ) :=
      congrArg Neg.neg heq.symm

namespace LocallyLipschitzOn

theorem integral_fderiv_prod_eq_neg
    {W : Set (ℝ × E)} {f h : ℝ × E → ℝ}
    (hf : LocallyLipschitzOn W f) (hW : IsOpen W)
    (hh : ContDiff ℝ 1 h) (hhc : HasCompactSupport h)
    (hhs : tsupport h ⊆ W) (v : E) :
    Integrable (fun p => f p * fderiv ℝ h p (0, v)) (ν.prod μ) ∧
      Integrable (fun p => fderiv ℝ (fun x => f (p.1, x)) p.2 v * h p) (ν.prod μ) ∧
      (∫ p, f p * fderiv ℝ h p (0, v) ∂ν.prod μ) =
        -(∫ p, fderiv ℝ (fun x => f (p.1, x)) p.2 v * h p ∂ν.prod μ) := by
  obtain ⟨K, hK, hhK, hKW⟩ := exists_compact_between hhc hW hhs
  obtain ⟨L, hL⟩ := (hf.mono hKW).exists_lipschitzOnWith_of_compact hK
  obtain ⟨g, hg, hfg⟩ := hL.extend_real
  have heq {p : ℝ × E} (hp : p ∈ tsupport h) : f =ᶠ[𝓝 p] g :=
    hfg.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp (hhK hp))
  have hleft_eq :
      (fun p => g p * fderiv ℝ h p (0, v)) =
        (fun p => f p * fderiv ℝ h p (0, v)) := by
    funext p
    by_cases hp : p ∈ tsupport h
    · rw [(heq hp).self_of_nhds]
    · rw [fderiv_of_notMem_tsupport ℝ hp]
      simp only [zero_apply, mul_zero]
  have hright_eq :
      (fun p => fderiv ℝ (fun x => g (p.1, x)) p.2 v * h p) =
        (fun p => fderiv ℝ (fun x => f (p.1, x)) p.2 v * h p) := by
    funext p
    by_cases hp : p ∈ tsupport h
    · have hslice : (fun x => f (p.1, x)) =ᶠ[𝓝 p.2] (fun x => g (p.1, x)) :=
        (heq hp).comp_tendsto (continuousAt_const.prodMk continuousAt_id)
      rw [hslice.fderiv_eq]
    · rw [image_eq_zero_of_notMem_tsupport hp]
      simp only [mul_zero]
  simpa only [hleft_eq, hright_eq] using
    integral_fderiv_prod_eq_neg_of_lipschitzWith (ν := ν) (μ := μ) hg hh hhc v

end LocallyLipschitzOn

end LipschitzProduct

section RankOneDivergence

open scoped BigOperators Topology

namespace DifferentialGeometry.Analysis.Parabolic.WeakEquation

theorem sum_fderiv_mul_eq_of_rank_one_coefficients
    {𝕜 E ι κ : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]
    (e : Module.Basis ι 𝕜 E) (s : Finset κ) (a : κ → E → 𝕜) (v : κ → E)
    (C : ι → ι → E → 𝕜) (x : E) (df : E →L[𝕜] 𝕜)
    (ha : ∀ k ∈ s, DifferentiableAt 𝕜 (a k) x)
    (hC : ∀ i j, C i j =ᶠ[𝓝 x]
      fun y => ∑ k ∈ s, a k y * e.repr (v k) i * e.repr (v k) j) :
    (∑ i, ∑ j, fderiv 𝕜 (C i j) x (e i) * df (e j)) =
      ∑ k ∈ s, fderiv 𝕜 (a k) x (v k) * df (v k) := by
  have hderiv (i j : ι) (z : E) :
      fderiv 𝕜 (C i j) x z = ∑ k ∈ s,
        fderiv 𝕜 (a k) x z * e.repr (v k) i * e.repr (v k) j := by
    have hsum : HasFDerivAt
        (fun y => ∑ k ∈ s, a k y * e.repr (v k) i * e.repr (v k) j)
        (∑ k ∈ s, e.repr (v k) j •
          (e.repr (v k) i • fderiv 𝕜 (a k) x)) x := by
      exact HasFDerivAt.fun_sum fun k hk =>
        ((ha k hk).hasFDerivAt.mul_const (e.repr (v k) i)).mul_const
          (e.repr (v k) j)
    rw [(hsum.congr_of_eventuallyEq (hC i j)).fderiv]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hrepr (l : E →L[𝕜] 𝕜) (z : E) :
      (∑ i, e.repr z i * l (e i)) = l z := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg l (e.sum_repr z)
  calc
    (∑ i, ∑ j, fderiv 𝕜 (C i j) x (e i) * df (e j)) =
        ∑ i, ∑ j, ∑ k ∈ s,
          (fderiv 𝕜 (a k) x (e i) * e.repr (v k) i * e.repr (v k) j) *
            df (e j) := by
      simp_rw [hderiv, Finset.sum_mul]
    _ = ∑ k ∈ s, ∑ i, ∑ j,
        (fderiv 𝕜 (a k) x (e i) * e.repr (v k) i * e.repr (v k) j) *
          df (e j) := Finset.sum_comm_cycle
    _ = ∑ k ∈ s,
        (∑ i, e.repr (v k) i * fderiv 𝕜 (a k) x (e i)) *
          (∑ j, e.repr (v k) j * df (e j)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ k ∈ s, fderiv 𝕜 (a k) x (v k) * df (v k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hrepr, hrepr]

end DifferentialGeometry.Analysis.Parabolic.WeakEquation

end RankOneDivergence

section DirectionalDrift

noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace DifferentialGeometry.Analysis.Parabolic.WeakEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure ℝ} {μ : Measure E}
  [IsFiniteMeasureOnCompacts ν] [Measure.IsAddHaarMeasure μ]
  {κ : Type*} [Fintype κ] {f : ℝ × E → ℝ} {S : Set ℝ} {U : Set E}

private theorem contDiff_mul_of_tsupport_subset
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {W : Set P} (hW : IsOpen W) {a φ : P → ℝ}
    (ha : ContDiffOn ℝ 2 a W) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (hφW : tsupport φ ⊆ W) :
    ContDiff ℝ 2 (fun p => a p * φ p) := by
  obtain ⟨aExt, haExt, _, heq⟩ := exists_contDiff_compactSupport_extension_on_isCompact
    hφc.isCompact hW hφW ha
  have hproduct : (fun p => aExt p * φ p) = (fun p => a p * φ p) := by
    funext p
    by_cases hp : p ∈ tsupport φ
    · exact congrArg (fun z => z * φ p) (heq.self_of_nhdsSet hp)
    · simp only [image_eq_zero_of_notMem_tsupport hp, mul_zero]
  exact hproduct ▸ haExt.mul hφ

private theorem fderiv_mul_of_tsupport_subset
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {W : Set P} (hW : IsOpen W) {a φ : P → ℝ}
    (ha : ContDiffOn ℝ 2 a W) (hφ : ContDiff ℝ 2 φ)
    (hφW : tsupport φ ⊆ W) (p v : P) :
    fderiv ℝ (fun y => a y * φ y) p v =
      fderiv ℝ a p v * φ p + a p * fderiv ℝ φ p v := by
  by_cases hp : p ∈ tsupport φ
  · have had : DifferentiableAt ℝ a p :=
      ((ha p (hφW hp)).contDiffAt (hW.mem_nhds (hφW hp))).differentiableAt (by norm_num)
    rw [fderiv_fun_mul had (hφ.differentiable (by norm_num) p)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  · have hz : p ∉ tsupport (fun y => a y * φ y) :=
      fun h => hp (tsupport_mul_subset_right h)
    rw [fderiv_of_notMem_tsupport ℝ hz, fderiv_of_notMem_tsupport ℝ hp,
      image_eq_zero_of_notMem_tsupport hp]
    simp

omit [IsFiniteMeasureOnCompacts ν] [Measure.IsAddHaarMeasure μ] in
private theorem integrable_mul_compact_test
    {q w : ℝ × E → ℝ} (hq : LocallyIntegrableOn q (S ×ˢ U) (ν.prod μ))
    (hw : ContinuousOn w (S ×ˢ U)) (hwc : HasCompactSupport w)
    (hwU : tsupport w ⊆ S ×ˢ U) :
    Integrable (fun p => q p * w p) (ν.prod μ) := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((Function.support_mul_subset_right q w).trans (subset_tsupport w))).mp
  exact (hq.integrableOn_compact_subset hwU hwc.isCompact).mul_continuousOn
    (hw.mono hwU) hwc.isCompact

theorem integral_add_sum_spatial_derivative_mul_nonneg_of_ae_approximate_upper_contacts
    (hlip : LocallyLipschitzOn (S ×ˢ U) f)
    (hS : IsOpen S) (hU : IsOpen U) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - A x x / 2))
    (v : κ → E) (a : κ → ℝ × E → ℝ)
    (ha : ∀ k, ContDiffOn ℝ 2 (a k) (S ×ˢ U))
    (hanonneg : ∀ k, ∀ p ∈ S ×ˢ U, 0 ≤ a k p)
    (B : ℝ × E → ℝ) (hB : LocallyIntegrableOn B (S ×ˢ U) (ν.prod μ))
    (hcontact : ∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → ∀ ε : ℝ, 0 < ε → ∃ ψ : κ → ℝ → ℝ,
      (∀ k, ContDiffAt ℝ 2 (ψ k) 0) ∧
      (∀ k, ∀ᶠ t in 𝓝 0, f (p.1, p.2 + t • v k) ≤ ψ k t) ∧
      (∀ k, f p = ψ k 0) ∧
      (∑ k, a k p * deriv (deriv (ψ k)) 0) ≤ B p -
        (∑ k, fderiv ℝ (a k) p (0, v k) *
          fderiv ℝ (fun x => f (p.1, x)) p.2 (v k)) + ε)
    (φ : ℝ × E → ℝ) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ S ×ˢ U) (hφnonneg : ∀ p, 0 ≤ φ p) :
    0 ≤ ∫ p, B p * φ p + ∑ k, a k p *
      fderiv ℝ (fun x => f (p.1, x)) p.2 (v k) * fderiv ℝ φ p (0, v k) ∂ν.prod μ := by
  classical
  let d : κ → ℝ × E → ℝ := fun k p => fderiv ℝ (fun x => f (p.1, x)) p.2 (v k)
  let da : κ → ℝ × E → ℝ := fun k p => fderiv ℝ (a k) p (0, v k)
  let drift : ℝ × E → ℝ := fun p => ∑ k, da k p * d k p
  have hdint : ∀ k, LocallyIntegrableOn (d k) (S ×ˢ U) (ν.prod μ) := by
    intro k
    apply MeasureTheory.locallyIntegrableOn_of_integrable_mul_contDiff (n := 1) (hS.prod hU)
    intro θ hθ hθc hθU _
    exact (hlip.integral_fderiv_prod_eq_neg (hS.prod hU) hθ hθc hθU (v k)).2.1
  have hdacont : ∀ k, ContinuousOn (da k) (S ×ˢ U) := by
    intro k
    exact ((ha k).continuousOn_fderiv_of_isOpen (hS.prod hU) (by norm_num)).clm_apply
      continuousOn_const
  have hdrift : LocallyIntegrableOn drift (S ×ˢ U) (ν.prod μ) := by
    apply (locallyIntegrableOn_iff (hS.prod hU).isLocallyClosed).mpr
    intro K hKU hK
    apply integrable_finsetSum Finset.univ
    intro k _
    exact ((hdint k).continuousOn_mul (hdacont k)
      (hS.prod hU).isLocallyClosed).integrableOn_compact_subset hKU hK
  have hcmp := Analysis.Convex.integral_sum_spatial_second_derivative_le_of_ae_approximate_upper_contacts
    hlip.continuousOn hS hU A hf v a ha hanonneg (fun p => B p - drift p)
    (hB.sub hdrift) hcontact φ hφ hφc hφU hφnonneg
  let w : κ → ℝ × E → ℝ := fun k p => a k p * φ p
  have hw : ∀ k, ContDiff ℝ 2 (w k) := fun k =>
    contDiff_mul_of_tsupport_subset (hS.prod hU) (ha k) hφ hφc hφU
  have hwc : ∀ k, HasCompactSupport (w k) := fun _ => hφc.mul_left
  have hwU : ∀ k, tsupport (w k) ⊆ S ×ˢ U :=
    fun _ => tsupport_mul_subset_right.trans hφU
  let dw : κ → ℝ × E → ℝ := fun k p => fderiv ℝ (w k) p (0, v k)
  have hdw : ∀ k, ContDiff ℝ 1 (dw k) := fun k =>
    ((hw k).fderiv_right (by norm_num)).clm_apply contDiff_const
  have hdwc : ∀ k, HasCompactSupport (dw k) := fun k =>
    (hwc k).fderiv_apply ℝ (0, v k)
  have hdwU : ∀ k, tsupport (dw k) ⊆ S ×ˢ U := fun k =>
    (tsupport_fderiv_apply_subset ℝ (0, v k)).trans (hwU k)
  have hibp (k) := hlip.integral_fderiv_prod_eq_neg (ν := ν) (μ := μ) (hS.prod hU)
    (hdw k) (hdwc k) (hdwU k) (v k)
  have hpair (k) : (∫ p, f p * fderiv ℝ (dw k) p (0, v k) ∂ν.prod μ) =
      -(∫ p, d k p * dw k p ∂ν.prod μ) := (hibp k).2.2
  have hdweq (k) (p) : dw k p = da k p * φ p + a k p * fderiv ℝ φ p (0, v k) :=
    fderiv_mul_of_tsupport_subset (hS.prod hU) (ha k) hφ hφU p (0, v k)
  let flux : ℝ × E → ℝ := fun p => ∑ k, a k p * d k p * fderiv ℝ φ p (0, v k)
  have hfluxint : Integrable flux (ν.prod μ) := by
    apply integrable_finsetSum Finset.univ
    intro k _
    have hwgt : ContinuousOn (fun p => a k p * fderiv ℝ φ p (0, v k)) (S ×ˢ U) :=
      (ha k).continuousOn.mul
        ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).continuousOn
    have hi := integrable_mul_compact_test (hdint k) hwgt
      ((hφc.fderiv_apply ℝ (0, v k)).mul_left)
      (tsupport_mul_subset_right.trans
        ((tsupport_fderiv_apply_subset ℝ (0, v k)).trans hφU))
    apply hi.congr
    exact Eventually.of_forall fun p => by dsimp [d]; ring
  have hBint : Integrable (fun p => B p * φ p) (ν.prod μ) :=
    integrable_mul_compact_test hB hφ.continuous.continuousOn hφc hφU
  have hdriftint : Integrable (fun p => drift p * φ p) (ν.prod μ) :=
    integrable_mul_compact_test hdrift hφ.continuous.continuousOn hφc hφU
  have hleft : (∫ p, f p * ∑ k, fderiv ℝ (dw k) p (0, v k) ∂ν.prod μ) =
      -((∫ p, drift p * φ p ∂ν.prod μ) + ∫ p, flux p ∂ν.prod μ) := by
    calc
      _ = ∑ k, ∫ p, f p * fderiv ℝ (dw k) p (0, v k) ∂ν.prod μ := by
        simp_rw [Finset.mul_sum]
        exact integral_finsetSum Finset.univ fun k _ => (hibp k).1
      _ = -(∑ k, ∫ p, d k p * dw k p ∂ν.prod μ) := by
        simp only [hpair, Finset.sum_neg_distrib]
      _ = -(∫ p, ∑ k, d k p * dw k p ∂ν.prod μ) := by
        rw [integral_finsetSum Finset.univ fun k _ => (hibp k).2.1]
      _ = -(∫ p, drift p * φ p + flux p ∂ν.prod μ) := by
        congr 1
        apply integral_congr_ae
        apply Eventually.of_forall
        intro p
        dsimp only [drift, flux]
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [hdweq]
        ring
      _ = _ := by rw [integral_add hdriftint hfluxint]
  have hright : (∫ p, (B p - drift p) * φ p ∂ν.prod μ) =
      (∫ p, B p * φ p ∂ν.prod μ) - ∫ p, drift p * φ p ∂ν.prod μ := by
    simp_rw [sub_mul]
    exact integral_sub hBint hdriftint
  change (∫ p, f p * ∑ k, fderiv ℝ (dw k) p (0, v k) ∂ν.prod μ) ≤
    ∫ p, (B p - drift p) * φ p ∂ν.prod μ at hcmp
  rw [hleft, hright] at hcmp
  change 0 ≤ ∫ p, B p * φ p + flux p ∂ν.prod μ
  rw [integral_add hBint hfluxint]
  linarith

end DifferentialGeometry.Analysis.Parabolic.WeakEquation

end

end DirectionalDrift

noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace DifferentialGeometry.Analysis.Parabolic.WeakEquation

theorem integral_add_matrix_spatial_derivative_mul_nonneg_of_ae_approximate_upper_contacts
    {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι] [Fintype κ]
    {ν : Measure ℝ} {μ : Measure E} [IsFiniteMeasureOnCompacts ν] [Measure.IsAddHaarMeasure μ]
    {f : ℝ × E → ℝ} {J : Set ℝ} {V : Set E}
    (hlip : LocallyLipschitzOn (J ×ˢ V) f) (hJ : IsOpen J) (hV : IsOpen V)
    (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hconc : ∀ s ∈ J, ConcaveOn ℝ V (fun z => f (s, z) - A z z / 2))
    (e : Module.Basis ι ℝ E) (v : κ → E) (w : κ → ℝ × E → ℝ)
    (hw : ∀ j, ContDiffOn ℝ 2 (w j) (J ×ˢ V))
    (hwn : ∀ j, ∀ p ∈ J ×ˢ V, 0 ≤ w j p)
    (C : ι → ι → ℝ × E → ℝ)
    (hC : ∀ p ∈ J ×ˢ V, ∀ i j,
      C i j p = ∑ m, w m p * e.repr (v m) i * e.repr (v m) j)
    (B : ℝ × E → ℝ) (hB : LocallyIntegrableOn B (J ×ˢ V) (ν.prod μ))
    (hcontact : ∀ᵐ p ∂ν.prod μ, p ∈ J ×ˢ V → ∀ ε : ℝ, 0 < ε →
      ∃ ψ : κ → ℝ → ℝ, (∀ j, ContDiffAt ℝ 2 (ψ j) 0) ∧
        (∀ j, ∀ᶠ t in 𝓝 0, f (p.1, p.2 + t • v j) ≤ ψ j t) ∧
        (∀ j, f p = ψ j 0) ∧
        (∑ j, w j p * deriv (deriv (ψ j)) 0) ≤ B p -
          (∑ ij : ι × ι, fderiv ℝ (fun z => C ij.1 ij.2 (p.1, z)) p.2 (e ij.1) *
            fderiv ℝ (fun z => f (p.1, z)) p.2 (e ij.2)) + ε)
    (φ : ℝ × E → ℝ) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφV : tsupport φ ⊆ J ×ˢ V) (hφn : ∀ p, 0 ≤ φ p) :
    0 ≤ ∫ p, B p * φ p + ∑ ij : ι × ι, C ij.1 ij.2 p *
      fderiv ℝ (fun z => f (p.1, z)) p.2 (e ij.1) *
        fderiv ℝ φ p (0, e ij.2) ∂ν.prod μ := by
  classical
  have hcontact' : ∀ᵐ p ∂ν.prod μ, p ∈ J ×ˢ V → ∀ ε : ℝ, 0 < ε →
      ∃ ψ : κ → ℝ → ℝ, (∀ j, ContDiffAt ℝ 2 (ψ j) 0) ∧
        (∀ j, ∀ᶠ t in 𝓝 0, f (p.1, p.2 + t • v j) ≤ ψ j t) ∧
        (∀ j, f p = ψ j 0) ∧
        (∑ j, w j p * deriv (deriv (ψ j)) 0) ≤ B p -
          (∑ j, fderiv ℝ (w j) p (0, v j) *
            fderiv ℝ (fun z => f (p.1, z)) p.2 (v j)) + ε := by
    filter_upwards [hcontact] with p hp hpJV ε hε
    obtain ⟨ψ, hψ, hu, heq, hb⟩ := hp hpJV ε hε
    have hslice : DifferentiableAt ℝ (fun z : E => (p.1, z)) p.2 :=
      (differentiableAt_const p.1).prodMk differentiableAt_id
    have hwd (j : κ) : DifferentiableAt ℝ (w j) p :=
      ((hw j p hpJV).contDiffAt ((hJ.prod hV).mem_nhds hpJV)).differentiableAt
        (by norm_num)
    have hws (j : κ) : DifferentiableAt ℝ (fun z => w j (p.1, z)) p.2 := by
      simpa only [Function.comp_def] using
        DifferentiableAt.comp (𝕜 := ℝ) (g := w j) (f := fun z : E => (p.1, z))
          p.2 (hwd j) hslice
    have hwder (j : κ) (z : E) :
        fderiv ℝ (fun u => w j (p.1, u)) p.2 z = fderiv ℝ (w j) p (0, z) := by
      have hcomp := HasFDerivAt.comp (𝕜 := ℝ)
        (g := w j) (f := fun z : E => (p.1, z)) p.2 (hwd j).hasFDerivAt
        ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
      exact congrArg (fun D => D z) hcomp.fderiv
    have hdiv := sum_fderiv_mul_eq_of_rank_one_coefficients
      e Finset.univ (fun j z => w j (p.1, z)) v (fun i j z => C i j (p.1, z))
      p.2 (fderiv ℝ (fun z => f (p.1, z)) p.2)
      (fun j _ => hws j) (fun i j => by
        filter_upwards [hV.mem_nhds hpJV.2] with z hz
        exact hC (p.1, z) ⟨hpJV.1, hz⟩ i j)
    simp only [hwder] at hdiv
    refine ⟨ψ, hψ, hu, heq, ?_⟩
    simpa only [Fintype.sum_prod_type, hdiv] using hb
  have hweak :=
    integral_add_sum_spatial_derivative_mul_nonneg_of_ae_approximate_upper_contacts
      hlip hJ hV A hconc v w hw hwn B hB hcontact' φ hφ hφc hφV hφn
  convert hweak using 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro p
  apply congrArg (fun z : ℝ => B p * φ p + z)
  by_cases hp : p ∈ tsupport φ
  · let df := fderiv ℝ (fun z => f (p.1, z)) p.2
    let dt : E →L[ℝ] ℝ := (fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ ℝ E)
    have hsum := ContinuousLinearMap.sum_mul_apply_diagonal_eq_sum_coordinates
      (df.smulRight dt) e Finset.univ (fun j => w j p) v (fun i j => C i j p)
      (fun i j => hC p (hφV hp) i j)
    simpa only [Fintype.sum_prod_type, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      df, dt, mul_assoc] using hsum.symm
  · rw [fderiv_of_notMem_tsupport ℝ hp]
    simp only [zero_apply, mul_zero, Finset.sum_const_zero]

end DifferentialGeometry.Analysis.Parabolic.WeakEquation
