module

public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Tactic.Module
public import DifferentialGeometry.Analysis.Convex.SecondDerivative
public import DifferentialGeometry.Analysis.Convex.IntegrableDirectionalDistribution
public import DifferentialGeometry.Analysis.Integration.Integral.LocalIntegrabilityTests
public import Mathlib.MeasureTheory.Integral.Prod
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.Integral.ProductComparison
public import DifferentialGeometry.Topology.Compactness.Product
public import Mathlib.RingTheory.Finiteness.Prod
public import DifferentialGeometry.Analysis.Calculus.SmoothExtension.Compact
public import Mathlib.Analysis.SpecificLimits.Basic
public import DifferentialGeometry.Analysis.Calculus.Derivative.UpperContact

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace DifferentialGeometry.Analysis.Calculus

theorem exists_measurable_directional_second_derivative_of_concave_sub_quadratic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {f : E → ℝ} {U : Set E} (hU : IsOpen U) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ConcaveOn ℝ U (fun x => f x - B x x / 2))
    (v : E) (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0) :
    ∃ q : E → ℝ, Measurable q ∧
      (∀ x, q x = limUnder atTop (fun n =>
        (U.indicator f (x + h n • v) - 2 * U.indicator f x +
          U.indicator f (x - h n • v)) / (h n) ^ 2)) ∧
      ∀ᵐ x ∂μ, x ∈ U →
        Tendsto (fun n => (f (x + h n • v) - 2 * f x + f (x - h n • v)) / (h n) ^ 2)
          atTop (𝓝 (q x)) := by
  classical
  let F : E → ℝ := U.indicator f
  let D : ℕ → E → ℝ := fun n x =>
    (F (x + h n • v) - 2 * F x + F (x - h n • v)) / (h n) ^ 2
  have hfcont : ContinuousOn f U := by
    have hpoly : Continuous (fun x : E => B x x / 2) := by fun_prop
    have hsum : ContinuousOn (fun x => (f x - B x x / 2) + B x x / 2) U :=
      (hf.continuousOn hU).add hpoly.continuousOn
    simpa only [sub_add_cancel] using hsum
  have hFmeas : Measurable F :=
    hfcont.measurable_piecewise continuousOn_const hU.measurableSet
  have hDmeas : ∀ n, Measurable (D n) := by
    intro n
    exact (((hFmeas.comp (continuous_id.add continuous_const).measurable).sub
      (measurable_const.mul hFmeas)).add
        (hFmeas.comp (continuous_id.sub continuous_const).measurable)).div_const _
  let good : Set E := Uᶜ ∪ {x | ∃ c, Tendsto (fun n => D n x) atTop (𝓝 c)}
  have hgood : MeasurableSet good :=
    hU.measurableSet.compl.union (MeasureTheory.measurableSet_exists_tendsto hDmeas)
  have hhne : Tendsto h atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh, Eventually.of_forall hne⟩
  have hgoodAE : ∀ᵐ x ∂μ, x ∈ good := by
    apply MeasureTheory.ae_mem_of_ae_add_linearMap_mem
      (LinearMap.toSpanSingleton ℝ E v) volume μ hgood
    intro a
    let line : ℝ →ᵃ[ℝ] E := AffineMap.lineMap a (a + v)
    have hline : ∀ t, line t = a + t • v := by
      intro t
      simp only [line, AffineMap.lineMap_apply_module', add_sub_cancel_left]
      exact add_comm _ _
    have hlinecont : Continuous line := by
      have heq : (line : ℝ → E) = fun t => a + t • v := funext hline
      rw [heq]
      fun_prop
    let g : ℝ → ℝ := fun t => f (line t) - B (line t) (line t) / 2
    have hg : ConcaveOn ℝ (line ⁻¹' U) g := hf.comp_affineMap line
    have hlineU : IsOpen (line ⁻¹' U) := hU.preimage hlinecont
    filter_upwards [hg.ae_tendsto_second_central_difference hlineU] with t ht
    change a + t • v ∈ good
    by_cases htU : a + t • v ∈ U
    · apply Or.inr
      have htline : t ∈ line ⁻¹' U := by simpa only [mem_preimage, hline] using htU
      have hlim := ((ht htline).comp hhne).add_const (B v v)
      refine ⟨_, hlim.congr' ?_⟩
      have hpU : ∀ᶠ n in atTop, a + t • v + h n • v ∈ U := by
        have hp : Tendsto (fun n => a + t • v + h n • v) atTop (𝓝 (a + t • v)) := by
          simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (hh.smul_const v)
        exact hp.eventually (hU.mem_nhds htU)
      have hmU : ∀ᶠ n in atTop, a + t • v - h n • v ∈ U := by
        have hm : Tendsto (fun n => a + t • v - h n • v) atTop (𝓝 (a + t • v)) := by
          simpa only [zero_smul, sub_zero] using tendsto_const_nhds.sub (hh.smul_const v)
        exact hm.eventually (hU.mem_nhds htU)
      filter_upwards [hpU, hmU] with n hnP hnM
      have hp : a + (t + h n) • v = a + t • v + h n • v := by module
      have hm : a + (t - h n) • v = a + t • v - h n • v := by module
      dsimp only [D, F, g, Function.comp_def]
      simp only [hline, hp, hm, indicator_of_mem hnP, indicator_of_mem hnM,
        indicator_of_mem htU, map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply,
        smul_eq_mul]
      field_simp [hne n]
      ring
    · exact Or.inl htU
  let q : E → ℝ := fun x => limUnder atTop (fun n => D n x)
  have hqmeas : Measurable q :=
    (StronglyMeasurable.limUnder (fun n => (hDmeas n).stronglyMeasurable)).measurable
  refine ⟨q, hqmeas, fun _ => rfl, ?_⟩
  filter_upwards [hgoodAE] with x hx
  intro hxU
  have hxconv : ∃ c, Tendsto (fun n => D n x) atTop (𝓝 c) := hx.resolve_left (not_not.mpr hxU)
  have hlim : Tendsto (fun n => D n x) atTop (𝓝 (q x)) := tendsto_nhds_limUnder hxconv
  apply hlim.congr'
  have hpU : ∀ᶠ n in atTop, x + h n • v ∈ U := by
    have hp : Tendsto (fun n => x + h n • v) atTop (𝓝 x) := by
      simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (hh.smul_const v)
    exact hp.eventually (hU.mem_nhds hxU)
  have hmU : ∀ᶠ n in atTop, x - h n • v ∈ U := by
    have hm : Tendsto (fun n => x - h n • v) atTop (𝓝 x) := by
      simpa only [zero_smul, sub_zero] using tendsto_const_nhds.sub (hh.smul_const v)
    exact hm.eventually (hU.mem_nhds hxU)
  filter_upwards [hpU, hmU] with n hnP hnM
  simp only [D, F, indicator_of_mem hnP, indicator_of_mem hnM, indicator_of_mem hxU]

theorem exists_locallyIntegrableOn_directional_second_derivative_of_concave_sub_quadratic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {f : E → ℝ} {U : Set E} (hU : IsOpen U) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ConcaveOn ℝ U (fun x => f x - B x x / 2))
    (v : E) (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0) :
    ∃ q : E → ℝ, Measurable q ∧ LocallyIntegrableOn q U μ ∧
      (∀ x, q x = limUnder atTop (fun n =>
        (U.indicator f (x + h n • v) - 2 * U.indicator f x +
          U.indicator f (x - h n • v)) / (h n) ^ 2)) ∧
      ∀ᵐ x ∂μ, x ∈ U →
        Tendsto (fun n => (f (x + h n • v) - 2 * f x + f (x - h n • v)) / (h n) ^ 2)
          atTop (𝓝 (q x)) := by
  obtain ⟨q, hqmeas, hqeq, hqdiff⟩ :=
    exists_measurable_directional_second_derivative_of_concave_sub_quadratic
      (μ := μ) hU B hf v h hh hne
  refine ⟨q, hqmeas, ?_, hqeq, hqdiff⟩
  apply MeasureTheory.locallyIntegrableOn_of_integrable_mul_contDiff (n := 2) hU
  intro φ hφ hφsupp hφU hφnonneg
  exact
    (integrable_mul_and_integral_mul_fderiv_fderiv_le_of_concaveOn_sub_quadratic
    B hf hU hφ hφsupp hφU hφnonneg v h hh hne hqdiff).1

theorem second_central_difference_le_of_concaveOn_sub_quadratic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U : Set E} (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ConcaveOn ℝ U (fun x => f x - B x x / 2))
    (x v : E) (r : ℝ) (hr : r ≠ 0) (hp : x + r • v ∈ U) (hm : x - r • v ∈ U) :
    (f (x + r • v) - 2 * f x + f (x - r • v)) / r ^ 2 ≤ B v v := by
  have hconc := hf.2 hp hm (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (x + r • v) + (1 / 2 : ℝ) • (x - r • v) = x := by
    module
  rw [hmid] at hconc
  simp only [smul_eq_mul, map_add, map_sub, map_smul,
    add_apply, sub_apply, smul_apply] at hconc
  apply (div_le_iff₀ (sq_pos_of_ne_zero hr)).mpr
  nlinarith [hconc]

theorem le_of_tendsto_second_central_difference_of_concaveOn_sub_quadratic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {U : Set E} (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ConcaveOn ℝ U (fun x => f x - B x x / 2)) (hU : IsOpen U)
    {x : E} (hx : x ∈ U) (v : E) (h : ℕ → ℝ)
    (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0) {q : ℝ}
    (hlim : Tendsto
      (fun n => (f (x + h n • v) - 2 * f x + f (x - h n • v)) / (h n) ^ 2)
      atTop (𝓝 q)) : q ≤ B v v := by
  apply le_of_tendsto hlim
  have hp : Tendsto (fun n => x + h n • v) atTop (𝓝 x) := by
    simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (hh.smul_const v)
  have hm : Tendsto (fun n => x - h n • v) atTop (𝓝 x) := by
    simpa only [zero_smul, sub_zero] using tendsto_const_nhds.sub (hh.smul_const v)
  filter_upwards [hp.eventually (hU.mem_nhds hx), hm.eventually (hU.mem_nhds hx)] with n hn hm
  exact second_central_difference_le_of_concaveOn_sub_quadratic
    B hf x v (h n) (hne n) hn hm

theorem exists_measurable_directional_second_derivative_prod_of_concave_sub_quadratic
    {T E : Type*} [MeasurableSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure T} {μ : Measure E}
    [Measure.IsAddHaarMeasure μ] {f : T × E → ℝ} {S : Set T} {U : Set E}
    (hfmeas : Measurable f) (hS : MeasurableSet S) (hU : IsOpen U)
    (B : T → E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - B t x x / 2))
    (v : E) (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0) :
    ∃ q : T × E → ℝ, Measurable q ∧
      (∀ p, q p = limUnder atTop (fun n =>
        (U.indicator (fun x => f (p.1, x)) (p.2 + h n • v) -
          2 * U.indicator (fun x => f (p.1, x)) p.2 +
          U.indicator (fun x => f (p.1, x)) (p.2 - h n • v)) / (h n) ^ 2)) ∧
      (∀ t ∈ S, ∀ᵐ x ∂μ, x ∈ U → Tendsto
        (fun n => (f (t, x + h n • v) - 2 * f (t, x) + f (t, x - h n • v)) /
          (h n) ^ 2) atTop (𝓝 (q (t, x)))) ∧
      (∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Tendsto
        (fun n => (f (p.1, p.2 + h n • v) - 2 * f p + f (p.1, p.2 - h n • v)) /
          (h n) ^ 2) atTop (𝓝 (q p))) ∧
      ∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → q p ≤ B p.1 v v := by
  classical
  let F : T × E → ℝ := (univ ×ˢ U).indicator f
  have hFmeas : Measurable F := hfmeas.indicator (MeasurableSet.univ.prod hU.measurableSet)
  let D : ℕ → T × E → ℝ := fun n p =>
    (F (p.1, p.2 + h n • v) - 2 * F p + F (p.1, p.2 - h n • v)) / (h n) ^ 2
  have hDmeas : ∀ n, Measurable (D n) := by
    intro n
    exact (((hFmeas.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub
      (measurable_const.mul hFmeas)).add
        (hFmeas.comp (measurable_fst.prodMk (measurable_snd.sub_const _)))).div_const _
  let q : T × E → ℝ := fun p => limUnder atTop (fun n => D n p)
  have hqmeas : Measurable q :=
    (StronglyMeasurable.limUnder fun n => (hDmeas n).stronglyMeasurable).measurable
  have hFslice : ∀ t x, F (t, x) = U.indicator (fun y => f (t, y)) x := by
    intro t x
    by_cases hx : x ∈ U <;> simp [F, hx]
  have hqeq : ∀ p, q p = limUnder atTop (fun n =>
      (U.indicator (fun x => f (p.1, x)) (p.2 + h n • v) -
        2 * U.indicator (fun x => f (p.1, x)) p.2 +
        U.indicator (fun x => f (p.1, x)) (p.2 - h n • v)) / (h n) ^ 2) := by
    intro p
    simp only [q, D, hFslice]
  have hslice : ∀ t ∈ S, ∀ᵐ x ∂μ, x ∈ U → Tendsto
      (fun n => (f (t, x + h n • v) - 2 * f (t, x) + f (t, x - h n • v)) /
        (h n) ^ 2) atTop (𝓝 (q (t, x))) := by
    intro t ht
    obtain ⟨q', _, _, hq'eq, hq'diff⟩ :=
      exists_locallyIntegrableOn_directional_second_derivative_of_concave_sub_quadratic
        (μ := μ) hU (B t) (hf t ht) v h hh hne
    have heq : ∀ x, q' x = q (t, x) := fun x => (hq'eq x).trans (hqeq (t, x)).symm
    simpa only [heq] using hq'diff
  have hrawmeas : ∀ n, Measurable (fun p : T × E =>
      (f (p.1, p.2 + h n • v) - 2 * f p + f (p.1, p.2 - h n • v)) / (h n) ^ 2) := by
    intro n
    exact (((hfmeas.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub
      (measurable_const.mul hfmeas)).add
        (hfmeas.comp (measurable_fst.prodMk (measurable_snd.sub_const _)))).div_const _
  have hprod : ∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Tendsto
      (fun n => (f (p.1, p.2 + h n • v) - 2 * f p + f (p.1, p.2 - h n • v)) /
        (h n) ^ 2) atTop (𝓝 (q p)) := by
    apply (Measure.ae_prod_iff_ae_ae ((hS.prod hU.measurableSet).imp
      (measurableSet_tendsto_fun hrawmeas hqmeas))).mpr
    apply Eventually.of_forall
    intro t
    by_cases ht : t ∈ S
    · filter_upwards [hslice t ht] with x hx using fun htx => hx htx.2
    · exact Eventually.of_forall fun x htx => (ht htx.1).elim
  refine ⟨q, hqmeas, hqeq, hslice, hprod, ?_⟩
  filter_upwards [hprod] with p hp
  intro hpSU
  exact le_of_tendsto_second_central_difference_of_concaveOn_sub_quadratic
    (B p.1) (hf p.1 hpSU.1) hU hpSU.2 v h hh hne (hp hpSU)

theorem integrable_mul_and_integral_mul_spatial_fderiv_fderiv_le_of_concaveOn_sub_quadratic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure ℝ} {μ : Measure E}
    [IsFiniteMeasureOnCompacts ν] [Measure.IsAddHaarMeasure μ]
    {f φ q : ℝ × E → ℝ} {S : Set ℝ} {U : Set E}
    (hfcont : ContinuousOn f (S ×ˢ U)) (hU : IsOpen U)
    (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - B x x / 2))
    (hqmeas : Measurable q) (hφ : ContDiff ℝ 2 φ) (hφsupp : HasCompactSupport φ)
    (hφSU : tsupport φ ⊆ S ×ˢ U) (hφnonneg : ∀ p, 0 ≤ φ p)
    (v : E) (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0)
    (hslice : ∀ t ∈ S, ∀ᵐ x ∂μ, x ∈ U → Tendsto
      (fun n => (f (t, x + h n • v) - 2 * f (t, x) + f (t, x - h n • v)) /
        (h n) ^ 2) atTop (𝓝 (q (t, x))))
    (hprod : ∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Tendsto
      (fun n => (f (p.1, p.2 + h n • v) - 2 * f p + f (p.1, p.2 - h n • v)) /
        (h n) ^ 2) atTop (𝓝 (q p))) :
    Integrable (fun p => q p * φ p) (ν.prod μ) ∧
      (∫ p, f p * fderiv ℝ (fun z => fderiv ℝ φ z (0, v)) p (0, v) ∂ν.prod μ) ≤
        ∫ p, q p * φ p ∂ν.prod μ := by
  let J : ℝ × E → ℝ := fun p =>
    fderiv ℝ (fun z => fderiv ℝ φ z (0, v)) p (0, v)
  have hD : ContDiff ℝ 1 (fun p => fderiv ℝ φ p (0, v)) :=
    (hφ.fderiv_right (by decide)).clm_apply contDiff_const
  have hJcont : Continuous J :=
    (hD.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hJsupp : HasCompactSupport J :=
    (hφsupp.fderiv_apply ℝ (0, v)).fderiv_apply ℝ (0, v)
  have hJφ : tsupport J ⊆ tsupport φ :=
    (tsupport_fderiv_apply_subset ℝ (0, v)).trans
      (tsupport_fderiv_apply_subset ℝ (0, v))
  have hHint : Integrable (fun p => f p * J p) (ν.prod μ) := by
    apply (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_right f J).trans (subset_tsupport J))).mp
    exact ContinuousOn.integrableOn_compact hJsupp.isCompact
      ((hfcont.mono (hJφ.trans hφSU)).mul hJcont.continuousOn)
  have hGint : Integrable (fun p => B v v * φ p) (ν.prod μ) :=
    (hφ.continuous.integrable_of_hasCompactSupport hφsupp).const_mul (B v v)
  have hφsliceU : ∀ t, tsupport (fun x => φ (t, x)) ⊆ U := by
    intro t x hx
    exact (hφSU (tsupport_comp_subset_preimage φ
      (continuous_const.prodMk continuous_id) hx)).2
  have hφzero : ∀ t, t ∉ S → ∀ x, φ (t, x) = 0 := by
    intro t ht x
    by_contra hx
    exact ht (hφSU (subset_tsupport φ hx)).1
  have hJzero : ∀ t, t ∉ S → ∀ x, J (t, x) = 0 := by
    intro t ht x
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    exact ht (hφSU (hJφ hx)).1
  have hresult : ∀ t ∈ S,
      Integrable (fun x => q (t, x) * φ (t, x)) μ ∧
      (∫ x, f (t, x) * J (t, x) ∂μ) ≤ ∫ x, q (t, x) * φ (t, x) ∂μ := by
    intro t ht
    have htφ : ContDiff ℝ 2 (fun x => φ (t, x)) := hφ.comp (contDiff_prodMk_right t)
    have hcmp := integrable_mul_and_integral_mul_fderiv_fderiv_le_of_concaveOn_sub_quadratic
      B (hf t ht) hU htφ (hφsupp.comp_prodMk_right t) (hφsliceU t)
      (fun x => hφnonneg (t, x)) v h hh hne (hslice t ht)
    simpa only [hφ.fderiv_fderiv_prodMk_right_apply, J] using hcmp
  have hFint : ∀ᵐ t ∂ν, Integrable (fun x => q (t, x) * φ (t, x)) μ := by
    apply Eventually.of_forall
    intro t
    by_cases ht : t ∈ S
    · exact (hresult t ht).1
    · simpa only [hφzero t ht, mul_zero] using
        (integrable_const_iff.mpr (Or.inl rfl) : Integrable (fun _ : E => (0 : ℝ)) μ)
  have hFle : ∀ᵐ p ∂ν.prod μ, q p * φ p ≤ B v v * φ p := by
    filter_upwards [hprod] with p hp
    by_cases hpφ : φ p = 0
    · simp only [hpφ, mul_zero, le_refl]
    have hpSU := hφSU (subset_tsupport φ hpφ)
    exact mul_le_mul_of_nonneg_right
      (le_of_tendsto_second_central_difference_of_concaveOn_sub_quadratic
        B (hf p.1 hpSU.1) hU hpSU.2 v h hh hne (hp hpSU)) (hφnonneg p)
  have hHle : ∀ᵐ t ∂ν,
      (∫ x, f (t, x) * J (t, x) ∂μ) ≤ ∫ x, q (t, x) * φ (t, x) ∂μ := by
    apply Eventually.of_forall
    intro t
    by_cases ht : t ∈ S
    · exact (hresult t ht).2
    · simp only [hφzero t ht, hJzero t ht, mul_zero, integral_zero, le_refl]
  exact MeasureTheory.integrable_prod_and_integral_le_of_fiber_integral_le
    (hqmeas.mul hφ.continuous.measurable).aestronglyMeasurable hGint hHint hFint hFle hHle

theorem exists_locallyIntegrableOn_directional_second_derivative_prod_of_concave_sub_quadratic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure ℝ} {μ : Measure E}
    [IsFiniteMeasureOnCompacts ν] [Measure.IsAddHaarMeasure μ]
    {f : ℝ × E → ℝ} {S : Set ℝ} {U : Set E}
    (hfcont : ContinuousOn f (S ×ˢ U))
    (hS : IsOpen S) (hU : IsOpen U) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - B x x / 2))
    (v : E) (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0) :
    ∃ q : ℝ × E → ℝ, Measurable q ∧ LocallyIntegrableOn q (S ×ˢ U) (ν.prod μ) ∧
      (∀ p, q p = limUnder atTop (fun n =>
        ((S ×ˢ U).indicator f (p.1, p.2 + h n • v) -
          2 * (S ×ˢ U).indicator f p +
          (S ×ˢ U).indicator f (p.1, p.2 - h n • v)) / (h n) ^ 2)) ∧
      (∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Tendsto
        (fun n => (f (p.1, p.2 + h n • v) - 2 * f p + f (p.1, p.2 - h n • v)) /
          (h n) ^ 2) atTop (𝓝 (q p))) ∧
      ∀ φ : ℝ × E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ S ×ˢ U →
        (∀ p, 0 ≤ φ p) →
        (∫ p, f p * fderiv ℝ (fun z => fderiv ℝ φ z (0, v)) p (0, v) ∂ν.prod μ) ≤
          ∫ p, q p * φ p ∂ν.prod μ := by
  classical
  let F : ℝ × E → ℝ := (S ×ˢ U).indicator f
  have hFmeas : Measurable F := by
    simpa only [Set.piecewise_eq_indicator, F] using
      (hfcont.measurable_piecewise (g := (0 : ℝ × E → ℝ))
        continuousOn_const (hS.prod hU).measurableSet)
  have hFconc : ∀ t ∈ S, ConcaveOn ℝ U (fun x => F (t, x) - B x x / 2) := by
    intro t ht
    apply (hf t ht).congr
    intro x hx
    simp only [F, indicator_of_mem (show (t, x) ∈ S ×ˢ U from ⟨ht, hx⟩)]
  obtain ⟨q, hqmeas, hqFeq, hsliceF, hprodF, _⟩ :=
    exists_measurable_directional_second_derivative_prod_of_concave_sub_quadratic
      (ν := ν) (μ := μ) hFmeas hS.measurableSet hU (fun _ => B) hFconc v h hh hne
  have hFind : ∀ t x, U.indicator (fun y => F (t, y)) x = F (t, x) := by
    intro t x
    by_cases hx : x ∈ U
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      exact (indicator_of_notMem (fun hp : (t, x) ∈ S ×ˢ U => hx hp.2) f).symm
  have hqeq : ∀ p, q p = limUnder atTop (fun n =>
      ((S ×ˢ U).indicator f (p.1, p.2 + h n • v) -
        2 * (S ×ˢ U).indicator f p +
        (S ×ˢ U).indicator f (p.1, p.2 - h n • v)) / (h n) ^ 2) := by
    intro p
    simpa only [hFind, F] using hqFeq p
  have hevent : ∀ p ∈ S ×ˢ U,
      (fun n => (F (p.1, p.2 + h n • v) - 2 * F p + F (p.1, p.2 - h n • v)) /
        (h n) ^ 2) =ᶠ[atTop]
      (fun n => (f (p.1, p.2 + h n • v) - 2 * f p + f (p.1, p.2 - h n • v)) /
        (h n) ^ 2) := by
    intro p hp
    have hp' : Tendsto (fun n => p.2 + h n • v) atTop (𝓝 p.2) := by
      simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (hh.smul_const v)
    have hm' : Tendsto (fun n => p.2 - h n • v) atTop (𝓝 p.2) := by
      simpa only [zero_smul, sub_zero] using tendsto_const_nhds.sub (hh.smul_const v)
    filter_upwards [hp'.eventually (hU.mem_nhds hp.2),
      hm'.eventually (hU.mem_nhds hp.2)] with n hn hm
    simp only [F, indicator_of_mem hp,
      indicator_of_mem (show (p.1, p.2 + h n • v) ∈ S ×ˢ U from ⟨hp.1, hn⟩),
      indicator_of_mem (show (p.1, p.2 - h n • v) ∈ S ×ˢ U from ⟨hp.1, hm⟩)]
  have hslice : ∀ t ∈ S, ∀ᵐ x ∂μ, x ∈ U → Tendsto
      (fun n => (f (t, x + h n • v) - 2 * f (t, x) + f (t, x - h n • v)) /
        (h n) ^ 2) atTop (𝓝 (q (t, x))) := by
    intro t ht
    filter_upwards [hsliceF t ht] with x hx
    intro hxU
    exact (hx hxU).congr' (hevent (t, x) ⟨ht, hxU⟩)
  have hprod : ∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Tendsto
      (fun n => (f (p.1, p.2 + h n • v) - 2 * f p + f (p.1, p.2 - h n • v)) /
        (h n) ^ 2) atTop (𝓝 (q p)) := by
    filter_upwards [hprodF] with p hp
    intro hpSU
    exact (hp hpSU).congr' (hevent p hpSU)
  have hcmp : ∀ φ : ℝ × E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ S ×ˢ U → (∀ p, 0 ≤ φ p) →
      Integrable (fun p => q p * φ p) (ν.prod μ) ∧
      (∫ p, f p * fderiv ℝ (fun z => fderiv ℝ φ z (0, v)) p (0, v) ∂ν.prod μ) ≤
        ∫ p, q p * φ p ∂ν.prod μ := by
    intro φ hφ hφsupp hφSU hφnonneg
    exact integrable_mul_and_integral_mul_spatial_fderiv_fderiv_le_of_concaveOn_sub_quadratic
      hfcont hU B hf hqmeas hφ hφsupp hφSU hφnonneg v h hh hne hslice hprod
  refine ⟨q, hqmeas, ?_, hqeq, hprod, ?_⟩
  · exact MeasureTheory.locallyIntegrableOn_of_integrable_mul_contDiff (n := 2) (hS.prod hU)
      (fun φ hφ hφsupp hφSU hφnonneg => (hcmp φ hφ hφsupp hφSU hφnonneg).1)
  · intro φ hφ hφsupp hφSU hφnonneg
    exact (hcmp φ hφ hφsupp hφSU hφnonneg).2

theorem exists_locallyIntegrableOn_weighted_directional_second_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure ℝ} {μ : Measure E}
    [IsFiniteMeasureOnCompacts ν] [Measure.IsAddHaarMeasure μ]
    {κ : Type*} [Fintype κ] {f : ℝ × E → ℝ} {S : Set ℝ} {U : Set E}
    (hfcont : ContinuousOn f (S ×ˢ U))
    (hS : IsOpen S) (hU : IsOpen U) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - A x x / 2))
    (v : κ → E) (a : κ → ℝ × E → ℝ) (ha : ∀ k, ContDiffOn ℝ 2 (a k) (S ×ˢ U))
    (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0) :
    ∃ Q : ℝ × E → ℝ, Measurable Q ∧ LocallyIntegrableOn Q (S ×ˢ U) (ν.prod μ) ∧
      (∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Tendsto
        (fun n => ∑ k, a k p *
          ((f (p.1, p.2 + h n • v k) - 2 * f p + f (p.1, p.2 - h n • v k)) /
            (h n) ^ 2)) atTop (𝓝 (Q p))) ∧
      ∀ φ : ℝ × E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ S ×ˢ U →
        (∀ p, 0 ≤ φ p) → (∀ k, ∀ p ∈ tsupport φ, 0 ≤ a k p) →
        (∫ p, f p * ∑ k, fderiv ℝ
          (fun z => fderiv ℝ (fun y => a k y * φ y) z (0, v k)) p (0, v k) ∂ν.prod μ) ≤
          ∫ p, Q p * φ p ∂ν.prod μ := by
  classical
  choose q hqmeas hqint hqeq hqdiff hqcmp using fun k =>
    exists_locallyIntegrableOn_directional_second_derivative_prod_of_concave_sub_quadratic
      (ν := ν) (μ := μ) hfcont hS hU A hf (v k) h hh hne
  let Q : ℝ × E → ℝ := (S ×ˢ U).indicator (fun p => ∑ k, a k p * q k p)
  have hameas : ∀ k, Measurable ((S ×ˢ U).indicator (a k)) := by
    intro k
    simpa only [Set.piecewise_eq_indicator] using
      ((ha k).continuousOn.measurable_piecewise (g := (0 : ℝ × E → ℝ))
        continuousOn_const (hS.prod hU).measurableSet)
  have hQsum : Q = fun p => ∑ k, ((S ×ˢ U).indicator (a k)) p * q k p := by
    funext p
    by_cases hp : p ∈ S ×ˢ U <;> simp [Q, hp]
  have hQmeas : Measurable Q := by
    rw [hQsum]
    exact Finset.measurable_fun_sum Finset.univ fun k _ => (hameas k).mul (hqmeas k)
  have hrawint : LocallyIntegrableOn (fun p => ∑ k, a k p * q k p)
      (S ×ˢ U) (ν.prod μ) := by
    apply (locallyIntegrableOn_iff (hS.prod hU).isLocallyClosed).mpr
    intro K hKU hK
    apply integrable_finsetSum Finset.univ
    intro k hk
    exact ((hqint k).continuousOn_mul (ha k).continuousOn
      (hS.prod hU).isLocallyClosed).integrableOn_compact_subset hKU hK
  have hQint : LocallyIntegrableOn Q (S ×ˢ U) (ν.prod μ) :=
    hrawint.congr (ae_restrict_of_forall_mem (hS.prod hU).measurableSet
      fun p hp => (indicator_of_mem hp _).symm)
  have hQdiff : ∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Tendsto
      (fun n => ∑ k, a k p *
        ((f (p.1, p.2 + h n • v k) - 2 * f p + f (p.1, p.2 - h n • v k)) /
          (h n) ^ 2)) atTop (𝓝 (Q p)) := by
    filter_upwards [ae_all_iff.mpr hqdiff] with p hp
    intro hpSU
    change Tendsto _ atTop (𝓝 ((S ×ˢ U).indicator _ p))
    rw [indicator_of_mem hpSU]
    exact tendsto_finsetSum Finset.univ fun k _ => (hp k hpSU).const_mul (a k p)
  refine ⟨Q, hQmeas, hQint, hQdiff, ?_⟩
  · intro φ hφ hφsupp hφSU hφnonneg hanonneg
    let ψ : κ → ℝ × E → ℝ := fun k p => a k p * φ p
    have hψ : ∀ k, ContDiff ℝ 2 (ψ k) := by
      intro k
      obtain ⟨aExt, haExt, _, heq⟩ := exists_contDiff_compactSupport_extension_on_isCompact
        hφsupp.isCompact (hS.prod hU) hφSU (ha k)
      have hproduct : (fun p => aExt p * φ p) = ψ k := by
        funext p
        by_cases hp : p ∈ tsupport φ
        · exact congrArg (fun z => z * φ p) (heq.self_of_nhdsSet hp)
        · simp only [ψ, image_eq_zero_of_notMem_tsupport hp, mul_zero]
      exact hproduct ▸ haExt.mul hφ
    have hψsupp : ∀ k, HasCompactSupport (ψ k) := fun _ => hφsupp.mul_left
    have hψSU : ∀ k, tsupport (ψ k) ⊆ S ×ˢ U := fun _ =>
      tsupport_mul_subset_right.trans hφSU
    have hψnonneg : ∀ k, ∀ p, 0 ≤ ψ k p := by
      intro k p
      by_cases hp : φ p = 0
      · simp only [ψ, hp, mul_zero, le_refl]
      · exact mul_nonneg (hanonneg k p (subset_tsupport φ hp)) (hφnonneg p)
    let J : κ → ℝ × E → ℝ := fun k p =>
      fderiv ℝ (fun z => fderiv ℝ (ψ k) z (0, v k)) p (0, v k)
    have hJcont : ∀ k, Continuous (J k) := by
      intro k
      have hD : ContDiff ℝ 1 (fun p => fderiv ℝ (ψ k) p (0, v k)) :=
        ((hψ k).fderiv_right (by norm_num)).clm_apply contDiff_const
      exact (hD.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hJsupp : ∀ k, HasCompactSupport (J k) := fun k =>
      ((hψsupp k).fderiv_apply ℝ (0, v k)).fderiv_apply ℝ (0, v k)
    have hJSU : ∀ k, tsupport (J k) ⊆ S ×ˢ U := fun k =>
      (tsupport_fderiv_apply_subset ℝ (0, v k)).trans
        ((tsupport_fderiv_apply_subset ℝ (0, v k)).trans (hψSU k))
    have hLint : ∀ k, Integrable (fun p => f p * J k p) (ν.prod μ) := by
      intro k
      apply (integrableOn_iff_integrable_of_support_subset
        ((Function.support_mul_subset_right f (J k)).trans (subset_tsupport (J k)))).mp
      exact ContinuousOn.integrableOn_compact (hJsupp k).isCompact
        ((hfcont.mono (hJSU k)).mul (hJcont k).continuousOn)
    have hRint : ∀ k, Integrable (fun p => q k p * ψ k p) (ν.prod μ) := by
      intro k
      apply (integrableOn_iff_integrable_of_support_subset
        ((Function.support_mul_subset_right (q k) (ψ k)).trans (subset_tsupport (ψ k)))).mp
      exact IntegrableOn.mul_continuousOn
        ((hqint k).integrableOn_compact_subset (hψSU k) (hψsupp k).isCompact)
        (hψ k).continuous.continuousOn (hψsupp k).isCompact
    have hcmp : ∀ k, (∫ p, f p * J k p ∂ν.prod μ) ≤
        ∫ p, q k p * ψ k p ∂ν.prod μ := fun k =>
      hqcmp k (ψ k) (hψ k) (hψsupp k) (hψSU k) (hψnonneg k)
    have hLsum : (∫ p, f p * ∑ k, J k p ∂ν.prod μ) =
        ∑ k, ∫ p, f p * J k p ∂ν.prod μ := by
      calc
        (∫ p, f p * ∑ k, J k p ∂ν.prod μ) =
            ∫ p, ∑ k, f p * J k p ∂ν.prod μ := by
          apply integral_congr_ae
          exact Eventually.of_forall fun p => Finset.mul_sum _ _ _
        _ = _ := integral_finsetSum Finset.univ fun k _ => hLint k
    have hQmul : ∀ p, Q p * φ p = (∑ k, a k p * q k p) * φ p := by
      intro p
      by_cases hp : φ p = 0
      · simp only [hp, mul_zero]
      · simp only [Q, indicator_of_mem (hφSU (subset_tsupport φ hp))]
    have hRsum : (∫ p, Q p * φ p ∂ν.prod μ) =
        ∑ k, ∫ p, q k p * ψ k p ∂ν.prod μ := by
      calc
        (∫ p, Q p * φ p ∂ν.prod μ) = ∫ p, ∑ k, q k p * ψ k p ∂ν.prod μ := by
          apply integral_congr_ae
          apply Eventually.of_forall
          intro p
          change Q p * φ p = ∑ k, q k p * ψ k p
          rw [hQmul p, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro k hk
          dsimp only [ψ]
          ring
        _ = _ := integral_finsetSum Finset.univ fun k _ => hRint k
    change (∫ p, f p * ∑ k, J k p ∂ν.prod μ) ≤ ∫ p, Q p * φ p ∂ν.prod μ
    rw [hLsum, hRsum]
    exact Finset.sum_le_sum fun k _ => hcmp k

theorem exists_locallyIntegrableOn_sum_directional_second_derivative_prod_of_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure ℝ} {μ : Measure E}
    [IsFiniteMeasureOnCompacts ν] [Measure.IsAddHaarMeasure μ]
    {κ : Type*} [Fintype κ] {f : ℝ × E → ℝ} {S : Set ℝ} {U : Set E}
    (hfcont : ContinuousOn f (S ×ˢ U))
    (hS : IsOpen S) (hU : IsOpen U) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - B x x / 2))
    (v : κ → E) (a : κ → ℝ × E → ℝ) (ha : ∀ k, ContDiffOn ℝ 2 (a k) (S ×ˢ U))
    (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0) :
    ∃ Q : ℝ × E → ℝ, Measurable Q ∧ LocallyIntegrableOn Q (S ×ˢ U) (ν.prod μ) ∧
      (∀ p, Q p = (S ×ˢ U).indicator (fun z => ∑ k, a k z * limUnder atTop (fun n =>
        ((S ×ˢ U).indicator f (z.1, z.2 + h n • v k) -
          2 * (S ×ˢ U).indicator f z +
          (S ×ˢ U).indicator f (z.1, z.2 - h n • v k)) / (h n) ^ 2)) p) ∧
      (∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Tendsto
        (fun n => ∑ k, a k p *
          ((f (p.1, p.2 + h n • v k) - 2 * f p + f (p.1, p.2 - h n • v k)) /
            (h n) ^ 2)) atTop (𝓝 (Q p))) ∧
      ∀ φ : ℝ × E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ S ×ˢ U →
        (∀ p, 0 ≤ φ p) → (∀ k, ∀ p ∈ tsupport φ, 0 ≤ a k p) →
        (∫ p, f p * ∑ k, fderiv ℝ
          (fun z => fderiv ℝ (fun y => a k y * φ y) z (0, v k)) p (0, v k) ∂ν.prod μ) ≤
          ∫ p, Q p * φ p ∂ν.prod μ := by
  classical
  obtain ⟨Q, hQmeas, hQint, hQdiff, hQcmp⟩ :=
    exists_locallyIntegrableOn_weighted_directional_second_derivative
      (ν := ν) (μ := μ) hfcont hS hU B hf v a ha h hh hne
  choose q hqmeas hqint hqeq hqdiff hqcmp using fun k =>
    exists_locallyIntegrableOn_directional_second_derivative_prod_of_concave_sub_quadratic
      (ν := ν) (μ := μ) hfcont hS hU B hf (v k) h hh hne
  let R : ℝ × E → ℝ := (S ×ˢ U).indicator (fun p => ∑ k, a k p * q k p)
  have hameas : ∀ k, Measurable ((S ×ˢ U).indicator (a k)) := by
    intro k
    simpa only [Set.piecewise_eq_indicator] using
      ((ha k).continuousOn.measurable_piecewise (g := (0 : ℝ × E → ℝ))
        continuousOn_const (hS.prod hU).measurableSet)
  have hRsum : R = fun p => ∑ k, ((S ×ˢ U).indicator (a k)) p * q k p := by
    funext p
    by_cases hp : p ∈ S ×ˢ U <;> simp [R, hp]
  have hRmeas : Measurable R := by
    rw [hRsum]
    exact Finset.measurable_fun_sum Finset.univ fun k _ => (hameas k).mul (hqmeas k)
  have hRcanon : ∀ p, R p = (S ×ˢ U).indicator (fun z => ∑ k, a k z * limUnder atTop (fun n =>
      ((S ×ˢ U).indicator f (z.1, z.2 + h n • v k) -
        2 * (S ×ˢ U).indicator f z +
        (S ×ˢ U).indicator f (z.1, z.2 - h n • v k)) / (h n) ^ 2)) p := by
    intro p
    simp only [R, hqeq]
  have hRdiff : ∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Tendsto
      (fun n => ∑ k, a k p *
        ((f (p.1, p.2 + h n • v k) - 2 * f p + f (p.1, p.2 - h n • v k)) /
          (h n) ^ 2)) atTop (𝓝 (R p)) := by
    filter_upwards [ae_all_iff.mpr hqdiff] with p hp hpSU
    change Tendsto _ atTop (𝓝 ((S ×ˢ U).indicator (fun z => ∑ k, a k z * q k z) p))
    rw [indicator_of_mem hpSU]
    exact tendsto_finsetSum Finset.univ fun k _ => (hp k hpSU).const_mul (a k p)
  have hQR : ∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Q p = R p := by
    filter_upwards [hQdiff, hRdiff] with p hQ hR
    intro hp
    exact tendsto_nhds_unique (hQ hp) (hR hp)
  have hRint : LocallyIntegrableOn R (S ×ˢ U) (ν.prod μ) :=
    hQint.congr ((ae_restrict_iff (measurableSet_eq_fun hQmeas hRmeas)).mpr hQR)
  refine ⟨R, hRmeas, hRint, hRcanon, hRdiff, ?_⟩
  intro φ hφ hφsupp hφSU hφnonneg hanonneg
  calc
    (∫ p, f p * ∑ k, fderiv ℝ
        (fun z => fderiv ℝ (fun y => a k y * φ y) z (0, v k)) p (0, v k) ∂ν.prod μ) ≤
        ∫ p, Q p * φ p ∂ν.prod μ := hQcmp φ hφ hφsupp hφSU hφnonneg hanonneg
    _ = ∫ p, R p * φ p ∂ν.prod μ := by
      apply integral_congr_ae
      filter_upwards [hQR] with p hp
      by_cases hφp : φ p = 0
      · simp only [hφp, mul_zero]
      · rw [hp (hφSU (subset_tsupport φ hφp))]

theorem exists_locallyIntegrableOn_sum_directional_second_derivative_prod_of_concave_sub_quadratic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure ℝ} {μ : Measure E}
    [IsFiniteMeasureOnCompacts ν] [Measure.IsAddHaarMeasure μ]
    {κ : Type*} [Fintype κ] {f : ℝ × E → ℝ} {S : Set ℝ} {U : Set E}
    (hfcont : ContinuousOn f (S ×ˢ U))
    (hS : IsOpen S) (hU : IsOpen U) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - B x x / 2))
    (v : κ → E) (a : κ → ℝ × E → ℝ) (ha : ∀ k, ContDiff ℝ 2 (a k))
    (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0) :
    ∃ Q : ℝ × E → ℝ, Measurable Q ∧ LocallyIntegrableOn Q (S ×ˢ U) (ν.prod μ) ∧
      (∀ p, Q p = ∑ k, a k p * limUnder atTop (fun n =>
        ((S ×ˢ U).indicator f (p.1, p.2 + h n • v k) -
          2 * (S ×ˢ U).indicator f p +
          (S ×ˢ U).indicator f (p.1, p.2 - h n • v k)) / (h n) ^ 2)) ∧
      (∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Tendsto
        (fun n => ∑ k, a k p *
          ((f (p.1, p.2 + h n • v k) - 2 * f p + f (p.1, p.2 - h n • v k)) /
            (h n) ^ 2)) atTop (𝓝 (Q p))) ∧
      ∀ φ : ℝ × E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ S ×ˢ U →
        (∀ p, 0 ≤ φ p) → (∀ k, ∀ p ∈ tsupport φ, 0 ≤ a k p) →
        (∫ p, f p * ∑ k, fderiv ℝ
          (fun z => fderiv ℝ (fun y => a k y * φ y) z (0, v k)) p (0, v k) ∂ν.prod μ) ≤
          ∫ p, Q p * φ p ∂ν.prod μ := by
  classical
  obtain ⟨Q, _, hQint, hQeq, hQdiff, hQcmp⟩ :=
    exists_locallyIntegrableOn_sum_directional_second_derivative_prod_of_contDiffOn
      (ν := ν) (μ := μ) hfcont hS hU B hf v a (fun k => (ha k).contDiffOn) h hh hne
  choose q hqmeas _ hqeq _ _ using fun k =>
    exists_locallyIntegrableOn_directional_second_derivative_prod_of_concave_sub_quadratic
      (ν := ν) (μ := μ) hfcont hS hU B hf (v k) h hh hne
  let R : ℝ × E → ℝ := fun p => ∑ k, a k p * q k p
  have hRmeas : Measurable R :=
    Finset.measurable_fun_sum Finset.univ fun k _ =>
      (ha k).continuous.measurable.mul (hqmeas k)
  have hRcanon : ∀ p, R p = ∑ k, a k p * limUnder atTop (fun n =>
      ((S ×ˢ U).indicator f (p.1, p.2 + h n • v k) -
        2 * (S ×ˢ U).indicator f p +
        (S ×ˢ U).indicator f (p.1, p.2 - h n • v k)) / (h n) ^ 2) := by
    intro p
    simp only [R, hqeq]
  have hRQ : ∀ p ∈ S ×ˢ U, R p = Q p := by
    intro p hp
    rw [hQeq p, indicator_of_mem hp]
    exact hRcanon p
  have hRint : LocallyIntegrableOn R (S ×ˢ U) (ν.prod μ) :=
    hQint.congr (ae_restrict_of_forall_mem (hS.prod hU).measurableSet
      fun p hp => (hRQ p hp).symm)
  refine ⟨R, hRmeas, hRint, hRcanon, ?_, ?_⟩
  · filter_upwards [hQdiff] with p hp
    intro hpSU
    rw [hRQ p hpSU]
    exact hp hpSU
  · intro φ hφ hφsupp hφSU hφnonneg hanonneg
    calc
      (∫ p, f p * ∑ k, fderiv ℝ
          (fun z => fderiv ℝ (fun y => a k y * φ y) z (0, v k)) p (0, v k) ∂ν.prod μ) ≤
          ∫ p, Q p * φ p ∂ν.prod μ := hQcmp φ hφ hφsupp hφSU hφnonneg hanonneg
      _ = ∫ p, R p * φ p ∂ν.prod μ := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro p
        change Q p * φ p = R p * φ p
        by_cases hp : φ p = 0
        · simp only [hp, mul_zero]
        · rw [← hRQ p (hφSU (subset_tsupport φ hp))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : Measure ℝ} {μ : Measure E}
  [IsFiniteMeasureOnCompacts ν] [Measure.IsAddHaarMeasure μ]
  {κ : Type*} [Fintype κ] {f : ℝ × E → ℝ} {S : Set ℝ} {U : Set E}

theorem exists_spatial_second_derivative_le_of_ae_approximate_upper_contacts
    (hfcont : ContinuousOn f (S ×ˢ U))
    (hS : IsOpen S) (hU : IsOpen U) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - A x x / 2))
    (v : κ → E) (a : κ → ℝ × E → ℝ) (ha : ∀ k, ContDiffOn ℝ 2 (a k) (S ×ˢ U))
    (hanonneg : ∀ k, ∀ p ∈ S ×ˢ U, 0 ≤ a k p) (B : ℝ × E → ℝ)
    (hcontact : ∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → ∀ ε : ℝ, 0 < ε → ∃ ψ : κ → ℝ → ℝ,
      (∀ k, ContDiffAt ℝ 2 (ψ k) 0) ∧
      (∀ k, ∀ᶠ t in 𝓝 0, f (p.1, p.2 + t • v k) ≤ ψ k t) ∧
      (∀ k, f p = ψ k 0) ∧ (∑ k, a k p * deriv (deriv (ψ k)) 0) ≤ B p + ε)
    (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0) :
    ∃ Q : ℝ × E → ℝ, Measurable Q ∧ LocallyIntegrableOn Q (S ×ˢ U) (ν.prod μ) ∧
      (∀ p, Q p = (S ×ˢ U).indicator (fun z => ∑ k, a k z * limUnder atTop (fun n =>
        ((S ×ˢ U).indicator f (z.1, z.2 + h n • v k) -
          2 * (S ×ˢ U).indicator f z +
          (S ×ˢ U).indicator f (z.1, z.2 - h n • v k)) / (h n) ^ 2)) p) ∧
      (∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Q p ≤ B p) ∧
      ∀ φ : ℝ × E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ S ×ˢ U →
        (∀ p, 0 ≤ φ p) →
        (∫ p, f p * ∑ k, fderiv ℝ
          (fun z => fderiv ℝ (fun y => a k y * φ y) z (0, v k)) p (0, v k) ∂ν.prod μ) ≤
          ∫ p, Q p * φ p ∂ν.prod μ := by
  classical
  obtain ⟨Q, hQmeas, hQint, hQeq, _, hQcmp⟩ :=
    exists_locallyIntegrableOn_sum_directional_second_derivative_prod_of_contDiffOn
      (ν := ν) (μ := μ) hfcont hS hU A hf v a ha h hh hne
  choose q _ _ hqeq hqdiff _ using fun k =>
    exists_locallyIntegrableOn_directional_second_derivative_prod_of_concave_sub_quadratic
      (ν := ν) (μ := μ) hfcont hS hU A hf (v k) h hh hne
  have hQsum : ∀ p ∈ S ×ˢ U, Q p = ∑ k, a k p * q k p := by
    intro p hp
    rw [hQeq p, indicator_of_mem hp]
    simp only [hqeq]
  have hQle : ∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Q p ≤ B p := by
    filter_upwards [ae_all_iff.mpr hqdiff, hcontact] with p hp hpcontact
    intro hpSU
    have hbound : ∀ ε : ℝ, 0 < ε → Q p ≤ B p + ε := by
      intro ε hε
      obtain ⟨ψ, hψ, hle, heq, hsum⟩ := hpcontact hpSU ε hε
      rw [hQsum p hpSU]
      apply le_trans _ hsum
      apply Finset.sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (hanonneg k p hpSU)
      exact
        DifferentialGeometry.Analysis.directional_second_difference_limit_le_of_scalar_upper_contact
        (f := fun x => f (p.1, x)) (x := p.2) (v k) (hψ k) (hle k) (heq k)
        h hh (Eventually.of_forall hne) (hp k hpSU)
    by_contra hnot
    have hlt : B p < Q p := lt_of_not_ge hnot
    have hmid := hbound ((Q p - B p) / 2) (by linarith)
    linarith
  refine ⟨Q, hQmeas, hQint, hQeq, hQle, ?_⟩
  intro φ hφ hφsupp hφSU hφnonneg
  exact hQcmp φ hφ hφsupp hφSU hφnonneg fun k p hp => hanonneg k p (hφSU hp)

theorem exists_spatial_second_derivative_le_of_approximate_upper_contacts
    (hfcont : ContinuousOn f (S ×ˢ U))
    (hS : IsOpen S) (hU : IsOpen U) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - A x x / 2))
    (v : κ → E) (a : κ → ℝ × E → ℝ) (ha : ∀ k, ContDiffOn ℝ 2 (a k) (S ×ˢ U))
    (hanonneg : ∀ k, ∀ p ∈ S ×ˢ U, 0 ≤ a k p) (B : ℝ × E → ℝ)
    (hcontact : ∀ p ∈ S ×ˢ U, ∀ ε : ℝ, 0 < ε → ∃ ψ : κ → ℝ → ℝ,
      (∀ k, ContDiffAt ℝ 2 (ψ k) 0) ∧
      (∀ k, ∀ᶠ t in 𝓝 0, f (p.1, p.2 + t • v k) ≤ ψ k t) ∧
      (∀ k, f p = ψ k 0) ∧ (∑ k, a k p * deriv (deriv (ψ k)) 0) ≤ B p + ε)
    (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0) :
    ∃ Q : ℝ × E → ℝ, Measurable Q ∧ LocallyIntegrableOn Q (S ×ˢ U) (ν.prod μ) ∧
      (∀ p, Q p = (S ×ˢ U).indicator (fun z => ∑ k, a k z * limUnder atTop (fun n =>
        ((S ×ˢ U).indicator f (z.1, z.2 + h n • v k) -
          2 * (S ×ˢ U).indicator f z +
          (S ×ˢ U).indicator f (z.1, z.2 - h n • v k)) / (h n) ^ 2)) p) ∧
      (∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Q p ≤ B p) ∧
      ∀ φ : ℝ × E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ S ×ˢ U →
        (∀ p, 0 ≤ φ p) →
        (∫ p, f p * ∑ k, fderiv ℝ
          (fun z => fderiv ℝ (fun y => a k y * φ y) z (0, v k)) p (0, v k) ∂ν.prod μ) ≤
          ∫ p, Q p * φ p ∂ν.prod μ := by
  apply exists_spatial_second_derivative_le_of_ae_approximate_upper_contacts
    (ν := ν) (μ := μ) hfcont hS hU A hf v a ha hanonneg B
      (Eventually.of_forall hcontact) h hh hne

theorem exists_spatial_second_derivative_le_of_upper_contacts
    (hfcont : ContinuousOn f (S ×ˢ U))
    (hS : IsOpen S) (hU : IsOpen U) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - A x x / 2))
    (v : κ → E) (a : κ → ℝ × E → ℝ) (ha : ∀ k, ContDiffOn ℝ 2 (a k) (S ×ˢ U))
    (hanonneg : ∀ k, ∀ p ∈ S ×ˢ U, 0 ≤ a k p) (B : ℝ × E → ℝ)
    (hcontact : ∀ p ∈ S ×ˢ U, ∃ ψ : κ → ℝ → ℝ,
      (∀ k, ContDiffAt ℝ 2 (ψ k) 0) ∧
      (∀ k, ∀ᶠ t in 𝓝 0, f (p.1, p.2 + t • v k) ≤ ψ k t) ∧
      (∀ k, f p = ψ k 0) ∧ (∑ k, a k p * deriv (deriv (ψ k)) 0) ≤ B p)
    (h : ℕ → ℝ) (hh : Tendsto h atTop (𝓝 0)) (hne : ∀ n, h n ≠ 0) :
    ∃ Q : ℝ × E → ℝ, Measurable Q ∧ LocallyIntegrableOn Q (S ×ˢ U) (ν.prod μ) ∧
      (∀ p, Q p = (S ×ˢ U).indicator (fun z => ∑ k, a k z * limUnder atTop (fun n =>
        ((S ×ˢ U).indicator f (z.1, z.2 + h n • v k) -
          2 * (S ×ˢ U).indicator f z +
          (S ×ˢ U).indicator f (z.1, z.2 - h n • v k)) / (h n) ^ 2)) p) ∧
      (∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → Q p ≤ B p) ∧
      ∀ φ : ℝ × E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ S ×ˢ U →
        (∀ p, 0 ≤ φ p) →
        (∫ p, f p * ∑ k, fderiv ℝ
          (fun z => fderiv ℝ (fun y => a k y * φ y) z (0, v k)) p (0, v k) ∂ν.prod μ) ≤
          ∫ p, Q p * φ p ∂ν.prod μ := by
  apply exists_spatial_second_derivative_le_of_approximate_upper_contacts
    (ν := ν) (μ := μ) hfcont hS hU A hf v a ha hanonneg B ?_ h hh hne
  intro p hp ε hε
  obtain ⟨ψ, hψ, hle, heq, hbound⟩ := hcontact p hp
  exact ⟨ψ, hψ, hle, heq, by linarith⟩

theorem integral_sum_spatial_second_derivative_le_of_ae_approximate_upper_contacts
    (hfcont : ContinuousOn f (S ×ˢ U))
    (hS : IsOpen S) (hU : IsOpen U) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - A x x / 2))
    (v : κ → E) (a : κ → ℝ × E → ℝ) (ha : ∀ k, ContDiffOn ℝ 2 (a k) (S ×ˢ U))
    (hanonneg : ∀ k, ∀ p ∈ S ×ˢ U, 0 ≤ a k p) (B : ℝ × E → ℝ)
    (hB : LocallyIntegrableOn B (S ×ˢ U) (ν.prod μ))
    (hcontact : ∀ᵐ p ∂ν.prod μ, p ∈ S ×ˢ U → ∀ ε : ℝ, 0 < ε → ∃ ψ : κ → ℝ → ℝ,
      (∀ k, ContDiffAt ℝ 2 (ψ k) 0) ∧
      (∀ k, ∀ᶠ t in 𝓝 0, f (p.1, p.2 + t • v k) ≤ ψ k t) ∧
      (∀ k, f p = ψ k 0) ∧ (∑ k, a k p * deriv (deriv (ψ k)) 0) ≤ B p + ε)
    (φ : ℝ × E → ℝ) (hφ : ContDiff ℝ 2 φ) (hφsupp : HasCompactSupport φ)
    (hφSU : tsupport φ ⊆ S ×ˢ U) (hφnonneg : ∀ p, 0 ≤ φ p) :
    (∫ p, f p * ∑ k, fderiv ℝ
      (fun z => fderiv ℝ (fun y => a k y * φ y) z (0, v k)) p (0, v k) ∂ν.prod μ) ≤
      ∫ p, B p * φ p ∂ν.prod μ := by
  obtain ⟨Q, _, hQint, _, hQle, hQcmp⟩ :=
    exists_spatial_second_derivative_le_of_ae_approximate_upper_contacts
      (ν := ν) (μ := μ) hfcont hS hU A hf v a ha
      hanonneg B hcontact (fun n => 1 / ((n : ℝ) + 1))
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => by positivity)
  have hint : ∀ g : ℝ × E → ℝ, LocallyIntegrableOn g (S ×ˢ U) (ν.prod μ) →
      Integrable (fun p => g p * φ p) (ν.prod μ) := by
    intro g hg
    apply (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_right g φ).trans (subset_tsupport φ))).mp
    exact IntegrableOn.mul_continuousOn
      (hg.integrableOn_compact_subset hφSU hφsupp.isCompact)
      hφ.continuous.continuousOn hφsupp.isCompact
  apply (hQcmp φ hφ hφsupp hφSU hφnonneg).trans
  apply integral_mono_ae (hint Q hQint) (hint B hB)
  filter_upwards [hQle] with p hp
  by_cases hpφ : φ p = 0
  · simp only [hpφ, mul_zero, le_refl]
  exact mul_le_mul_of_nonneg_right (hp (hφSU (subset_tsupport φ hpφ))) (hφnonneg p)

theorem integral_sum_spatial_second_derivative_le_of_approximate_upper_contacts
    (hfcont : ContinuousOn f (S ×ˢ U))
    (hS : IsOpen S) (hU : IsOpen U) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - A x x / 2))
    (v : κ → E) (a : κ → ℝ × E → ℝ) (ha : ∀ k, ContDiffOn ℝ 2 (a k) (S ×ˢ U))
    (hanonneg : ∀ k, ∀ p ∈ S ×ˢ U, 0 ≤ a k p) (B : ℝ × E → ℝ)
    (hB : LocallyIntegrableOn B (S ×ˢ U) (ν.prod μ))
    (hcontact : ∀ p ∈ S ×ˢ U, ∀ ε : ℝ, 0 < ε → ∃ ψ : κ → ℝ → ℝ,
      (∀ k, ContDiffAt ℝ 2 (ψ k) 0) ∧
      (∀ k, ∀ᶠ t in 𝓝 0, f (p.1, p.2 + t • v k) ≤ ψ k t) ∧
      (∀ k, f p = ψ k 0) ∧ (∑ k, a k p * deriv (deriv (ψ k)) 0) ≤ B p + ε)
    (φ : ℝ × E → ℝ) (hφ : ContDiff ℝ 2 φ) (hφsupp : HasCompactSupport φ)
    (hφSU : tsupport φ ⊆ S ×ˢ U) (hφnonneg : ∀ p, 0 ≤ φ p) :
    (∫ p, f p * ∑ k, fderiv ℝ
      (fun z => fderiv ℝ (fun y => a k y * φ y) z (0, v k)) p (0, v k) ∂ν.prod μ) ≤
      ∫ p, B p * φ p ∂ν.prod μ := by
  apply integral_sum_spatial_second_derivative_le_of_ae_approximate_upper_contacts
    (ν := ν) (μ := μ) hfcont hS hU A hf v a ha hanonneg B hB
      (Eventually.of_forall hcontact) φ hφ hφsupp hφSU hφnonneg

theorem integral_sum_spatial_second_derivative_le_of_upper_contacts
    (hfcont : ContinuousOn f (S ×ˢ U))
    (hS : IsOpen S) (hU : IsOpen U) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ t ∈ S, ConcaveOn ℝ U (fun x => f (t, x) - A x x / 2))
    (v : κ → E) (a : κ → ℝ × E → ℝ) (ha : ∀ k, ContDiffOn ℝ 2 (a k) (S ×ˢ U))
    (hanonneg : ∀ k, ∀ p ∈ S ×ˢ U, 0 ≤ a k p) (B : ℝ × E → ℝ)
    (hB : LocallyIntegrableOn B (S ×ˢ U) (ν.prod μ))
    (hcontact : ∀ p ∈ S ×ˢ U, ∃ ψ : κ → ℝ → ℝ,
      (∀ k, ContDiffAt ℝ 2 (ψ k) 0) ∧
      (∀ k, ∀ᶠ t in 𝓝 0, f (p.1, p.2 + t • v k) ≤ ψ k t) ∧
      (∀ k, f p = ψ k 0) ∧ (∑ k, a k p * deriv (deriv (ψ k)) 0) ≤ B p)
    (φ : ℝ × E → ℝ) (hφ : ContDiff ℝ 2 φ) (hφsupp : HasCompactSupport φ)
    (hφSU : tsupport φ ⊆ S ×ˢ U) (hφnonneg : ∀ p, 0 ≤ φ p) :
    (∫ p, f p * ∑ k, fderiv ℝ
      (fun z => fderiv ℝ (fun y => a k y * φ y) z (0, v k)) p (0, v k) ∂ν.prod μ) ≤
      ∫ p, B p * φ p ∂ν.prod μ := by
  apply integral_sum_spatial_second_derivative_le_of_approximate_upper_contacts
    hfcont hS hU A hf v a ha hanonneg B hB ?_ φ hφ hφsupp hφSU hφnonneg
  intro p hp ε hε
  obtain ⟨ψ, hψ, hle, heq, hbound⟩ := hcontact p hp
  exact ⟨ψ, hψ, hle, heq, by linarith⟩

end DifferentialGeometry.Analysis.Calculus
