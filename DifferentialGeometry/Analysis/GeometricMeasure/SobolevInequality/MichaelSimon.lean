/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Monotonicity.Weighted
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.CanonicalRepresentative
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Integral.Layercake

public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal ContDiff

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

noncomputable section

variable {n ℓ : ℕ}

private theorem truncation_superlevel_bound : ∀ (μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))) (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (h : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) (γ : ℝ → ℝ) (C ε t : ℝ), IsFiniteMeasureOnCompacts μ → LocallyIntegrableOn H U μ → 0 ≤ C → (∀ g : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ, ContDiffOn ℝ 1 g U → HasCompactSupport g → tsupport g ⊆ U → (∀ x, 0 ≤ g x) → ∫ x in {x | 1 ≤ g x}, g x ∂μ ≤ C * (∫ x, g x ∂μ) ^ (n : ℝ)⁻¹ * ∫ x, (‖(P x).starProjection (gradient g x)‖ + g x * ‖H x‖) ∂μ) → ContDiff ℝ 1 h → HasCompactSupport h → tsupport h ⊆ U → (∀ x, 0 ≤ h x) → Integrable (fun x ↦ ‖(P x).starProjection (gradient h x)‖) μ → ContDiff ℝ 1 γ → Monotone γ → (∀ s, 0 ≤ γ s ∧ γ s ≤ 1) → (∀ s, s ≤ 0 → γ s = 0) → (∀ s, ε ≤ s → γ s = 1) → 0 ≤ t → μ.real {x | t + ε < h x} ≤ C * (μ.real {x | t < h x}) ^ (n : ℝ)⁻¹ * ((∫ x, deriv γ (h x - t) * ‖(P x).starProjection (gradient h x)‖ ∂μ) + ∫ x in {x | t < h x}, ‖H x‖ ∂μ) := by
  intro μ P U H h γ C ε t hfin hHloc hC hS hh hhc hhU hh0 hgrad hγ hγm hγ01 hγ0 hγ1 ht
  have hhd : Differentiable ℝ h := hh.differentiable one_ne_zero
  have hγd : Differentiable ℝ γ := hγ.differentiable one_ne_zero
  have hγ' : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hγ'0 : ∀ s, 0 ≤ deriv γ s := fun s ↦ hγm.deriv_nonneg
  have hgc : Continuous fun x ↦ γ (h x - t) :=
    hγ.continuous.comp (hh.continuous.sub continuous_const)
  have hMmeas : ∀ s, MeasurableSet {x | s < h x} := fun s ↦
    (isOpen_lt continuous_const hh.continuous).measurableSet
  have hMsub : ∀ s, 0 ≤ s → {x | s < h x} ⊆ tsupport h := fun s hs x hx ↦
    subset_tsupport _ (hs.trans_lt hx).ne'
  have hMfin : ∀ s, 0 ≤ s → μ {x | s < h x} ≠ ⊤ := fun s hs ↦
    ((measure_mono (hMsub s hs)).trans_lt hhc.isCompact.measure_lt_top).ne
  have hg0 : ∀ x, ¬ t < h x → γ (h x - t) = 0 := fun x hx ↦ hγ0 _ (by linarith [not_lt.mp hx])
  have hgsupp : Function.support (fun x ↦ γ (h x - t)) ⊆ Function.support h := fun x hx hx0 ↦
    hx (hγ0 _ (by rw [hx0]; linarith))
  have hgcs : HasCompactSupport fun x ↦ γ (h x - t) := hhc.mono hgsupp
  have hgU : tsupport (fun x ↦ γ (h x - t)) ⊆ U := (closure_mono hgsupp).trans hhU
  have hgint : Integrable (fun x ↦ γ (h x - t)) μ :=
    hgc.integrable_of_hasCompactSupport hgcs
  have A1 := hS (fun x ↦ γ (h x - t)) (hγ.comp (hh.sub contDiff_const)).contDiffOn hgcs hgU
    (fun x ↦ (hγ01 _).1)
  have hchain : ∀ x, (P x).starProjection (gradient (fun y ↦ γ (h y - t)) x) =
      deriv γ (h x - t) • (P x).starProjection (gradient h x) := by
    intro x
    have hcomp : fderiv ℝ (fun y ↦ γ (h y - t)) x = deriv γ (h x - t) • fderiv ℝ h x :=
      ((hγd _).hasDerivAt.comp_hasFDerivAt x ((hhd x).hasFDerivAt.sub_const t)).fderiv
    simp only [gradient, hcomp, map_smul]
  have hLHS : μ.real {x | t + ε < h x} ≤
      ∫ x in {x | 1 ≤ γ (h x - t)}, γ (h x - t) ∂μ := by
    calc μ.real {x | t + ε < h x} = ∫ x in {x | t + ε < h x}, γ (h x - t) ∂μ := by
          rw [setIntegral_congr_fun (hMmeas (t + ε))
            (fun x (hx : t + ε < h x) ↦ hγ1 _ (by linarith) :
              EqOn (fun x ↦ γ (h x - t)) (fun _ ↦ (1 : ℝ)) {x | t + ε < h x}), setIntegral_const,
            smul_eq_mul,
            mul_one]
      _ ≤ ∫ x in {x | 1 ≤ γ (h x - t)}, γ (h x - t) ∂μ :=
          setIntegral_mono_set hgint.integrableOn (Eventually.of_forall fun x ↦ (hγ01 _).1)
            (EventuallySubset.of_subset fun x (hx : t + ε < h x) ↦ (hγ1 _ (by linarith)).ge)
  have hmass : ∫ x, γ (h x - t) ∂μ ≤ μ.real {x | t < h x} := by
    rw [← integral_indicator_one (hMmeas t)]
    refine integral_mono hgint ((integrableOn_const (hMfin t ht)).integrable_indicator (hMmeas t))
      fun x ↦ ?_
    by_cases hx : t < h x
    · rw [Set.indicator_of_mem (show x ∈ {x | t < h x} from hx)]
      exact (hγ01 _).2
    · rw [Set.indicator_of_notMem (show x ∉ {x | t < h x} from hx), hg0 x hx]
  have hmass' : (∫ x, γ (h x - t) ∂μ) ^ (n : ℝ)⁻¹ ≤
      (μ.real {x | t < h x}) ^ (n : ℝ)⁻¹ :=
    Real.rpow_le_rpow (integral_nonneg fun x ↦ (hγ01 _).1) hmass (inv_nonneg.mpr n.cast_nonneg)
  have hPint : Integrable (fun x ↦ deriv γ (h x - t) * ‖(P x).starProjection (gradient h x)‖) μ := by
    obtain ⟨m, hm⟩ := hh.continuous.bounded_above_of_compact_support hhc
    obtain ⟨L, hL⟩ := (isCompact_Icc (a := -t) (b := m - t)).exists_bound_of_continuousOn
      hγ'.continuousOn
    refine hgrad.bdd_mul (c := L)
      (hγ'.comp (hh.continuous.sub continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ hL _ ⟨?_, ?_⟩)
    · linarith [hh0 x]
    · have := hm x
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self (h x)]
  have hRint : Integrable (Set.indicator {x | t < h x} fun x ↦ ‖H x‖) μ :=
    (IntegrableOn.mono_set (Integrable.norm (hHloc.integrableOn_compact_subset hhU hhc.isCompact))
      (hMsub t ht)).integrable_indicator (hMmeas t)
  have hI : ∫ x, (‖(P x).starProjection (gradient (fun y ↦ γ (h y - t)) x)‖ + γ (h x - t) * ‖H x‖)
      ∂μ ≤ (∫ x, deriv γ (h x - t) * ‖(P x).starProjection (gradient h x)‖ ∂μ) +
        ∫ x in {x | t < h x}, ‖H x‖ ∂μ := by
    rw [← integral_indicator (hMmeas t), ← integral_add hPint hRint]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦ ?_) (hPint.add hRint)
      (Eventually.of_forall fun x ↦ ?_)
    · exact add_nonneg (norm_nonneg _) (mul_nonneg (hγ01 _).1 (norm_nonneg _))
    · dsimp only
      rw [hchain x, norm_smul, Real.norm_of_nonneg (hγ'0 _)]
      refine add_le_add le_rfl ?_
      by_cases hx : t < h x
      · rw [Set.indicator_of_mem (show x ∈ {x | t < h x} from hx)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hγ01 _).2
      · rw [Set.indicator_of_notMem (show x ∉ {x | t < h x} from hx), hg0 x hx, zero_mul]
  have hI0 : 0 ≤ ∫ x, (‖(P x).starProjection (gradient (fun y ↦ γ (h y - t)) x)‖ + γ (h x - t) * ‖H x‖)
      ∂μ :=
    integral_nonneg fun x ↦ add_nonneg (norm_nonneg _) (mul_nonneg (hγ01 _).1 (norm_nonneg _))
  calc μ.real {x | t + ε < h x}
      ≤ ∫ x in {x | 1 ≤ γ (h x - t)}, γ (h x - t) ∂μ := hLHS
    _ ≤ C * (∫ x, γ (h x - t) ∂μ) ^ (n : ℝ)⁻¹ *
          ∫ x, (‖(P x).starProjection (gradient (fun y ↦ γ (h y - t)) x)‖ + γ (h x - t) * ‖H x‖) ∂μ :=
        A1
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hmass' hC) hI hI0
          (mul_nonneg hC (Real.rpow_nonneg measureReal_nonneg _))

private theorem level_moment_factor : ∀ (μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (h : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) (ε t : ℝ), 2 ≤ n → IsFiniteMeasureOnCompacts μ → Continuous h → HasCompactSupport h → (∀ x, 0 ≤ h x) → 0 < ε → 0 ≤ t → (t + ε) ^ ((n : ℝ) - 1)⁻¹ * (μ.real {x | t < h x}) ^ (n : ℝ)⁻¹ ≤ (∫ x in {x | 0 < h x}, (h x + ε) ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ) ^ (n : ℝ)⁻¹ := by
  intro μ h ε t hn hμ hh hhc hh0 hε ht
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  set p : ℝ := (n : ℝ) / ((n : ℝ) - 1) with hp_def
  have hp : 0 ≤ p := div_nonneg hn0.le hn1.le
  have hpn : p * (n : ℝ)⁻¹ = ((n : ℝ) - 1)⁻¹ := by
    rw [hp_def, div_mul_eq_mul_div, mul_inv_cancel₀ hn0.ne', one_div]
  have hte : 0 ≤ t + ε := by linarith
  have hMt : MeasurableSet {x | t < h x} := (isOpen_lt continuous_const hh).measurableSet
  have hsub : {x | t < h x} ⊆ {x | 0 < h x} := fun x (hx : t < h x) ↦ ht.trans_lt hx
  have hsubK : {x | 0 < h x} ⊆ tsupport h := fun x (hx : 0 < h x) ↦ subset_tsupport h hx.ne'
  have hK : IsCompact (tsupport h) := hhc.isCompact
  have hMt_fin : μ {x | t < h x} ≠ ⊤ :=
    ((measure_mono (hsub.trans hsubK)).trans_lt hK.measure_lt_top).ne
  have hcont : Continuous fun x ↦ (h x + ε) ^ p :=
    (hh.add continuous_const).rpow_const fun _ ↦ Or.inr hp
  have hint0 : IntegrableOn (fun x ↦ (h x + ε) ^ p) {x | 0 < h x} μ :=
    (hcont.continuousOn.integrableOn_compact hK).mono_set hsubK
  have hmom : (t + ε) ^ p * μ.real {x | t < h x} ≤ ∫ x in {x | 0 < h x}, (h x + ε) ^ p ∂μ := by
    calc (t + ε) ^ p * μ.real {x | t < h x} = ∫ _ in {x | t < h x}, (t + ε) ^ p ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in {x | t < h x}, (h x + ε) ^ p ∂μ :=
          setIntegral_mono_on (integrableOn_const hMt_fin) (hint0.mono_set hsub) hMt
            fun x (hx : t < h x) ↦ Real.rpow_le_rpow hte (by linarith) hp
      _ ≤ ∫ x in {x | 0 < h x}, (h x + ε) ^ p ∂μ :=
          setIntegral_mono_set hint0
            (ae_of_all _ fun x ↦ Real.rpow_nonneg (by linarith [hh0 x]) p)
            (Eventually.of_forall hsub)
  calc (t + ε) ^ ((n : ℝ) - 1)⁻¹ * (μ.real {x | t < h x}) ^ (n : ℝ)⁻¹
      = ((t + ε) ^ p * μ.real {x | t < h x}) ^ (n : ℝ)⁻¹ := by
        rw [Real.mul_rpow (Real.rpow_nonneg hte p) measureReal_nonneg, ← Real.rpow_mul hte, hpn]
    _ ≤ (∫ x in {x | 0 < h x}, (h x + ε) ^ p ∂μ) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hte p) measureReal_nonneg) hmom
          (inv_nonneg.2 hn0.le)

private theorem level_energy_tonelli : ∀ (μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (h D K : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) (γ : ℝ → ℝ), IsFiniteMeasureOnCompacts μ → Continuous h → HasCompactSupport h → (∀ x, 0 ≤ h x) → (∀ x, 0 ≤ D x) → Integrable D μ → (∀ x, 0 ≤ K x) → IntegrableOn K (tsupport h) μ → ContDiff ℝ 1 γ → Monotone γ → (∀ s, 0 ≤ γ s ∧ γ s ≤ 1) → (∀ s, s ≤ 0 → γ s = 0) → ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((∫ x, deriv γ (h x - t) * D x ∂μ) + ∫ x in {x | t < h x}, K x ∂μ) ≤ ENNReal.ofReal (∫ x, (D x + h x * K x) ∂μ) := by
  intro μ h D K γ hμ hhc hhcs hh0 hD0 hDi hK0 hKi hγ hγm hγb hγ0
  have hK₀m : MeasurableSet (tsupport h) := (isClosed_tsupport h).measurableSet
  have hoff : ∀ x, x ∉ tsupport h → h x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hMsub : ∀ t : ℝ, 0 ≤ t → {x | t < h x} ⊆ tsupport h := fun t ht x hx ↦
    subset_tsupport h (ne_of_gt (lt_of_le_of_lt ht hx))
  have hMm : ∀ t : ℝ, MeasurableSet {x | t < h x} := fun t ↦
    measurableSet_lt measurable_const hhc.measurable
  set K' : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ := (tsupport h).indicator K with hK'eq
  have hK'i : Integrable K' μ := (integrable_indicator_iff hK₀m).2 hKi
  have hK'0 : ∀ x, 0 ≤ K' x := fun x ↦ Set.indicator_nonneg (fun y _ ↦ hK0 y) x
  have hhK' : ∀ x, h x * K' x = h x * K x := by
    intro x
    by_cases hx : x ∈ tsupport h
    · rw [hK'eq, Set.indicator_of_mem hx]
    · rw [hoff x hx, zero_mul, zero_mul]
  have hγ'c : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hγ'0 : ∀ s, 0 ≤ deriv γ s := fun s ↦ hγm.deriv_nonneg
  have hγ'neg : ∀ s, s < 0 → deriv γ s = 0 := by
    intro s hs
    have : γ =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      (eventually_lt_nhds hs).mono fun y hy ↦ hγ0 y hy.le
    rw [this.deriv_eq, deriv_const]
  have hB1 : ∀ a : ℝ, 0 ≤ a → ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (deriv γ (a - t)) ≤ 1 := by
    intro a ha
    rw [← Ioc_union_Ioi_eq_Ioi ha, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have h2 : ∫⁻ t in Ioi a, ENNReal.ofReal (deriv γ (a - t)) = 0 := by
      refine (setLIntegral_eq_zero_iff' measurableSet_Ioi ?_).2 ?_
      · exact (ENNReal.measurable_ofReal.comp ((measurable_deriv γ).comp
          (measurable_const.sub measurable_id))).aemeasurable
      · refine Eventually.of_forall fun t ht ↦ ?_
        rw [hγ'neg _ (sub_neg.2 ht), ENNReal.ofReal_zero]
    rw [h2, add_zero]
    have hint : IntegrableOn (fun t ↦ deriv γ (a - t)) (Ioc 0 a) :=
      ((hγ'c.comp (continuous_const.sub continuous_id)).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun t ↦ hγ'0 _),
      ← intervalIntegral.integral_of_le ha, intervalIntegral.integral_comp_sub_left,
      intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ (hγ.differentiable one_ne_zero) x)
        (hγ'c.intervalIntegrable _ _), sub_self, sub_zero, hγ0 0 le_rfl, sub_zero]
    exact ENNReal.ofReal_le_one.2 (hγb a).2
  have hB2 : ∀ a : ℝ, ∫⁻ t in Ioi (0 : ℝ), (Iio a).indicator 1 t = ENNReal.ofReal a := by
    intro a
    rw [lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio,
      Iio_inter_Ioi, Real.volume_Ioo, sub_zero]
  set S : Set (ℝ × EuclideanSpace ℝ (Fin (n + ℓ))) := {p | p.1 < h p.2} with hSdef
  have hSm : MeasurableSet S := measurableSet_lt measurable_fst (hhc.measurable.comp measurable_snd)
  have hSx : ∀ t x, S.indicator (1 : ℝ × EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ≥0∞) (t, x) =
      (Iio (h x)).indicator 1 t := by
    intro t x
    by_cases htx : t < h x
    · rw [Set.indicator_of_mem (show (t, x) ∈ S from htx),
        Set.indicator_of_mem (show t ∈ Iio (h x) from htx)]
      rfl
    · rw [Set.indicator_of_notMem (show (t, x) ∉ S from htx),
        Set.indicator_of_notMem (show t ∉ Iio (h x) from htx)]
  let F : ℝ → EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ≥0∞ := fun t x ↦
    ENNReal.ofReal (deriv γ (h x - t)) * ENNReal.ofReal (D x) +
      ENNReal.ofReal (K' x) * S.indicator 1 (t, x)
  have hFm : AEMeasurable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod μ) := by
    have h1 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin (n + ℓ)) ↦ ENNReal.ofReal (deriv γ (h p.2 - p.1)) :=
      (hγ'c.measurable.comp
        ((hhc.measurable.comp measurable_snd).sub measurable_fst)).ennreal_ofReal
    have h2 : AEMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin (n + ℓ)) ↦ ENNReal.ofReal (D p.2))
        ((volume.restrict (Ioi (0 : ℝ))).prod μ) :=
      hDi.aemeasurable.ennreal_ofReal.comp_snd
    have h3 : AEMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin (n + ℓ)) ↦ ENNReal.ofReal (K' p.2))
        ((volume.restrict (Ioi (0 : ℝ))).prod μ) :=
      hK'i.aemeasurable.ennreal_ofReal.comp_snd
    have h4 : Measurable (S.indicator (1 : ℝ × EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ≥0∞)) :=
      measurable_one.indicator hSm
    exact (h1.aemeasurable.mul h2).add (h3.mul h4.aemeasurable)
  have hlevel : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal ((∫ x, deriv γ (h x - t) * D x ∂μ) +
      ∫ x in {x | t < h x}, K x ∂μ) = ∫⁻ x, F t x ∂μ := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have hgc : Continuous fun x ↦ deriv γ (h x - t) := hγ'c.comp (hhc.sub continuous_const)
    have hgs : HasCompactSupport fun x ↦ deriv γ (h x - t) := by
      refine hhcs.comp_left (g := fun s ↦ deriv γ (s - t)) ?_
      show deriv γ (0 - t) = 0
      rw [zero_sub]
      exact hγ'neg _ (neg_lt_zero.2 ht0)
    obtain ⟨c, hc⟩ := hgc.bounded_above_of_compact_support hgs
    have hPi : Integrable (fun x ↦ deriv γ (h x - t) * D x) μ :=
      hDi.bdd_mul hgc.aestronglyMeasurable (Eventually.of_forall hc)
    have hP0 : 0 ≤ ∫ x, deriv γ (h x - t) * D x ∂μ :=
      integral_nonneg fun x ↦ mul_nonneg (hγ'0 _) (hD0 x)
    have hRi : IntegrableOn K {x | t < h x} μ := hKi.mono_set (hMsub t ht0.le)
    have hR0 : 0 ≤ ∫ x in {x | t < h x}, K x ∂μ := integral_nonneg fun x ↦ hK0 x
    rw [ENNReal.ofReal_add hP0 hR0, ofReal_integral_eq_lintegral_ofReal hPi
        (Eventually.of_forall fun x ↦ mul_nonneg (hγ'0 _) (hD0 x)),
      ofReal_integral_eq_lintegral_ofReal hRi (Eventually.of_forall fun x ↦ hK0 x),
      ← lintegral_indicator (hMm t)]
    have hsplit : ∫⁻ x, F t x ∂μ =
        ∫⁻ x, ENNReal.ofReal (deriv γ (h x - t)) * ENNReal.ofReal (D x) ∂μ +
          ∫⁻ x, ENNReal.ofReal (K' x) * S.indicator 1 (t, x) ∂μ :=
      lintegral_add_left' ((hgc.measurable.ennreal_ofReal).aemeasurable.mul
        hDi.aemeasurable.ennreal_ofReal) _
    rw [hsplit]
    congr 1
    · exact lintegral_congr fun x ↦ ENNReal.ofReal_mul (hγ'0 _)
    · refine lintegral_congr fun x ↦ ?_
      by_cases htx : t < h x
      · rw [Set.indicator_of_mem (show x ∈ {x | t < h x} from htx),
          Set.indicator_of_mem (show (t, x) ∈ S from htx), hK'eq,
          Set.indicator_of_mem (hMsub t ht0.le htx)]
        simp
      · rw [Set.indicator_of_notMem (show x ∉ {x | t < h x} from htx),
          Set.indicator_of_notMem (show (t, x) ∉ S from htx), mul_zero]
  have hpoint : ∀ x, ∫⁻ t in Ioi (0 : ℝ), F t x ≤
      ENNReal.ofReal (D x) + ENNReal.ofReal (h x * K' x) := by
    intro x
    have hm : Measurable fun t : ℝ ↦ ENNReal.ofReal (deriv γ (h x - t)) * ENNReal.ofReal (D x) :=
      ((hγ'c.measurable.comp (measurable_const.sub measurable_id)).ennreal_ofReal).mul_const _
    have hsplit : ∫⁻ t in Ioi (0 : ℝ), F t x =
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (deriv γ (h x - t))) * ENNReal.ofReal (D x) +
          ENNReal.ofReal (K' x) * ∫⁻ t in Ioi (0 : ℝ), (Iio (h x)).indicator 1 t := by
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp only [← hSx]
      exact lintegral_add_left' hm.aemeasurable _
    rw [hsplit, hB2, ENNReal.ofReal_mul (hh0 x), mul_comm (ENNReal.ofReal (K' x))]
    gcongr
    calc (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (deriv γ (h x - t))) * ENNReal.ofReal (D x)
        ≤ 1 * ENNReal.ofReal (D x) := by gcongr; exact hB1 _ (hh0 x)
      _ = ENNReal.ofReal (D x) := one_mul _
  obtain ⟨m, hm⟩ := hhc.bounded_above_of_compact_support hhcs
  have hhK'i : Integrable (fun x ↦ h x * K' x) μ :=
    hK'i.bdd_mul hhc.aestronglyMeasurable (Eventually.of_forall hm)
  have hhKi : Integrable (fun x ↦ h x * K x) μ := by
    simpa only [hhK'] using hhK'i
  have hhK'0 : ∀ x, 0 ≤ h x * K' x := fun x ↦ mul_nonneg (hh0 x) (hK'0 x)
  calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((∫ x, deriv γ (h x - t) * D x ∂μ) +
        ∫ x in {x | t < h x}, K x ∂μ)
      = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, F t x ∂μ := setLIntegral_congr_fun measurableSet_Ioi hlevel
    _ = ∫⁻ x, (∫⁻ t in Ioi (0 : ℝ), F t x) ∂μ := lintegral_lintegral_swap hFm
    _ ≤ ∫⁻ x, (ENNReal.ofReal (D x) + ENNReal.ofReal (h x * K' x)) ∂μ := lintegral_mono hpoint
    _ = ENNReal.ofReal (∫ x, D x ∂μ) + ENNReal.ofReal (∫ x, h x * K' x ∂μ) := by
      rw [lintegral_add_left' hDi.aemeasurable.ennreal_ofReal,
        ofReal_integral_eq_lintegral_ofReal hDi (Eventually.of_forall hD0),
        ofReal_integral_eq_lintegral_ofReal hhK'i (Eventually.of_forall hhK'0)]
    _ = ENNReal.ofReal (∫ x, (D x + h x * K x) ∂μ) := by
      rw [← ENNReal.ofReal_add (integral_nonneg hD0) (integral_nonneg hhK'0),
        integral_add hDi hhKi]
      simp only [hhK']

private theorem level_layer_cake : ∀ (μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (h : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) (ε : ℝ), 2 ≤ n → IsFiniteMeasureOnCompacts μ → Continuous h → HasCompactSupport h → (∀ x, 0 ≤ h x) → 0 < ε → ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((t + ε) ^ ((n : ℝ) - 1)⁻¹ * μ.real {x | t + ε < h x}) = ENNReal.ofReal (((n : ℝ) - 1) / n * ∫ x in {x | ε < h x}, (h x ^ ((n : ℝ) / ((n : ℝ) - 1)) - ε ^ ((n : ℝ) / ((n : ℝ) - 1))) ∂μ) := by
  intro μ h ε hn hμ hh hhc hh0 hε
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  set b : ℝ := ((n : ℝ) - 1)⁻¹ with hb_def
  set p : ℝ := (n : ℝ) / ((n : ℝ) - 1) with hp_def
  have hb : 0 < b := inv_pos.2 hn1
  have hp : 0 < p := div_pos hn0 hn1
  have hbp : b + 1 = p := by
    rw [hb_def, hp_def]
    field_simp
    ring
  have hpinv : p⁻¹ = ((n : ℝ) - 1) / n := by rw [hp_def, inv_div]
  have hK : IsCompact (tsupport h) := hhc.isCompact
  have hsubK : ∀ s, 0 < s → {x | s < h x} ⊆ tsupport h := fun s hs x (hx : s < h x) ↦
    subset_tsupport h (hs.trans hx).ne'
  have hfin : ∀ s, 0 < s → μ {x | s < h x} ≠ ⊤ := fun s hs ↦
    ((measure_mono (hsubK s hs)).trans_lt hK.measure_lt_top).ne
  have hM : MeasurableSet {x | ε < h x} := (isOpen_lt continuous_const hh).measurableSet
  have hg : Continuous fun t : ℝ ↦ (t + ε) ^ b :=
    (continuous_id.add continuous_const).rpow_const fun _ ↦ Or.inr hb.le
  have step3 :
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((t + ε) ^ b * μ.real {x | t + ε < h x}) =
      ∫⁻ t in Ioi (0 : ℝ), μ {x | t < max (h x - ε) 0} * ENNReal.ofReal ((t + ε) ^ b) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hset : {x | t < max (h x - ε) 0} = {x | t + ε < h x} := by
      ext x
      change t < max (h x - ε) 0 ↔ t + ε < h x
      rw [lt_max_iff]
      constructor
      · rintro (hx | hx) <;> linarith
      · intro hx
        left
        linarith
    rw [hset, ENNReal.ofReal_mul (Real.rpow_nonneg (show (0 : ℝ) ≤ t + ε by linarith) b),
      ofReal_measureReal (hfin (t + ε) (by linarith)), mul_comm]
  have step4 : ∫⁻ x, ENNReal.ofReal (∫ t in (0 : ℝ)..max (h x - ε) 0, (t + ε) ^ b) ∂μ =
      ∫⁻ t in Ioi (0 : ℝ), μ {x | t < max (h x - ε) 0} * ENNReal.ofReal ((t + ε) ^ b) :=
    lintegral_comp_eq_lintegral_meas_lt_mul μ (f := fun x ↦ max (h x - ε) 0)
      (g := fun t ↦ (t + ε) ^ b) (ae_of_all _ fun x ↦ le_max_right _ _)
      ((hh.sub continuous_const).max continuous_const).measurable.aemeasurable
      (fun t _ ↦ hg.intervalIntegrable 0 t)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦
        show 0 ≤ (t + ε) ^ b from Real.rpow_nonneg (by linarith) b)
  have step5 : ∀ x, ENNReal.ofReal (∫ t in (0 : ℝ)..max (h x - ε) 0, (t + ε) ^ b) =
      {x | ε < h x}.indicator
        (fun x ↦ ENNReal.ofReal (((n : ℝ) - 1) / n * (h x ^ p - ε ^ p))) x := by
    intro x
    by_cases hx : ε < h x
    · rw [indicator_of_mem (show x ∈ {x | ε < h x} from hx),
        max_eq_left (by linarith : (0 : ℝ) ≤ h x - ε)]
      congr 1
      calc ∫ t in (0 : ℝ)..h x - ε, (t + ε) ^ b
          = ∫ u in (0 + ε)..(h x - ε + ε), u ^ b :=
            intervalIntegral.integral_comp_add_right (fun u ↦ u ^ b) ε
        _ = ∫ u in ε..h x, u ^ b := by rw [zero_add, sub_add_cancel]
        _ = (h x ^ (b + 1) - ε ^ (b + 1)) / (b + 1) := integral_rpow (Or.inl (by linarith))
        _ = ((n : ℝ) - 1) / n * (h x ^ p - ε ^ p) := by
            rw [hbp, div_eq_mul_inv, mul_comm, hpinv]
    · rw [indicator_of_notMem (show x ∉ {x | ε < h x} from hx),
        max_eq_right (by linarith : h x - ε ≤ 0), intervalIntegral.integral_same,
        ENNReal.ofReal_zero]
  have hcont : Continuous fun x ↦ ((n : ℝ) - 1) / n * (h x ^ p - ε ^ p) :=
    continuous_const.mul ((hh.rpow_const fun _ ↦ Or.inr hp.le).sub continuous_const)
  have hint : IntegrableOn (fun x ↦ ((n : ℝ) - 1) / n * (h x ^ p - ε ^ p)) {x | ε < h x} μ :=
    (hcont.continuousOn.integrableOn_compact hK).mono_set (hsubK ε hε)
  have hnn :
      0 ≤ᵐ[μ.restrict {x | ε < h x}] fun x ↦ ((n : ℝ) - 1) / n * (h x ^ p - ε ^ p) :=
    ae_restrict_of_forall_mem hM fun x (hx : ε < h x) ↦
      mul_nonneg (div_nonneg hn1.le hn0.le) (sub_nonneg.2 (Real.rpow_le_rpow hε.le hx.le hp.le))
  rw [step3, ← step4, lintegral_congr step5, lintegral_indicator hM,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul]

private theorem level_integral_bound : ∀ (μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (h D K : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) (γ : ℝ → ℝ) (C ε : ℝ), 2 ≤ n → IsFiniteMeasureOnCompacts μ → Continuous h → HasCompactSupport h → (∀ x, 0 ≤ h x) → (∀ x, 0 ≤ D x) → Integrable D μ → (∀ x, 0 ≤ K x) → IntegrableOn K (tsupport h) μ → ContDiff ℝ 1 γ → Monotone γ → (∀ s, 0 ≤ γ s ∧ γ s ≤ 1) → (∀ s, s ≤ 0 → γ s = 0) → 0 ≤ C → 0 < ε → (∀ t : ℝ, 0 ≤ t → μ.real {x | t + ε < h x} ≤ C * (μ.real {x | t < h x}) ^ (n : ℝ)⁻¹ * ((∫ x, deriv γ (h x - t) * D x ∂μ) + ∫ x in {x | t < h x}, K x ∂μ)) → ((n : ℝ) - 1) / n * ∫ x in {x | ε < h x}, (h x ^ ((n : ℝ) / ((n : ℝ) - 1)) - ε ^ ((n : ℝ) / ((n : ℝ) - 1))) ∂μ ≤ C * (∫ x in {x | 0 < h x}, (h x + ε) ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ) ^ (n : ℝ)⁻¹ * ∫ x, (D x + h x * K x) ∂μ := by
  intro μ h D K γ C ε hn hμ hhc hhcs hh0 hD0 hDi hK0 hKi hγ hγm hγb hγ0 hC hε hlev
  set A : ℝ := C * (∫ x in {x | 0 < h x}, (h x + ε) ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ) ^ (n : ℝ)⁻¹
  set J : ℝ := ∫ x, (D x + h x * K x) ∂μ
  have hA : 0 ≤ A := mul_nonneg hC (Real.rpow_nonneg
    (integral_nonneg fun x ↦ Real.rpow_nonneg (by linarith [hh0 x]) _) _)
  have hJ : 0 ≤ J := integral_nonneg fun x ↦ add_nonneg (hD0 x) (mul_nonneg (hh0 x) (hK0 x))
  have hweight : ∀ t : ℝ, 0 ≤ t → (t + ε) ^ ((n : ℝ) - 1)⁻¹ * μ.real {x | t + ε < h x} ≤
      A * ((∫ x, deriv γ (h x - t) * D x ∂μ) + ∫ x in {x | t < h x}, K x ∂μ) := by
    intro t ht
    have hb : 0 ≤ (t + ε) ^ ((n : ℝ) - 1)⁻¹ := Real.rpow_nonneg (by linarith) _
    have hPR : 0 ≤ (∫ x, deriv γ (h x - t) * D x ∂μ) + ∫ x in {x | t < h x}, K x ∂μ :=
      add_nonneg (integral_nonneg fun x ↦ mul_nonneg hγm.deriv_nonneg (hD0 x))
        (integral_nonneg fun x ↦ hK0 x)
    calc (t + ε) ^ ((n : ℝ) - 1)⁻¹ * μ.real {x | t + ε < h x}
        ≤ (t + ε) ^ ((n : ℝ) - 1)⁻¹ * (C * (μ.real {x | t < h x}) ^ (n : ℝ)⁻¹ *
            ((∫ x, deriv γ (h x - t) * D x ∂μ) + ∫ x in {x | t < h x}, K x ∂μ)) :=
          mul_le_mul_of_nonneg_left (hlev t ht) hb
      _ = C * ((t + ε) ^ ((n : ℝ) - 1)⁻¹ * (μ.real {x | t < h x}) ^ (n : ℝ)⁻¹) *
            ((∫ x, deriv γ (h x - t) * D x ∂μ) + ∫ x in {x | t < h x}, K x ∂μ) := by ring
      _ ≤ A * ((∫ x, deriv γ (h x - t) * D x ∂μ) + ∫ x in {x | t < h x}, K x ∂μ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (level_moment_factor μ h ε t hn hμ hhc hhcs hh0 hε ht) hC) hPR
  have hint : ENNReal.ofReal (((n : ℝ) - 1) / n * ∫ x in {x | ε < h x},
      (h x ^ ((n : ℝ) / ((n : ℝ) - 1)) - ε ^ ((n : ℝ) / ((n : ℝ) - 1))) ∂μ) ≤
      ENNReal.ofReal (A * J) := by
    rw [← level_layer_cake μ h ε hn hμ hhc hhcs hh0 hε,
      ENNReal.ofReal_mul hA]
    calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((t + ε) ^ ((n : ℝ) - 1)⁻¹ *
          μ.real {x | t + ε < h x})
        ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal A *
            ENNReal.ofReal ((∫ x, deriv γ (h x - t) * D x ∂μ) + ∫ x in {x | t < h x}, K x ∂μ) :=
          setLIntegral_mono' measurableSet_Ioi fun t ht ↦ by
            rw [← ENNReal.ofReal_mul hA]
            exact ENNReal.ofReal_le_ofReal (hweight t (mem_Ioi.1 ht).le)
      _ = ENNReal.ofReal A * ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal ((∫ x, deriv γ (h x - t) * D x ∂μ) + ∫ x in {x | t < h x}, K x ∂μ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal J :=
          mul_le_mul_right (level_energy_tonelli μ h D K γ hμ hhc hhcs hh0
            hD0 hDi hK0 hKi hγ hγm hγb hγ0) _
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA hJ)).1 hint

private theorem of_level_integral_bounds : ∀ (μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (h : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) (C J : ℝ), 2 ≤ n → IsFiniteMeasureOnCompacts μ → Continuous h → HasCompactSupport h → (∀ x, 0 ≤ h x) → 0 ≤ C → 0 ≤ J → (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ((n : ℝ) - 1) / n * ∫ x in {x | ε < h x}, (h x ^ ((n : ℝ) / ((n : ℝ) - 1)) - ε ^ ((n : ℝ) / ((n : ℝ) - 1))) ∂μ ≤ C * (∫ x in {x | 0 < h x}, (h x + ε) ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ) ^ (n : ℝ)⁻¹ * J) → (∫ x, h x ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ) ^ (((n : ℝ) - 1) / n) ≤ (n : ℝ) / ((n : ℝ) - 1) * C * J := by
  intro μ h C J hn hμ hc hcs hnn hC hJ hbound
  have hn1 : (1 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn0 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  set p : ℝ := (n : ℝ) / ((n : ℝ) - 1) with hp
  have hp0 : 0 < p := div_pos (by linarith) hn0
  have hpc : Continuous fun x ↦ h x ^ p := hc.rpow_const fun _ ↦ Or.inr hp0.le
  have hpi : Integrable (fun x ↦ h x ^ p) μ :=
    hpc.integrable_of_hasCompactSupport
      (hcs.comp_left (g := fun y : ℝ ↦ y ^ p) (Real.zero_rpow hp0.ne'))
  have hmeas : ∀ s : ℝ, MeasurableSet {x | s < h x} := fun s ↦
    (isOpen_lt continuous_const hc).measurableSet
  set e : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) with he
  have he0 : ∀ k, 0 < e k := fun k ↦ by positivity
  have he1 : ∀ k, e k ≤ 1 := fun k ↦ by
    rw [he, div_le_one (by positivity)]
    linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have helim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlimA : Tendsto (fun k ↦ ∫ x in {x | e k < h x}, (h x ^ p - e k ^ p) ∂μ) atTop
      (𝓝 (∫ x, h x ^ p ∂μ)) := by
    have hind : (fun k ↦ ∫ x in {x | e k < h x}, (h x ^ p - e k ^ p) ∂μ) =
        fun k ↦ ∫ x, {x | e k < h x}.indicator (fun x ↦ h x ^ p - e k ^ p) x ∂μ :=
      funext fun k ↦ (integral_indicator (hmeas (e k))).symm
    rw [hind]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ h x ^ p)
      (fun k ↦ ((hpc.sub continuous_const).aestronglyMeasurable).indicator (hmeas (e k))) hpi
      (fun k ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · by_cases hx : e k < h x
      · rw [indicator_of_mem (show x ∈ {x | e k < h x} from hx), Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow (he0 k).le hx.le hp0.le))]
        linarith [Real.rpow_nonneg (he0 k).le p]
      · rw [indicator_of_notMem (show x ∉ {x | e k < h x} from hx), norm_zero]
        exact Real.rpow_nonneg (hnn x) p
    · rcases (hnn x).lt_or_eq with hx | hx
      · have hlim : Tendsto (fun k ↦ h x ^ p - e k ^ p) atTop (𝓝 (h x ^ p - 0)) :=
          tendsto_const_nhds.sub (helim.rpow_const_nhds_zero hp0)
        rw [sub_zero] at hlim
        refine hlim.congr' ?_
        filter_upwards [helim.eventually (eventually_lt_nhds hx)] with k hk
        exact (indicator_of_mem (show x ∈ {x | e k < h x} from hk)
          (fun x ↦ h x ^ p - e k ^ p)).symm
      · have hzero : ∀ k, {x | e k < h x}.indicator (fun x ↦ h x ^ p - e k ^ p) x = 0 :=
          fun k ↦ indicator_of_notMem (s := {x | e k < h x}) (a := x)
            (not_lt.2 (by rw [← hx]; exact (he0 k).le : h x ≤ e k)) _
        simp only [hzero, ← hx, Real.zero_rpow hp0.ne']
        exact tendsto_const_nhds
  have hlimB : Tendsto (fun k ↦ ∫ x in {x | 0 < h x}, (h x + e k) ^ p ∂μ) atTop
      (𝓝 (∫ x, h x ^ p ∂μ)) := by
    have hsub : {x | 0 < h x} ⊆ tsupport h := fun x hx ↦ subset_tsupport h (ne_of_gt hx)
    have hbi : IntegrableOn (fun x ↦ (h x + 1) ^ p) {x | 0 < h x} μ :=
      (((hc.add continuous_const).rpow_const fun _ ↦ Or.inr hp0.le).continuousOn
        |>.integrableOn_compact hcs.isCompact).mono_set hsub
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {x | 0 < h x}) fun x hx ↦ by
      rw [show h x = 0 from le_antisymm (not_lt.1 hx) (hnn x), Real.zero_rpow hp0.ne']]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (h x + 1) ^ p)
      (fun k ↦ ((hc.add continuous_const).rpow_const fun _ ↦ Or.inr hp0.le).aestronglyMeasurable)
      hbi (fun k ↦ (ae_restrict_iff' (hmeas 0)).2 (Eventually.of_forall fun x hx ↦ ?_))
      (Eventually.of_forall fun x ↦ ?_)
    · have hx0 : 0 ≤ h x + e k := by linarith [he0 k, hnn x]
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0 p)]
      exact Real.rpow_le_rpow hx0 (by linarith [he1 k]) hp0.le
    · have hlim := (tendsto_const_nhds (x := h x)).add helim |>.rpow_const (p := p) (Or.inr hp0.le)
      simpa only [add_zero] using hlim
  set Q := ∫ x, h x ^ p ∂μ
  have hkey : ((n : ℝ) - 1) / n * Q ≤ C * Q ^ (n : ℝ)⁻¹ * J :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul hlimA)
      ((tendsto_const_nhds.mul (hlimB.rpow_const (Or.inr (by positivity)))).mul tendsto_const_nhds)
      fun k ↦ hbound (e k) (he0 k) (he1 k)
  have hQ0 : 0 ≤ Q := integral_nonneg fun x ↦ Real.rpow_nonneg (hnn x) p
  have hA0 : 0 ≤ p * C * J := mul_nonneg (mul_nonneg hp0.le hC) hJ
  have hnne : (n : ℝ) ≠ 0 := by positivity
  rcases hQ0.eq_or_lt with hQe | hQpos
  · rw [← hQe, Real.zero_rpow (div_pos hn0 (by linarith)).ne']
    exact hA0
  · have hexp : ((n : ℝ) - 1) / n = 1 - (n : ℝ)⁻¹ := by field_simp
    have hpinv : p * (((n : ℝ) - 1) / n) = 1 := by rw [hp]; field_simp
    have hQn : 0 < Q ^ (n : ℝ)⁻¹ := Real.rpow_pos_of_pos hQpos _
    rw [hexp, Real.rpow_sub hQpos, Real.rpow_one, div_le_iff₀ hQn]
    calc Q = p * (((n : ℝ) - 1) / n * Q) := by rw [← mul_assoc, hpinv, one_mul]
      _ ≤ p * (C * Q ^ (n : ℝ)⁻¹ * J) := mul_le_mul_of_nonneg_left hkey hp0.le
      _ = p * C * J * Q ^ (n : ℝ)⁻¹ := by ring

private theorem energy_integrable : ∀ (μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))) (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (g : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ), IsFiniteMeasureOnCompacts μ → AEStronglyMeasurable (fun x ↦ (P x).starProjection) μ → IsOpen U → LocallyIntegrableOn H U μ → ContDiffOn ℝ 1 g U → HasCompactSupport g → tsupport g ⊆ U → ContDiff ℝ 1 g ∧ (∀ x, x ∉ tsupport g → (P x).starProjection (gradient g x) = 0) ∧ Integrable (fun x ↦ ‖(P x).starProjection (gradient g x)‖) μ ∧ Integrable (fun x ↦ g x * ‖H x‖) μ := by
  intro μ P U H g hfin hproj hU hH hg hgc hgU
  have hC1 : ContDiff ℝ 1 g := contDiff_iff_contDiffAt.2 fun x ↦ by
    by_cases hx : x ∈ U
    · exact hg.contDiffAt (hU.mem_nhds hx)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (hgU h))
  have hgrad0 : ∀ x, x ∉ tsupport g → gradient g x = 0 := fun x hx ↦ by
    simp [gradient, fderiv_of_notMem_tsupport ℝ hx]
  have hzero : ∀ x, x ∉ tsupport g → (P x).starProjection (gradient g x) = 0 := fun x hx ↦ by
    simp [hgrad0 x hx]
  have hgradc : Continuous (gradient g) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))).symm.continuous.comp
      (hC1.continuous_fderiv one_ne_zero)
  have hgradi : Integrable (gradient g) μ :=
    hgradc.integrable_of_hasCompactSupport (hgc.mono' fun x hx ↦ of_not_not fun h ↦ hx (hgrad0 x h))
  refine ⟨hC1, hzero, ?_, ?_⟩
  · refine hgradi.mono ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hproj.prodMk hgradc.aestronglyMeasurable)).norm
    · rw [norm_norm]
      exact Submodule.norm_starProjection_apply_le _ _
  · have hHK : IntegrableOn H (tsupport g) μ := hH.integrableOn_compact_subset hgU hgc
    exact (integrableOn_iff_integrable_of_support_subset fun x hx ↦
      subset_tsupport g (left_ne_zero_of_mul hx)).1
      (IntegrableOn.continuousOn_mul hC1.continuous.continuousOn hHK.norm hgc)

private theorem ae_exists_density_ge_one
    (V : RectifiableVarifold (E := EuclideanSpace ℝ (Fin (n + ℓ))) n) (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} (hU : IsOpen U)
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    {Pv : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hM : CountablyRectifiable n M) (hθ' : IsLocallyIntegrableMultiplicity n M θ)
    (hPm : AEMeasurable Pv ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
    (hPt : ∀ᵐ x ∂(μHE[n].restrict M), HasApproximateTangentSpaceAt n M x (Pv x).toSubmodule)
    (hVeq : V = RectifiableVarifold.ofTangentField hM hθ' hPm hPt)
    (hθ : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (M ∩ U), 1 ≤ θ x) :
    ∀ᵐ x ∂V.weight, x ∈ U → ∃ t : ℝ, 1 ≤ t ∧ Tendsto (fun ρ ↦ V.weight.real (closedBall x ρ) /
      (euclideanUnitBallVolume n * ρ ^ n)) (𝓝[>] 0) (𝓝 t) := by
  have hge : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M,
      x ∈ U → 1 ≤ θ x := by
    rw [← ae_restrict_iff' hU.measurableSet, Measure.restrict_restrict hU.measurableSet,
      Set.inter_comm U M]
    exact hθ
  have hac : V.weight ≪ (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M := by
    rw [hVeq, RectifiableVarifold.ofTangentField_weight]
    exact withDensity_absolutelyContinuous _ _
  refine hac.ae_le ?_
  filter_upwards [hge, RectifiableVarifold.weight_tendsto_density hM hθ' hPm hPt hn]
    with x hx hT hxU
  rw [← hVeq] at hT
  exact ⟨θ x, hx hxU, hT⟩

private theorem good_radius_calculus : ∀ (n : ℕ) (f k : ℝ → ℝ) (F : ℝ), 2 ≤ n →
    MonotoneOn f (Ioi 0) → MonotoneOn k (Ioi 0) → (∀ τ : ℝ, 0 < τ → 0 ≤ f τ ∧ f τ ≤ F) →
    (∀ τ : ℝ, 0 < τ → 0 ≤ k τ) →
    (∀ s r : ℝ, 0 < s → s ≤ r → f s / s ^ n ≤ f r / r ^ n + ∫ τ in Ioc s r, k τ / τ ^ n) →
    (∀ η : ℝ, η < 1 → ∃ᶠ s in 𝓝[>] (0 : ℝ), η < f s / s ^ n) →
    0 < F ∧ ∃ r : ℝ, 0 < r ∧ r < 2 * F ^ (n : ℝ)⁻¹ ∧ f (5 * r) ≤ 5 ^ n * F ^ (n : ℝ)⁻¹ * k r := by
  intro n f k F hn hf hk hfb hk0 ha hb
  have hF : 0 < F := by
    obtain ⟨s₀, hpos, hs₀⟩ := ((hb 0 (by norm_num)).and_eventually self_mem_nhdsWithin).exists
    have hs₀' : (0 : ℝ) < s₀ := hs₀
    have h1 : 0 < f s₀ := (div_pos_iff_of_pos_right (pow_pos hs₀' n)).mp hpos
    linarith [(hfb s₀ hs₀').2]
  refine ⟨hF, ?_⟩
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = 2 * F ^ (n : ℝ)⁻¹ := ⟨_, rfl⟩
  have hFr : F ^ (n : ℝ)⁻¹ = r₀ / 2 := by rw [hr₀]; ring
  have hr₀pos : 0 < r₀ := by rw [hr₀]; positivity
  have hr₀n : r₀ ^ n = 2 ^ n * F := by
    rw [hr₀, mul_pow, Real.rpow_inv_natCast_pow hF.le (by omega)]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = F / r₀ ^ n := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hP4 : P ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ 2 ^ n := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    have hPe : P = 1 / 2 ^ n := by rw [hP, hr₀n]; field_simp
    rw [hPe]
    exact one_div_le_one_div_of_le (by norm_num) h4
  rw [hFr]
  by_contra hcon
  have hbad : ∀ τ : ℝ, 0 < τ → τ < r₀ → 5 ^ n * (r₀ / 2) * k τ < f (5 * τ) := by
    intro τ hτ hτr
    by_contra hle
    exact hcon ⟨τ, hτ, by linarith, not_lt.mp hle⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun u ↦ f u / u ^ n := ⟨_, rfl⟩
  have hgv : ∀ u, g u = f u / u ^ n := fun u ↦ by rw [hg]
  have hg0 : ∀ u, 0 < u → 0 ≤ g u := fun u hu ↦ by
    rw [hgv]; exact div_nonneg (hfb u hu).1 (pow_pos hu n).le
  have hkey : ∀ τ : ℝ, 0 < τ → τ < r₀ → k τ / τ ^ n ≤ 2 / r₀ * g (5 * τ) := by
    intro τ hτ hτr
    have h := hbad τ hτ hτr
    have hτn : 0 < τ ^ n := pow_pos hτ n
    rw [hgv, mul_pow, div_le_iff₀ hτn]
    have e : 2 / r₀ * (f (5 * τ) / (5 ^ n * τ ^ n)) * τ ^ n = 2 * f (5 * τ) / (r₀ * 5 ^ n) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have e2 : k τ * (r₀ * 5 ^ n) = 2 * (5 ^ n * (r₀ / 2) * k τ) := by ring
    linarith
  have hint : ∀ φ : ℝ → ℝ, MonotoneOn φ (Ioi 0) → ∀ a b : ℝ, 0 < a → 0 < b →
      IntervalIntegrable (fun τ ↦ φ τ / τ ^ n) volume a b := by
    intro φ hφ a b ha hb
    have hsub : uIcc a b ⊆ Ioi 0 := by
      intro x hx
      rcases mem_uIcc.mp hx with h | h
      · exact lt_of_lt_of_le ha h.1
      · exact lt_of_lt_of_le hb h.1
    have h1 : IntervalIntegrable φ volume a b := (hφ.mono hsub).intervalIntegrable
    have h2 : ContinuousOn (fun τ : ℝ ↦ (τ ^ n)⁻¹) (uIcc a b) :=
      (continuous_pow n).continuousOn.inv₀ fun x hx ↦ pow_ne_zero n (ne_of_gt (hsub hx))
    simpa only [div_eq_mul_inv] using h1.mul_continuousOn h2
  have hgint : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable g volume a b := by
    intro a b ha hb; rw [hg]; exact hint f hf a b ha hb
  obtain ⟨s, hs2, hs⟩ :=
    ((hb (2 / 3) (by norm_num)).and_eventually (Ioo_mem_nhdsGT hr₀pos)).exists
  have hs0 : 0 < s := hs.1
  have hbdd : BddAbove (g '' Icc s r₀) := by
    refine ⟨F / s ^ n, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    have hτ0 : 0 < τ := lt_of_lt_of_le hs.1 hτ.1
    rw [hgv]
    calc f τ / τ ^ n ≤ F / τ ^ n := by gcongr; exact (hfb τ hτ0).2
      _ ≤ F / s ^ n := by gcongr; exact hτ.1
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = sSup (g '' Icc s r₀) := ⟨_, rfl⟩
  have hgS : ∀ τ ∈ Icc s r₀, g τ ≤ S := fun τ hτ ↦ hS ▸ le_csSup hbdd (mem_image_of_mem g hτ)
  have hS23 : 2 / 3 < S := lt_of_lt_of_le (by rw [hgv]; exact hs2) (hgS s ⟨le_rfl, hs.2.le⟩)
  have hJ1 : ∫ u in s..r₀, g u ≤ r₀ * S := by
    calc ∫ u in s..r₀, g u ≤ ∫ _ in s..r₀, S :=
          intervalIntegral.integral_mono_on hs.2.le (hgint s r₀ hs.1 hr₀pos)
            intervalIntegrable_const hgS
      _ = (r₀ - s) * S := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ r₀ * S := by nlinarith [hs.1]
  have hJ2 : ∫ u in r₀..5 * r₀, g u ≤ r₀ * P := by
    have hFint : IntervalIntegrable (fun u ↦ F / u ^ n) volume r₀ (5 * r₀) :=
      hint (fun _ ↦ F) monotoneOn_const r₀ (5 * r₀) hr₀pos (by positivity)
    have hfun : (fun u : ℝ ↦ F / u ^ n) = fun u ↦ F * u ^ (-(n : ℤ)) := by
      funext u; rw [zpow_neg, zpow_natCast, div_eq_mul_inv]
    have hA : r₀ ^ (-(n : ℤ) + 1) = r₀ / r₀ ^ n := by
      rw [zpow_add₀ hr₀pos.ne', zpow_neg, zpow_natCast, zpow_one]; ring
    have hB : 0 < (5 * r₀) ^ (-(n : ℤ) + 1) := zpow_pos (by positivity) _
    have hD : ((-(n : ℤ) : ℤ) : ℝ) + 1 ≤ -1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      push_cast; linarith
    have hq : ((5 * r₀) ^ (-(n : ℤ) + 1) - r₀ / r₀ ^ n) / (((-(n : ℤ) : ℤ) : ℝ) + 1) ≤
        r₀ / r₀ ^ n := by
      rw [div_le_iff_of_neg (by linarith)]
      have : 0 < r₀ / r₀ ^ n := by positivity
      nlinarith
    calc ∫ u in r₀..5 * r₀, g u ≤ ∫ u in r₀..5 * r₀, F / u ^ n := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (hgint r₀ (5 * r₀) hr₀pos (by positivity)) hFint fun u hu ↦ ?_
          have hu0 : 0 < u := lt_of_lt_of_le hr₀pos hu.1
          rw [hgv]; gcongr; exact (hfb u hu0).2
      _ = F * ∫ u in r₀..5 * r₀, u ^ (-(n : ℤ)) := by
          rw [hfun, intervalIntegral.integral_const_mul]
      _ = F * (((5 * r₀) ^ (-(n : ℤ) + 1) - r₀ ^ (-(n : ℤ) + 1)) / (((-(n : ℤ) : ℤ) : ℝ) + 1)) := by
          rw [integral_zpow (Or.inr ⟨by omega, notMem_uIcc_of_lt hr₀pos (by positivity)⟩)]
      _ ≤ F * (r₀ / r₀ ^ n) := by rw [hA]; gcongr
      _ = r₀ * P := by rw [hP]; ring
  have hstep : ∀ s' ∈ Icc s r₀, g s' ≤ 7 / 5 * P + 2 / 5 * S := by
    intro s' hs'
    have hs'pos : 0 < s' := lt_of_lt_of_le hs.1 hs'.1
    have h1 := ha s' r₀ hs'pos hs'.2
    rw [← intervalIntegral.integral_of_le hs'.2] at h1
    have h2 : f r₀ / r₀ ^ n ≤ P := by rw [hP]; gcongr; exact (hfb r₀ hr₀pos).2
    have h3 : ∫ τ in s'..r₀, k τ / τ ^ n ≤ ∫ τ in s'..r₀, 2 / r₀ * g (5 * τ) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hs'.2 (hint k hk s' r₀ hs'pos hr₀pos)
        ?_ fun τ hτ ↦ hkey τ (hs'pos.trans hτ.1) hτ.2
      have h := (hgint (5 * s') (5 * r₀) (by positivity) (by positivity)).comp_mul_left (c := 5)
      rw [mul_div_cancel_left₀ _ (by norm_num : (5 : ℝ) ≠ 0),
        mul_div_cancel_left₀ _ (by norm_num : (5 : ℝ) ≠ 0)] at h
      exact h.const_mul (2 / r₀)
    have h4 : ∫ τ in s'..r₀, 2 / r₀ * g (5 * τ) =
        2 / r₀ * (5⁻¹ * ∫ u in 5 * s'..5 * r₀, g u) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left g (by norm_num : (5 : ℝ) ≠ 0), smul_eq_mul]
    have h5 : ∫ u in 5 * s'..5 * r₀, g u ≤ r₀ * S + r₀ * P := by
      have e1 := intervalIntegral.integral_add_adjacent_intervals
        (hgint s (5 * s') hs.1 (by positivity)) (hgint (5 * s') (5 * r₀) (by positivity) (by positivity))
      have e2 := intervalIntegral.integral_add_adjacent_intervals
        (hgint s r₀ hs.1 hr₀pos) (hgint r₀ (5 * r₀) hr₀pos (by positivity))
      have e3 : 0 ≤ ∫ u in s..5 * s', g u :=
        intervalIntegral.integral_nonneg (by linarith [hs'.1])
          fun u hu ↦ hg0 u (lt_of_lt_of_le hs.1 hu.1)
      linarith
    have h6 : 2 / r₀ * (5⁻¹ * ∫ u in 5 * s'..5 * r₀, g u) ≤ 2 / 5 * (S + P) := by
      calc 2 / r₀ * (5⁻¹ * ∫ u in 5 * s'..5 * r₀, g u) ≤ 2 / r₀ * (5⁻¹ * (r₀ * S + r₀ * P)) := by
            gcongr
        _ = 2 / 5 * (S + P) := by field_simp
    rw [hgv]
    linarith
  have hSle : S ≤ 7 / 5 * P + 2 / 5 * S := by
    rw [hS]
    refine csSup_le ⟨g s, mem_image_of_mem g ⟨le_rfl, hs.2.le⟩⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩
    rw [← hS]
    exact hstep τ hτ
  linarith

private theorem monotonicity_inequality
    (V : RectifiableVarifold (E := EuclideanSpace ℝ (Fin (n + ℓ))) n)
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hP : V.HasAETangentPlane M P) {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))}
    {g : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ} {ζ : EuclideanSpace ℝ (Fin (n + ℓ))} {s r : ℝ}
    (hU : IsOpen U) (hH : V.toVarifold.hasGeneralizedMeanCurvatureIn U H)
    (hg : ContDiffOn ℝ 1 g U) (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ U)
    (hg0 : ∀ x, 0 ≤ g x) (hs : 0 < s) (hsr : s ≤ r) :
    (∫ x in closedBall ζ s, g x ∂V.weight) / s ^ n ≤
      (∫ x in closedBall ζ r, g x ∂V.weight) / r ^ n +
        ∫ τ in Ioc s r, (∫ x in closedBall ζ τ,
          (‖(P x).starProjection (gradient g x)‖ + g x * ‖H x‖) ∂V.weight) / τ ^ n := by
  have hfin : IsFiniteMeasureOnCompacts V.weight := inferInstance
  have hmeas : AEStronglyMeasurable (fun x ↦ (P x).starProjection) V.weight :=
    Grassmannian.continuous_starProjection.comp_aestronglyMeasurable hP.1.aestronglyMeasurable
  obtain ⟨hLint, -, hid⟩ :=
    V.weighted_monotonicity_identity hP hU hH hg (fun x hx ↦ hgU hx.1) hs hsr
  obtain ⟨-, -, hgrad, hgH⟩ := energy_integrable V.weight P U H g hfin hmeas hU hH.1 hg hgc hgU
  have hφ : Integrable (fun x ↦ ‖(P x).starProjection (gradient g x)‖ + g x * ‖H x‖) V.weight :=
    hgrad.add hgH
  have hφ0 : ∀ x, 0 ≤ ‖(P x).starProjection (gradient g x)‖ + g x * ‖H x‖ := fun x ↦
    add_nonneg (norm_nonneg _) (mul_nonneg (hg0 x) (norm_nonneg _))
  have hΦmono : Monotone fun τ : ℝ ↦
      ∫ x in closedBall ζ τ, (‖(P x).starProjection (gradient g x)‖ + g x * ‖H x‖) ∂V.weight :=
    fun τ τ' hττ' ↦ setIntegral_mono_set hφ.integrableOn (ae_of_all _ hφ0)
      (Eventually.of_forall (closedBall_subset_closedBall hττ'))
  have hΦint : IntegrableOn (fun τ ↦ (∫ x in closedBall ζ τ,
      (‖(P x).starProjection (gradient g x)‖ + g x * ‖H x‖) ∂V.weight) / τ ^ n) (Ioc s r) := by
    refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
      (hΦmono.measurable.div (continuous_pow n).measurable).aestronglyMeasurable
      (M := (∫ x, (‖(P x).starProjection (gradient g x)‖ + g x * ‖H x‖) ∂V.weight) / s ^ n)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_)
    have hτ0 : 0 < τ := hs.trans hτ.1
    have hΦ0 : 0 ≤ ∫ x in closedBall ζ τ, (‖(P x).starProjection (gradient g x)‖ + g x * ‖H x‖) ∂V.weight :=
      setIntegral_nonneg measurableSet_closedBall fun x _ ↦ hφ0 x
    rw [Real.norm_of_nonneg (div_nonneg hΦ0 (pow_nonneg hτ0.le n))]
    exact div_le_div₀ (integral_nonneg hφ0) (setIntegral_le_integral hφ (ae_of_all _ hφ0))
      (pow_pos hs n) (pow_le_pow_left₀ hs.le hτ.1.le n)
  have hA : 0 ≤ ∫ x in closedBall ζ r \ closedBall ζ s,
      g x * ((‖(P x).normalProjection (x - ζ)‖ ^ 2 / ‖x - ζ‖ ^ 2) / ‖x - ζ‖ ^ n) ∂V.weight :=
    integral_nonneg fun x ↦ mul_nonneg (hg0 x)
      (div_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_nonneg (norm_nonneg _) n))
  have hbound : ∀ τ ∈ Ioc s r,
      -((∫ x in closedBall ζ τ, inner ℝ (x - ζ) ((P x).starProjection (gradient g x) + g x • H x)
          ∂V.weight) / τ ^ (n + 1)) ≤
        (∫ x in closedBall ζ τ, (‖(P x).starProjection (gradient g x)‖ + g x * ‖H x‖) ∂V.weight) /
          τ ^ n := by
    intro τ hτ
    have hτ0 : 0 < τ := hs.trans hτ.1
    have hL : ‖∫ x in closedBall ζ τ, inner ℝ (x - ζ) ((P x).starProjection (gradient g x) + g x • H x)
        ∂V.weight‖ ≤
        τ * ∫ x in closedBall ζ τ, (‖(P x).starProjection (gradient g x)‖ + g x * ‖H x‖) ∂V.weight := by
      rw [← integral_const_mul]
      refine norm_integral_le_of_norm_le (hφ.const_mul τ).integrableOn
        (ae_restrict_of_forall_mem measurableSet_closedBall fun x hx ↦ ?_)
      calc ‖inner ℝ (x - ζ) ((P x).starProjection (gradient g x) + g x • H x)‖
          ≤ ‖x - ζ‖ * ‖(P x).starProjection (gradient g x) + g x • H x‖ := norm_inner_le_norm _ _
        _ ≤ τ * (‖(P x).starProjection (gradient g x)‖ + g x * ‖H x‖) := by
          refine mul_le_mul (mem_closedBall_iff_norm.mp hx)
            ((norm_add_le _ _).trans_eq ?_) (norm_nonneg _) hτ0.le
          rw [norm_smul, Real.norm_of_nonneg (hg0 x)]
    have hτn : 0 < τ ^ (n + 1) := pow_pos hτ0 _
    calc -((∫ x in closedBall ζ τ, inner ℝ (x - ζ) ((P x).starProjection (gradient g x) + g x • H x)
          ∂V.weight) / τ ^ (n + 1))
        ≤ ‖∫ x in closedBall ζ τ, inner ℝ (x - ζ) ((P x).starProjection (gradient g x) + g x • H x)
          ∂V.weight‖ / τ ^ (n + 1) := by
          rw [← neg_div, Real.norm_eq_abs]
          exact div_le_div_of_nonneg_right (neg_le_abs _) hτn.le
      _ ≤ (τ * ∫ x in closedBall ζ τ, (‖(P x).starProjection (gradient g x)‖ + g x * ‖H x‖) ∂V.weight) /
          τ ^ (n + 1) := div_le_div_of_nonneg_right hL hτn.le
      _ = (∫ x in closedBall ζ τ, (‖(P x).starProjection (gradient g x)‖ + g x * ‖H x‖) ∂V.weight) /
          τ ^ n := by rw [pow_succ', mul_div_mul_left _ _ hτ0.ne']
  have hJ : ∫ τ in Ioc s r, -((∫ x in closedBall ζ τ, inner ℝ (x - ζ)
        ((P x).starProjection (gradient g x) + g x • H x) ∂V.weight) / τ ^ (n + 1)) ≤
      ∫ τ in Ioc s r, (∫ x in closedBall ζ τ, (‖(P x).starProjection (gradient g x)‖ + g x * ‖H x‖)
        ∂V.weight) / τ ^ n :=
    setIntegral_mono_on hLint.neg hΦint measurableSet_Ioc hbound
  rw [integral_neg] at hJ
  linarith

private theorem covering_inequality : ∀ (μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
    (g φ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ), 2 ≤ n → IsFiniteMeasureOnCompacts μ → Continuous g →
    HasCompactSupport g → (∀ x, 0 ≤ g x) → (∀ x, 0 ≤ φ x) → Integrable φ μ →
    (∀ (ζ : EuclideanSpace ℝ (Fin (n + ℓ))) (s r : ℝ), 0 < s → s ≤ r →
      (∫ x in closedBall ζ s, g x ∂μ) / s ^ n ≤ (∫ x in closedBall ζ r, g x ∂μ) / r ^ n +
        ∫ τ in Ioc s r, (∫ x in closedBall ζ τ, φ x ∂μ) / τ ^ n) →
    (∀ᵐ ζ ∂μ, 1 ≤ g ζ → ∃ t : ℝ, 1 ≤ t ∧
      Tendsto (fun ρ ↦ μ.real (closedBall ζ ρ) / (euclideanUnitBallVolume n * ρ ^ n)) (𝓝[>] 0) (𝓝 t)) →
    ∫ x in {x | 1 ≤ g x}, g x ∂μ ≤
      5 ^ n * euclideanUnitBallVolume n ^ (-(n : ℝ)⁻¹) * (∫ x, g x ∂μ) ^ (n : ℝ)⁻¹ * ∫ x, φ x ∂μ := by
  intro μ g φ hn hμ hgc hgs hg0 hφ0 hφi hmono hdens
  have hgi : Integrable g μ := hgc.integrable_of_hasCompactSupport hgs
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  have hωi : 0 ≤ (euclideanUnitBallVolume n)⁻¹ := inv_nonneg.2 hω.le
  set Γ : ℝ := ∫ x, g x ∂μ
  have hΓ0 : 0 ≤ Γ := integral_nonneg hg0
  set F : ℝ := (euclideanUnitBallVolume n)⁻¹ * Γ with hF
  set K : ℝ := 5 ^ n * euclideanUnitBallVolume n ^ (-(n : ℝ)⁻¹) * Γ ^ (n : ℝ)⁻¹ with hK
  have hFK : 5 ^ n * F ^ (n : ℝ)⁻¹ = K := by
    rw [hF, hK, Real.mul_rpow hωi hΓ0, Real.inv_rpow hω.le, ← Real.rpow_neg hω.le, mul_assoc]
  have hK0 : 0 ≤ K := by
    rw [hK]
    have h1 : 0 ≤ euclideanUnitBallVolume n ^ (-(n : ℝ)⁻¹) := Real.rpow_nonneg hω.le _
    have h2 : 0 ≤ Γ ^ (n : ℝ)⁻¹ := Real.rpow_nonneg hΓ0 _
    positivity
  set A : Set (EuclideanSpace ℝ (Fin (n + ℓ))) := {x | 1 ≤ g x}
  have hA : MeasurableSet A := measurableSet_le measurable_const hgc.measurable
  have hgood : ∀ᵐ ζ ∂μ, ζ ∈ A → ∃ r : ℝ, 0 < r ∧ r ≤ 2 * F ^ (n : ℝ)⁻¹ ∧
      ∫ x in closedBall ζ (5 * r), g x ∂μ ≤ K * ∫ x in closedBall ζ r, φ x ∂μ := by
    filter_upwards [hdens] with ζ hζ hgζ
    replace hgζ : 1 ≤ g ζ := hgζ
    obtain ⟨t, ht1, htend⟩ := hζ hgζ
    have hfm : MonotoneOn (fun τ ↦ (euclideanUnitBallVolume n)⁻¹ * ∫ x in closedBall ζ τ, g x ∂μ) (Ioi 0) :=
      fun a _ b _ hab ↦ mul_le_mul_of_nonneg_left (setIntegral_mono_set hgi.integrableOn
        (ae_of_all _ fun x ↦ hg0 x) (closedBall_subset_closedBall hab).eventuallySubset) hωi
    have hkm : MonotoneOn (fun τ ↦ (euclideanUnitBallVolume n)⁻¹ * ∫ x in closedBall ζ τ, φ x ∂μ) (Ioi 0) :=
      fun a _ b _ hab ↦ mul_le_mul_of_nonneg_left (setIntegral_mono_set hφi.integrableOn
        (ae_of_all _ fun x ↦ hφ0 x) (closedBall_subset_closedBall hab).eventuallySubset) hωi
    have hfb : ∀ τ : ℝ, 0 < τ → 0 ≤ (euclideanUnitBallVolume n)⁻¹ * (∫ x in closedBall ζ τ, g x ∂μ) ∧
        (euclideanUnitBallVolume n)⁻¹ * (∫ x in closedBall ζ τ, g x ∂μ) ≤ F := fun τ _ ↦
      ⟨mul_nonneg hωi (setIntegral_nonneg measurableSet_closedBall fun x _ ↦ hg0 x),
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hgi (ae_of_all _ hg0)) hωi⟩
    have hkb : ∀ τ : ℝ, 0 < τ → 0 ≤ (euclideanUnitBallVolume n)⁻¹ * ∫ x in closedBall ζ τ, φ x ∂μ := fun τ _ ↦
      mul_nonneg hωi (setIntegral_nonneg measurableSet_closedBall fun x _ ↦ hφ0 x)
    have hint : ∀ s r : ℝ, 0 < s → s ≤ r →
        (euclideanUnitBallVolume n)⁻¹ * (∫ x in closedBall ζ s, g x ∂μ) / s ^ n ≤
          (euclideanUnitBallVolume n)⁻¹ * (∫ x in closedBall ζ r, g x ∂μ) / r ^ n +
            ∫ τ in Ioc s r, (euclideanUnitBallVolume n)⁻¹ * (∫ x in closedBall ζ τ, φ x ∂μ) / τ ^ n := by
      intro s r hs hsr
      have h := mul_le_mul_of_nonneg_left (hmono ζ s r hs hsr) hωi
      simp_rw [mul_div_assoc]
      rw [integral_const_mul, ← mul_add]
      exact h
    have hlow : ∀ η : ℝ, η < 1 →
        ∃ᶠ s in 𝓝[>] (0 : ℝ), η < (euclideanUnitBallVolume n)⁻¹ * (∫ x in closedBall ζ s, g x ∂μ) / s ^ n := by
      intro η hη
      refine Eventually.frequently ?_
      rcases lt_or_ge η 0 with hη0 | hη0
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have hs0 : (0 : ℝ) < s := hs
        have hI : 0 ≤ ∫ x in closedBall ζ s, g x ∂μ :=
          setIntegral_nonneg measurableSet_closedBall fun x _ ↦ hg0 x
        have : 0 ≤ (euclideanUnitBallVolume n)⁻¹ * (∫ x in closedBall ζ s, g x ∂μ) / s ^ n := by positivity
        linarith
      · set η₁ : ℝ := (1 + η) / 2 with hη₁
        have hη₁pos : 0 < η₁ := by rw [hη₁]; linarith
        have hη₁g : η₁ < g ζ := by rw [hη₁]; linarith
        have hcont : ∀ᶠ x in 𝓝 ζ, η₁ < g x := hgc.continuousAt.eventually (lt_mem_nhds hη₁g)
        obtain ⟨δ, hδ, hδball⟩ := Metric.eventually_nhds_iff_ball.1 hcont
        have hlt : η / η₁ < t := by
          rw [div_lt_iff₀ hη₁pos, hη₁]
          nlinarith
        have hratio : ∀ᶠ s in 𝓝[>] (0 : ℝ),
            η / η₁ < μ.real (closedBall ζ s) / (euclideanUnitBallVolume n * s ^ n) :=
          htend.eventually (lt_mem_nhds hlt)
        have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < δ := nhdsWithin_le_nhds (Iio_mem_nhds hδ)
        filter_upwards [hratio, hsmall, self_mem_nhdsWithin] with s hs1 hs2 hs3
        have hs0 : (0 : ℝ) < s := hs3
        have hsn : (0 : ℝ) < s ^ n := pow_pos hs0 n
        have hgint : IntegrableOn g (closedBall ζ s) μ :=
          hgc.continuousOn.integrableOn_compact (isCompact_closedBall ζ s)
        have hge : η₁ * μ.real (closedBall ζ s) ≤ ∫ x in closedBall ζ s, g x ∂μ :=
          setIntegral_ge_of_const_le_real measurableSet_closedBall measure_closedBall_lt_top.ne
            (fun x hx ↦ (hδball x (closedBall_subset_ball hs2 hx)).le) hgint
        calc η = η₁ * (η / η₁) := by field_simp
          _ < η₁ * (μ.real (closedBall ζ s) / (euclideanUnitBallVolume n * s ^ n)) :=
              mul_lt_mul_of_pos_left hs1 hη₁pos
          _ = (euclideanUnitBallVolume n)⁻¹ * (η₁ * μ.real (closedBall ζ s)) / s ^ n := by field_simp
          _ ≤ (euclideanUnitBallVolume n)⁻¹ * (∫ x in closedBall ζ s, g x ∂μ) / s ^ n := by gcongr
    obtain ⟨_, r, hr0, hrR, hr⟩ := good_radius_calculus n
      (fun τ ↦ (euclideanUnitBallVolume n)⁻¹ * ∫ x in closedBall ζ τ, g x ∂μ)
      (fun τ ↦ (euclideanUnitBallVolume n)⁻¹ * ∫ x in closedBall ζ τ, φ x ∂μ) F hn hfm hkm hfb hkb hint hlow
    refine ⟨r, hr0, hrR.le, ?_⟩
    have h2 := mul_le_mul_of_nonneg_left hr hω.le
    have hωω : euclideanUnitBallVolume n * (euclideanUnitBallVolume n)⁻¹ = 1 := mul_inv_cancel₀ hω.ne'
    calc ∫ x in closedBall ζ (5 * r), g x ∂μ
        = euclideanUnitBallVolume n * ((euclideanUnitBallVolume n)⁻¹ * ∫ x in closedBall ζ (5 * r), g x ∂μ) := by
          rw [← mul_assoc, hωω, one_mul]
      _ ≤ euclideanUnitBallVolume n * (5 ^ n * F ^ (n : ℝ)⁻¹ * ((euclideanUnitBallVolume n)⁻¹ * ∫ x in closedBall ζ r, φ x ∂μ)) := h2
      _ = K * ∫ x in closedBall ζ r, φ x ∂μ := by
          rw [hFK, mul_left_comm, ← mul_assoc (euclideanUnitBallVolume n), hωω, one_mul]
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  have hgood' : ∀ ζ ∈ A \ N, ∃ r : ℝ, 0 < r ∧ r ≤ 2 * F ^ (n : ℝ)⁻¹ ∧
      ∫ x in closedBall ζ (5 * r), g x ∂μ ≤ K * ∫ x in closedBall ζ r, φ x ∂μ := by
    intro ζ hζ
    by_contra hbad
    exact hζ.2 (hNsub fun h ↦ hbad (h hζ.1))
  choose! r hr0 hrR hrb using hgood'
  obtain ⟨D, hDA, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (A \ N) id r (2 * F ^ (n : ℝ)⁻¹) hrR 5 (by norm_num)
  have hDc : D.Countable := hdisj.countable_of_nonempty_interior fun x hx ↦
    (nonempty_ball.mpr (hr0 x (hDA hx))).mono ball_subset_interior_closedBall
  have : Countable D := hDc.to_subtype
  have hcover : A \ N ⊆ ⋃ b : D, closedBall b.val (5 * r b) := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := hcov a ha
    exact mem_iUnion.mpr ⟨⟨b, hb⟩, hab (mem_closedBall_self (hr0 a ha).le)⟩
  have hdisj' : Pairwise fun b c : D ↦ Disjoint (closedBall b.val (r b)) (closedBall c.val (r c)) :=
    fun b c hbc ↦ hdisj b.property c.property (Subtype.coe_ne_coe.mpr hbc)
  set νg : Measure (EuclideanSpace ℝ (Fin (n + ℓ))) := μ.withDensity fun x ↦ ENNReal.ofReal (g x) with hνg
  set νφ : Measure (EuclideanSpace ℝ (Fin (n + ℓ))) := μ.withDensity fun x ↦ ENNReal.ofReal (φ x) with hνφ
  have hconvg : ∀ S, MeasurableSet S → ENNReal.ofReal (∫ x in S, g x ∂μ) = νg S := fun S hS ↦ by
    rw [hνg, withDensity_apply _ hS]
    exact ofReal_integral_eq_lintegral_ofReal hgi.integrableOn (ae_of_all _ fun x ↦ hg0 x)
  have hconvφ : ∀ S, MeasurableSet S → ENNReal.ofReal (∫ x in S, φ x ∂μ) = νφ S := fun S hS ↦ by
    rw [hνφ, withDensity_apply _ hS]
    exact ofReal_integral_eq_lintegral_ofReal hφi.integrableOn (ae_of_all _ fun x ↦ hφ0 x)
  have hball : ∀ b ∈ D,
      νg (closedBall b (5 * r b)) ≤ ENNReal.ofReal K * νφ (closedBall b (r b)) := by
    intro b hb
    rw [← hconvg _ measurableSet_closedBall, ← hconvφ _ measurableSet_closedBall,
      ← ENNReal.ofReal_mul hK0]
    exact ENNReal.ofReal_le_ofReal (hrb b (hDA hb))
  have hN : νg N = 0 := by
    rw [hνg, withDensity_apply _ hNm, Measure.restrict_eq_zero.mpr hN0, lintegral_zero_measure]
  have hsum : νg A ≤ ENNReal.ofReal K * νφ univ :=
    calc νg A ≤ νg (A \ N ∪ N) := measure_mono fun x hx ↦ by
            by_cases hxN : x ∈ N
            · exact Or.inr hxN
            · exact Or.inl ⟨hx, hxN⟩
      _ ≤ νg (A \ N) + νg N := measure_union_le _ _
      _ = νg (A \ N) := by rw [hN, add_zero]
      _ ≤ νg (⋃ b : D, closedBall b.val (5 * r b)) := measure_mono hcover
      _ ≤ ∑' b : D, νg (closedBall b.val (5 * r b)) := measure_iUnion_le _
      _ ≤ ∑' b : D, ENNReal.ofReal K * νφ (closedBall b.val (r b)) :=
          tsum_le_tsum fun b ↦ hball b.val b.property
      _ = ENNReal.ofReal K * ∑' b : D, νφ (closedBall b.val (r b)) := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal K * νφ (⋃ b : D, closedBall b.val (r b)) := by
          rw [measure_iUnion hdisj' fun _ ↦ measurableSet_closedBall]
      _ ≤ ENNReal.ofReal K * νφ univ := by gcongr; exact subset_univ _
  rw [← hconvg A hA, ← hconvφ univ MeasurableSet.univ, setIntegral_univ,
    ← ENNReal.ofReal_mul hK0] at hsum
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK0 (integral_nonneg hφ0))).1 hsum

private theorem of_superlevel_inequality : ∀ (μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))) (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (h : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) (C : ℝ), 2 ≤ n → IsFiniteMeasureOnCompacts μ → AEStronglyMeasurable (fun x ↦ (P x).starProjection) μ → IsOpen U → LocallyIntegrableOn H U μ → 0 ≤ C → (∀ g : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ, ContDiffOn ℝ 1 g U → HasCompactSupport g → tsupport g ⊆ U → (∀ x, 0 ≤ g x) → ∫ x in {x | 1 ≤ g x}, g x ∂μ ≤ C * (∫ x, g x ∂μ) ^ (n : ℝ)⁻¹ * ∫ x, (‖(P x).starProjection (gradient g x)‖ + g x * ‖H x‖) ∂μ) → ContDiffOn ℝ 1 h U → HasCompactSupport h → tsupport h ⊆ U → (∀ x, 0 ≤ h x) → (∫ x, h x ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂μ) ^ (((n : ℝ) - 1) / n) ≤ (n : ℝ) / ((n : ℝ) - 1) * C * ∫ x, (‖(P x).starProjection (gradient h x)‖ + h x * ‖H x‖) ∂μ := by
  intro μ P U H h C hn hfin hproj hU hH hC hsup hh hhc hhU hh0
  obtain ⟨hC1, -, hgrad, -⟩ :=
    energy_integrable μ P U H h hfin hproj hU hH hh hhc hhU
  have hHK : IntegrableOn (fun x ↦ ‖H x‖) (tsupport h) μ :=
    (hH.integrableOn_compact_subset hhU hhc).norm
  refine of_level_integral_bounds μ h C _ hn hfin hC1.continuous hhc
    hh0 hC (integral_nonneg fun x ↦ add_nonneg (norm_nonneg _) (mul_nonneg (hh0 x) (norm_nonneg _)))
    fun ε hε _ ↦ ?_
  let γ : ℝ → ℝ := fun s ↦ Real.smoothTransition (s / ε)
  have hγC1 : ContDiff ℝ 1 γ := Real.smoothTransition.contDiff.comp (contDiff_id.div_const ε)
  have hγmono : Monotone γ := fun a b hab ↦
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right hab hε.le)
  have hγbd : ∀ s, 0 ≤ γ s ∧ γ s ≤ 1 := fun s ↦
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hγ0 : ∀ s, s ≤ 0 → γ s = 0 := fun s hs ↦
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs hε.le)
  have hγ1 : ∀ s, ε ≤ s → γ s = 1 := fun s hs ↦
    Real.smoothTransition.one_of_one_le ((one_le_div hε).2 hs)
  exact level_integral_bound μ h (fun x ↦ ‖(P x).starProjection (gradient h x)‖)
    (fun x ↦ ‖H x‖) γ C ε hn hfin hC1.continuous hhc hh0 (fun _ ↦ norm_nonneg _) hgrad
    (fun _ ↦ norm_nonneg _) hHK hγC1 hγmono hγbd hγ0 hC hε fun t ht ↦
      truncation_superlevel_bound μ P U H h γ C ε t hfin hH hC hsup hC1 hhc
        hhU hh0 hgrad hγC1 hγmono hγbd hγ0 hγ1 ht

namespace Varifold

theorem RectifiableVarifold.michael_simon_sobolev_inequality (hn : 2 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ℓ : ℕ) (V : RectifiableVarifold (E := EuclideanSpace ℝ (Fin (n + ℓ))) n)
      (U : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
      (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)))
      (h : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ) (hU : IsOpen U),
      V.toVarifold.hasGeneralizedMeanCurvatureIn U H →
      (V.restrictOpen hU).hasMultiplicityGE 1 →
      ContDiffOn ℝ 1 h U → HasCompactSupport h → tsupport h ⊆ U → (∀ x, 0 ≤ h x) →
      (∫ x, h x ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂V.weight) ^ (((n : ℝ) - 1) / n) ≤
        c * ∫ z, (‖z.2.starProjection (gradient h z.1)‖ + h z.1 * ‖H z.1‖) ∂V.toMeasure := by
  have hn0 : 0 < n := by omega
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  have hK : 0 ≤ (5 : ℝ) ^ n * euclideanUnitBallVolume n ^ (-(n : ℝ)⁻¹) :=
    mul_nonneg (pow_nonneg (by norm_num) n) (Real.rpow_nonneg hω.le _)
  refine ⟨5 ^ (n + 1) * euclideanUnitBallVolume n ^ (-(n : ℝ)⁻¹),
    mul_pos (pow_pos (by norm_num) _) (Real.rpow_pos_of_pos hω _), ?_⟩
  intro ℓ V U H h hU hH hmult hh hhc hhU hh0
  obtain ⟨M, θ, Pv, hM, hθ', hPm, hPt, hVeq, hθ⟩ :=
    V.exists_representation_of_hasMultiplicityGE hU hmult
  have hfin : IsFiniteMeasureOnCompacts V.weight := inferInstance
  have hP : V.HasAETangentPlane M Pv := by
    rw [hVeq]
    exact RectifiableVarifold.ofTangentField_hasAETangentPlane hM hθ' hPm hPt
  rw [hP.integral_toMeasure]
  have hmeas : AEStronglyMeasurable (fun x ↦ (Pv x).starProjection) V.weight :=
    Grassmannian.continuous_starProjection.comp_aestronglyMeasurable hP.1.aestronglyMeasurable
  have hdens := ae_exists_density_ge_one V hn0 hU hM hθ' hPm hPt hVeq hθ
  have hsuper : ∀ g : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ, ContDiffOn ℝ 1 g U →
      HasCompactSupport g → tsupport g ⊆ U → (∀ x, 0 ≤ g x) →
      ∫ x in {x | 1 ≤ g x}, g x ∂V.weight ≤ 5 ^ n * euclideanUnitBallVolume n ^ (-(n : ℝ)⁻¹) *
        (∫ x, g x ∂V.weight) ^ (n : ℝ)⁻¹ *
          ∫ x, (‖(Pv x).starProjection (gradient g x)‖ + g x * ‖H x‖) ∂V.weight := by
    intro g hg hgc hgU hg0
    obtain ⟨hgC1, -, hgrad, hgH⟩ :=
      energy_integrable V.weight Pv U H g hfin hmeas hU hH.1 hg hgc hgU
    refine covering_inequality V.weight g
      (fun x ↦ ‖(Pv x).starProjection (gradient g x)‖ + g x * ‖H x‖) hn hfin hgC1.continuous
      hgc hg0 (fun x ↦ add_nonneg (norm_nonneg _) (mul_nonneg (hg0 x) (norm_nonneg _)))
      (hgrad.add hgH) (fun ζ s r hs hsr ↦ ?_) ?_
    · exact monotonicity_inequality V hP hU hH hg hgc hgU hg0 hs hsr
    · filter_upwards [hdens] with ζ hζ hgζ
      exact hζ (hgU (subset_tsupport g (Function.mem_support.2 (zero_lt_one.trans_le hgζ).ne')))
  refine (of_superlevel_inequality V.weight Pv U H h _ hn hfin hmeas hU hH.1 hK
    hsuper hh hhc hhU hh0).trans ?_
  have hJ : 0 ≤ ∫ x, (‖(Pv x).starProjection (gradient h x)‖ + h x * ‖H x‖) ∂V.weight :=
    integral_nonneg fun x ↦ add_nonneg (norm_nonneg _) (mul_nonneg (hh0 x) (norm_nonneg _))
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : (n : ℝ) / ((n : ℝ) - 1) ≤ 5 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  calc _ ≤ 5 * (5 ^ n * euclideanUnitBallVolume n ^ (-(n : ℝ)⁻¹)) *
        ∫ x, (‖(Pv x).starProjection (gradient h x)‖ + h x * ‖H x‖) ∂V.weight :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hK) hJ
    _ = _ := by ring

end Varifold

end

end DifferentialGeometry.Analysis.GeometricMeasure
