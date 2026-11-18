/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.MassCompactness
public import DifferentialGeometry.Analysis.Integration.Measure.Radon.PolarRepresentation
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.IntegerSeries

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal _root_.Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

open DifferentialGeometry.Analysis.GeometricMeasure.Currents
open DifferentialGeometry.Analysis.GeometricMeasure.Currents.CurrentOn
open DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula

noncomputable section

private theorem ae_toOuterMeasure_caratheodory_iff {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X] (μ : Measure X) [μ.Regular] {P : X → Prop} :
    (∀ᵐ x ∂(isRadonOuterMeasure_toOuterMeasure μ).toCaratheodoryMeasure, P x) ↔ ∀ᵐ x ∂μ, P x := by
  simp only [ae_iff, (isRadonOuterMeasure_toOuterMeasure μ).toCaratheodoryMeasure_apply_all,
    Measure.toOuterMeasure_apply]





private theorem mass_measure_abs_covector_apply_le :
    ∀ (P n : ℕ) (φ : Covector (EuclideanSpace ℝ (Fin P)) n) (v : Fin n → EuclideanSpace ℝ (Fin P)), |φ v| ≤
      (∑ β : IncreasingMultiIndex n P,
        |wedgeCovectors n (fun j => (EuclideanSpace.proj (β j) : EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ)) v|) *
        euclideanCovectorNorm φ := by
  intro P n φ v
  have hexp := DFunLike.congr_fun (covector_eq_sum_euclideanCovectorCoordinate_smul_wedge P n φ) v
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul] at hexp
  rw [hexp, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right
    (abs_euclideanCovectorCoordinate_le_covectorEuclideanNorm P n φ β) (abs_nonneg _)).trans_eq
    (mul_comm _ _)



private theorem mass_measure_abs_nvector_apply_le :
    ∀ (P n : ℕ) (w : NVector (EuclideanSpace ℝ (Fin P)) n) (θ : Covector (EuclideanSpace ℝ (Fin P)) n),
      ∑ β : IncreasingMultiIndex n P, (euclideanNVectorCoordinate w β) ^ 2 = 1 →
      |w θ| ≤ ∑ β : IncreasingMultiIndex n P, |euclideanCovectorCoordinate θ β| := by
  intro P n w θ hw
  have hcoord : ∀ β : IncreasingMultiIndex n P, |euclideanNVectorCoordinate w β| ≤ 1 := by
    intro β
    rw [← sq_le_one_iff_abs_le_one, ← hw]
    exact Finset.single_le_sum (f := fun γ => euclideanNVectorCoordinate w γ ^ 2)
      (fun γ _ => sq_nonneg _) (Finset.mem_univ β)
  have hexp : w θ = ∑ β : IncreasingMultiIndex n P,
      euclideanCovectorCoordinate θ β * euclideanNVectorCoordinate w β := by
    conv_lhs => rw [covector_eq_sum_euclideanCovectorCoordinate_smul_wedge P n θ]
    simp only [map_sum, map_smul, smul_eq_mul, euclideanNVectorCoordinate]
  rw [hexp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hcoord β)



private theorem mass_measure_exists_testForm_smul :
    ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (f : EuclideanSpace ℝ (Fin P) → ℝ) (θ : Covector (EuclideanSpace ℝ (Fin P)) n),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → HasCompactSupport f → tsupport f ⊆ U →
        ∃ φ : TestFormOn U n, ∀ x, (φ : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x = f x • θ := by
  intro P n U f θ hf hcf hsf
  exact ⟨⟨fun x => f x • θ, ⟨⟨hf.smul contDiff_const, hcf.smul_right⟩,
    (tsupport_smul_subset_left f fun _ => θ).trans hsf⟩⟩, fun _ => rfl⟩



private theorem mass_measure_abs_apply_le_mul_measure_diff :
    ∀ (P n : ℕ) (U W K : Set (EuclideanSpace ℝ (Fin P))) (T : CurrentOn U n) (μ : Measure (EuclideanSpace ℝ (Fin P)))
      (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n), CurrentOn.IsMeasureRepresentation T μ ξ → IsOpen W →
      IsCompact K → μ (W \ K) ≠ ∞ → ∀ (θ : Covector (EuclideanSpace ℝ (Fin P)) n) (h : EuclideanSpace ℝ (Fin P) → ℝ) (c c' : ℝ),
      (∀ x, |h x| ≤ c) → (∀ x, x ∉ W → h x = 0) → (∀ x ∈ K, h x = 0) →
      (∀ᵐ x ∂μ, |ξ x θ| ≤ c') → ∀ φ : TestFormOn U n,
      (∀ x, (φ : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x = h x • θ) →
      |T φ| ≤ c * c' * (μ (W \ K)).toReal := by
  intro P n U W K T μ ξ hrep hW hK hμ θ h c c' hc hW0 hK0 hξ φ hφ
  have hA : MeasurableSet (W \ K) := hW.measurableSet.diff hK.isClosed.measurableSet
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hg : ∀ x, ξ x ((φ : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) = h x * ξ x θ := fun x => by
    rw [hφ x, map_smul, smul_eq_mul]
  have hbound : ∀ᵐ x ∂μ, ‖ξ x ((φ : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x)‖ ≤
      (W \ K).indicator (fun _ => c * c') x := by
    filter_upwards [hξ] with x hx
    rw [hg x, Real.norm_eq_abs, abs_mul]
    by_cases hxA : x ∈ W \ K
    · rw [Set.indicator_of_mem hxA]
      exact mul_le_mul (hc x) hx (abs_nonneg _) hc0
    · have hx0 : h x = 0 := by
        by_cases hxW : x ∈ W
        · exact hK0 x (not_not.mp fun hxK => hxA ⟨hxW, hxK⟩)
        · exact hW0 x hxW
      rw [Set.indicator_of_notMem hxA, hx0, abs_zero, zero_mul]
  have hG : Integrable ((W \ K).indicator fun _ => c * c') μ :=
    (integrable_indicator_iff hA).2 (integrableOn_const hμ)
  rw [(hrep φ).2, ← Real.norm_eq_abs]
  calc ‖∫ x, ξ x ((φ : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) ∂μ‖
      ≤ ∫ x, (W \ K).indicator (fun _ => c * c') x ∂μ := norm_integral_le_of_norm_le hG hbound
    _ = c * c' * (μ (W \ K)).toReal := by
      rw [integral_indicator_const _ hA, measureReal_def, smul_eq_mul, mul_comm]




private theorem mass_measure_abs_apply_top_form_le :
    ∀ (P m : ℕ) (U W K : Set (EuclideanSpace ℝ (Fin P))) (T : CurrentOn U (m + 1)) (μ : Measure (EuclideanSpace ℝ (Fin P)))
      (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) (m + 1)), CurrentOn.IsMeasureRepresentation T μ ξ → IsOpen W →
      W ⊆ U → IsCompact K → μ (W \ K) ≠ ∞ →
      ∀ (L : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) (f : EuclideanSpace ℝ (Fin P) → ℝ) (c c' : ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → HasCompactSupport f → tsupport f ⊆ W →
      (∀ x, |f x| ≤ c) →
      (∀ᵐ x ∂μ, |ξ x (wedgeCovectors (m + 1)
        (fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).comp L))| ≤ c') →
      (∃ C : ℝ, ∀ a : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a →
        HasCompactSupport a → ∀ M : ℝ, (∀ y, |a y| ≤ M) → ∀ φ : TestFormOn U (m + 1),
        (∀ x, (φ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x = (f x * a (L x)) •
          wedgeCovectors (m + 1) (fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).comp L)) →
        |T φ| ≤ C * M * ((volume (tsupport a)).toReal) ^ ((1 : ℝ) / ((m : ℝ) + 1))) →
      (∀ δ : ℝ, 0 < δ → ∃ b : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b ∧
        HasCompactSupport b ∧ (∀ y, 0 ≤ b y ∧ b y ≤ 1) ∧ (∀ y ∈ L '' K, b y = 1) ∧
        ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) (tsupport b)).toReal ≤ δ) →
      ∀ ζ : TestFormOn U (m + 1), (∀ x, (ζ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x =
        f x • wedgeCovectors (m + 1)
          (fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).comp L)) →
      |T ζ| ≤ c * c' * (μ (W \ K)).toReal := by
  intro P m U W K T μ ξ hrep hW hWU hK hμK L f c c' hf hfc hfW hfle hξ hH1 hH2 ζ hζ
  obtain ⟨C, hC⟩ := hH1
  set θ : Covector (EuclideanSpace ℝ (Fin P)) (m + 1) :=
    wedgeCovectors (m + 1) (fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).comp L)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hA : 0 < |C| + 1 := by positivity
  obtain ⟨b, hb, hbc, hb01, hbK, hbδ⟩ := hH2 ((ε / (|C| + 1)) ^ (m + 1)) (by positivity)
  obtain ⟨φ₁, hφ₁⟩ := mass_measure_exists_testForm_smul P (m + 1) U
    (fun x => f x * b (L x)) θ (hf.mul (hb.comp L.contDiff))
    (hfc.mul_right (f' := fun x => b (L x))) (tsupport_mul_subset_left.trans (hfW.trans hWU))
  have h₁ : |T φ₁| ≤ ε := by
    set v : ℝ := ((volume (tsupport b)).toReal) ^ ((1 : ℝ) / ((m : ℝ) + 1))
    have hv0 : 0 ≤ v := Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hvε : v ≤ ε / (|C| + 1) :=
      calc v ≤ ((ε / (|C| + 1)) ^ (m + 1)) ^ ((1 : ℝ) / ((m : ℝ) + 1)) :=
            Real.rpow_le_rpow ENNReal.toReal_nonneg hbδ (by positivity)
        _ = ε / (|C| + 1) := by
            rw [show (1 : ℝ) / ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ)⁻¹ by push_cast; ring]
            exact Real.pow_rpow_inv_natCast (by positivity) (Nat.succ_ne_zero m)
    calc |T φ₁| ≤ C * 1 * v :=
          hC b hb hbc 1 (fun y => (abs_of_nonneg (hb01 y).1).trans_le (hb01 y).2) φ₁ hφ₁
      _ ≤ |C| * (ε / (|C| + 1)) := by
          rw [mul_one]
          exact mul_le_mul (le_abs_self C) hvε hv0 (abs_nonneg C)
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ hA]
          nlinarith [abs_nonneg C]
  have hφ₂ : ∀ x, ((ζ - φ₁ : TestFormOn U (m + 1)) : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x =
      (f x * (1 - b (L x))) • θ := by
    intro x
    rw [Submodule.coe_sub, Pi.sub_apply, hζ x, hφ₁ x]
    ext v
    simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    ring
  have hh_le : ∀ x, |f x * (1 - b (L x))| ≤ c := by
    intro x
    have h01 := hb01 (L x)
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h01.2)]
    calc |f x| * (1 - b (L x)) ≤ |f x| * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [h01.1]) (abs_nonneg _)
      _ ≤ c := by rw [mul_one]; exact hfle x
  have hh_W : ∀ x, x ∉ W → f x * (1 - b (L x)) = 0 := by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport fun hx' => hx (hfW hx'), zero_mul]
  have hh_K : ∀ x ∈ K, f x * (1 - b (L x)) = 0 := by
    intro x hx
    rw [hbK (L x) (mem_image_of_mem L hx), sub_self, mul_zero]
  have h₂ : |T (ζ - φ₁)| ≤ c * c' * (μ (W \ K)).toReal :=
    mass_measure_abs_apply_le_mul_measure_diff P (m + 1) U W K T μ ξ hrep hW hK hμK θ
      (fun x => f x * (1 - b (L x))) c c' hh_le hh_W hh_K hξ (ζ - φ₁) hφ₂
  have hsplit : T ζ = T φ₁ + T (ζ - φ₁) := by
    rw [show T (ζ - φ₁) = T ζ - T φ₁ from map_sub T.toAlgebraicCurrent ζ φ₁]
    ring
  calc |T ζ| ≤ |T φ₁| + |T (ζ - φ₁)| := by rw [hsplit]; exact abs_add_le _ _
    _ ≤ c * c' * (μ (W \ K)).toReal + ε := by linarith





private theorem potential_estimate_integral_eq_polar :
    ∀ (m : ℕ) (g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ), Integrable g → ∫ x, g x =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, (∫ r in Ioi (0 : ℝ), r ^ m * g (r • (θ : EuclideanSpace ℝ (Fin (m + 1)))))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere := by
  intro m g hg
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) - 1 = m := by simp
  have hmp : MeasurePreserving (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin (m + 1))))
      ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).comap (↑))
      ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere.prod (Measure.volumeIoiPow m)) := by
    have := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).measurePreserving_homeomorphUnitSphereProd
    rwa [hdim] at this
  set G : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × Ioi (0 : ℝ) → ℝ :=
    fun p => g ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin (m + 1)))) with hG
  have hGΦ : ∀ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1)))), G (homeomorphUnitSphereProd _ x) = g x := by
    intro x
    have hx : ‖(x : EuclideanSpace ℝ (Fin (m + 1)))‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    simp only [hG, homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe]
    rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
  have h3 : ∫ x, g x = ∫ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1)))), g x
      ∂((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).comap (↑)) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl g, restrict_compl_singleton]
  have h4 : ∫ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1)))), g x
      ∂((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).comap (↑)) =
      ∫ p, G p ∂((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere.prod (Measure.volumeIoiPow m)) := by
    rw [← hmp.integral_comp (Homeomorph.measurableEmbedding _) G]
    simp only [hGΦ]
  have h5 : Integrable G
      ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere.prod (Measure.volumeIoiPow m)) := by
    rw [← hmp.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    have : G ∘ homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin (m + 1))) = g ∘ Subtype.val := funext hGΦ
    rw [this, ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hg.integrableOn
  rw [h3, h4, integral_prod G h5]
  congr 1
  funext θ
  simp only [hG, Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi
      (fun a => Real.toNNReal (a ^ m) • g (a • (θ : EuclideanSpace ℝ (Fin (m + 1))))),
    setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_]
  · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal






private theorem potential_estimate_inv_norm_pow_ball :
    ∀ (m : ℕ) (ρ : ℝ), 0 < ρ → IntegrableOn (fun t : EuclideanSpace ℝ (Fin (m + 1)) => (‖t‖ ^ m)⁻¹) (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ) ∧ ∫ t in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ, (‖t‖ ^ m)⁻¹ = ((m : ℝ) + 1) * (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).toReal * ρ := by
  intro m ρ hρ
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) - 1 = m := by
    rw [finrank_euclideanSpace_fin, Nat.add_sub_cancel]
  constructor
  · rw [integrableOn_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin (m + 1))))
      (f := fun r : ℝ => (r ^ m)⁻¹), hdim]
    refine (integrableOn_congr_fun (g := fun _ => (1 : ℝ)) (fun r hr => ?_) measurableSet_Ioo).2
      (integrableOn_const measure_Ioo_lt_top.ne)
    exact mul_inv_cancel₀ (pow_ne_zero _ (ne_of_gt hr.1))
  · set h : ℝ → ℝ := (Iio ρ).indicator fun r => (r ^ m)⁻¹ with hh
    have hind : (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ).indicator (fun t : EuclideanSpace ℝ (Fin (m + 1)) => (‖t‖ ^ m)⁻¹) =
        fun t => h ‖t‖ := by
      ext t
      simp [hh, indicator]
    have hrad : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) - 1) • h y = ρ := by
      rw [hdim, setIntegral_congr_fun measurableSet_Ioi
        (g := (Iio ρ).indicator fun _ => (1 : ℝ)) (fun y hy => ?_)]
      · rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
          setIntegral_const, Iio_inter_Ioi, measureReal_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one, sub_zero]
      · by_cases hy' : y < ρ
        · simp [hh, indicator, hy', mul_inv_cancel₀ (pow_ne_zero m (ne_of_gt (mem_Ioi.1 hy)))]
        · simp [hh, indicator, hy']
    rw [← integral_indicator measurableSet_ball, hind,
      integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) h, hrad,
      finrank_euclideanSpace_fin, measureReal_def, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring







private theorem potential_estimate_inv_norm_pow_set_bound : ∀ (m : ℕ) (S : Set (EuclideanSpace ℝ (Fin (m + 1)))), MeasurableSet S → volume S ≠ ⊤ → IntegrableOn (fun t : EuclideanSpace ℝ (Fin (m + 1)) => (‖t‖ ^ m)⁻¹) S ∧ ∫ t in S, (‖t‖ ^ m)⁻¹ ≤ ((m : ℝ) + 2) * (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).toReal ^ ((m : ℝ) / ((m : ℝ) + 1)) * (volume S).toReal ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by
  intro m S hS hSfin
  have hf_meas : Measurable (fun t : EuclideanSpace ℝ (Fin (m + 1)) => (‖t‖ ^ m)⁻¹) :=
    (measurable_norm.pow_const m).inv
  have hf_nonneg : ∀ t : EuclideanSpace ℝ (Fin (m + 1)), 0 ≤ (‖t‖ ^ m)⁻¹ := fun t => by positivity
  have hfar_le : ∀ ρ : ℝ, 0 < ρ → ∀ t ∈ S \ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ,
      (‖t‖ ^ m)⁻¹ ≤ (ρ ^ m)⁻¹ := by
    intro ρ hρ t ht
    have hρt : ρ ≤ ‖t‖ := by simpa using ht.2
    exact inv_anti₀ (pow_pos hρ m) (pow_le_pow_left₀ hρ.le hρt m)
  have hfar_fin : ∀ ρ : ℝ, volume (S \ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ) ≠ ⊤ := fun ρ =>
    ne_top_of_le_ne_top hSfin (measure_mono sdiff_subset)
  have hfar_int : ∀ ρ : ℝ, 0 < ρ →
      IntegrableOn (fun t : EuclideanSpace ℝ (Fin (m + 1)) => (‖t‖ ^ m)⁻¹) (S \ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ) := by
    intro ρ hρ
    refine Measure.integrableOn_of_bounded (M := (ρ ^ m)⁻¹) (hfar_fin ρ)
      hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (hS.diff measurableSet_ball)] with t ht
    rw [Real.norm_of_nonneg (hf_nonneg t)]
    exact hfar_le ρ hρ t ht
  have hint : ∀ ρ : ℝ, 0 < ρ → IntegrableOn (fun t : EuclideanSpace ℝ (Fin (m + 1)) => (‖t‖ ^ m)⁻¹) S := by
    intro ρ hρ
    have h : IntegrableOn (fun t : EuclideanSpace ℝ (Fin (m + 1)) => (‖t‖ ^ m)⁻¹)
        (S ∩ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ ∪ S \ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ) :=
      ((potential_estimate_inv_norm_pow_ball m ρ hρ).1.mono_set inter_subset_right).union
        (hfar_int ρ hρ)
    rwa [inter_union_sdiff] at h
  refine ⟨hint 1 one_pos, ?_⟩
  set ω := (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).toReal
  set L := (volume S).toReal
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hL_nonneg : 0 ≤ L := ENNReal.toReal_nonneg
  rcases hL_nonneg.eq_or_lt with hL0 | hL_pos
  · have hS0 : volume S = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).1 hL0.symm).resolve_right hSfin
    rw [Measure.restrict_eq_zero.2 hS0, integral_zero_measure, ← hL0,
      Real.zero_rpow (by positivity), mul_zero]
  · set p : ℝ := 1 / ((m : ℝ) + 1) with hp
    set ρ : ℝ := (L / ω) ^ p with hρ
    have hLω : 0 < L / ω := div_pos hL_pos hω_pos
    have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hLω p
    have hL_eq : L = ω * ρ ^ (m + 1) := by
      rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hLω.le,
        show p * ((m + 1 : ℕ) : ℝ) = 1 by rw [hp]; push_cast; field_simp, Real.rpow_one]
      field_simp
    obtain ⟨hball_int, hball_eq⟩ := potential_estimate_inv_norm_pow_ball m ρ hρ_pos
    rw [← integral_inter_add_sdiff (measurableSet_ball : MeasurableSet (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ))
      (hint ρ hρ_pos)]
    have hnear : ∫ t in S ∩ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ, (‖t‖ ^ m)⁻¹ ≤ ((m : ℝ) + 1) * ω * ρ := by
      rw [← hball_eq]
      exact setIntegral_mono_set hball_int (ae_of_all _ hf_nonneg)
        (ae_of_all _ fun t ht => ht.2)
    have hfar : ∫ t in S \ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ, (‖t‖ ^ m)⁻¹ ≤ ω * ρ := by
      calc ∫ t in S \ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ, (‖t‖ ^ m)⁻¹
          ≤ ∫ _ in S \ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ, (ρ ^ m)⁻¹ :=
            setIntegral_mono_on (hfar_int ρ hρ_pos) (integrableOn_const (hfar_fin ρ))
              (hS.diff measurableSet_ball) (hfar_le ρ hρ_pos)
        _ = volume.real (S \ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ) * (ρ ^ m)⁻¹ := by
            rw [setIntegral_const, smul_eq_mul]
        _ ≤ L * (ρ ^ m)⁻¹ := by
            gcongr
            exact measureReal_mono sdiff_subset hSfin
        _ = ω * ρ := by
            rw [hL_eq, pow_succ]
            field_simp
    have hωρ : ω * ρ = ω ^ ((m : ℝ) / ((m : ℝ) + 1)) * L ^ p := by
      rw [hρ, Real.div_rpow hL_pos.le hω_pos.le,
        show (m : ℝ) / ((m : ℝ) + 1) = 1 - p by rw [hp]; field_simp; ring,
        Real.rpow_sub hω_pos, Real.rpow_one]
      ring
    calc _ ≤ ((m : ℝ) + 1) * ω * ρ + ω * ρ := add_le_add hnear hfar
      _ = ((m : ℝ) + 2) * (ω * ρ) := by ring
      _ = ((m : ℝ) + 2) * ω ^ ((m : ℝ) / ((m : ℝ) + 1)) * L ^ p := by
        rw [hωρ, mul_assoc]






private theorem potential_estimate_kernel_locallyIntegrable : ∀ (m : ℕ) (j : Fin (m + 1)) (c : ℝ), LocallyIntegrable (fun t : EuclideanSpace ℝ (Fin (m + 1)) => t j / (c * ‖t‖ ^ (m + 1))) := by
  intro m j c
  have hmeas : Measurable fun t : EuclideanSpace ℝ (Fin (m + 1)) => t j / (c * ‖t‖ ^ (m + 1)) := by fun_prop
  have hbound : ∀ t : EuclideanSpace ℝ (Fin (m + 1)), ‖t j / (c * ‖t‖ ^ (m + 1))‖ ≤ |c|⁻¹ * (‖t‖ ^ m)⁻¹ := by
    intro t
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    rcases eq_or_ne t 0 with rfl | ht
    · simp only [PiLp.zero_apply, zero_div, norm_zero]
      positivity
    have htpos : 0 < ‖t‖ := norm_pos_iff.2 ht
    rw [norm_div, norm_mul, norm_pow, norm_norm, Real.norm_eq_abs c]
    calc ‖t j‖ / (|c| * ‖t‖ ^ (m + 1)) ≤ ‖t‖ / (|c| * ‖t‖ ^ (m + 1)) := by
          gcongr
          exact PiLp.norm_apply_le t j
      _ = |c|⁻¹ * (‖t‖ ^ m)⁻¹ := by
          field_simp
          ring
  intro x
  refine ⟨ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (‖x‖ + 1), isOpen_ball.mem_nhds (by simp), ?_⟩
  exact ((potential_estimate_inv_norm_pow_ball m (‖x‖ + 1) (by positivity)).1.const_mul |c|⁻¹).mono'
    hmeas.aestronglyMeasurable (ae_of_all _ hbound)







private theorem potential_estimate_convolution_contDiff_fderiv :
    ∀ (n : ℕ) (K a : EuclideanSpace ℝ (Fin n) → ℝ), LocallyIntegrable K → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a →
      HasCompactSupport a → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => ∫ t, K t * a (y - t)) ∧
      ∀ y v : EuclideanSpace ℝ (Fin n), Integrable (fun t => K t * fderiv ℝ a (y - t) v) ∧
        fderiv ℝ (fun y => ∫ t, K t * a (y - t)) y v = ∫ t, K t * fderiv ℝ a (y - t) v := by
  intro n K a hK ha hsupp
  have hψ : (fun y => ∫ t, K t * a (y - t)) =
      convolution K a (ContinuousLinearMap.lsmul ℝ ℝ) volume := rfl
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by exact_mod_cast le_top)
  have hDa : Continuous (fderiv ℝ a) := ha.continuous_fderiv (by simp)
  refine ⟨hψ ▸ hsupp.contDiff_convolution_right _ hK ha, fun y v => ⟨?_, ?_⟩⟩
  · exact (hsupp.fderiv_apply (𝕜 := ℝ) v).convolutionExists_right
      (ContinuousLinearMap.lsmul ℝ ℝ) hK (hDa.clm_apply continuous_const) y
  · rw [hψ, (hsupp.hasFDerivAt_convolution_right _ hK ha1 y).fderiv,
      convolution_precompR_apply _ hK (hsupp.fderiv (𝕜 := ℝ)) hDa]
    rfl





private theorem potential_estimate_ray_ftc :
    ∀ (n : ℕ) (a : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 1 a → HasCompactSupport a → ∀ y θ : EuclideanSpace ℝ (Fin n), θ ≠ 0 →
      ∫ r in Ioi (0 : ℝ), fderiv ℝ a (y - r • θ) θ = a y := by
  intro n a ha hsupp y θ hθ
  have hh : ContDiff ℝ 1 (fun r : ℝ => a (y - r • θ)) :=
    ha.comp (contDiff_const.sub (contDiff_id.smul contDiff_const))
  have hhsupp : HasCompactSupport (fun r : ℝ => a (y - r • θ)) :=
    hsupp.comp_isClosedEmbedding
      ((Homeomorph.subLeft y).isClosedEmbedding.comp (isClosedEmbedding_smul_left hθ))
  have hderiv : ∀ r : ℝ, deriv (fun r : ℝ => a (y - r • θ)) r = -fderiv ℝ a (y - r • θ) θ := by
    intro r
    have hline : HasDerivAt (fun r : ℝ => y - r • θ) (-θ) r := by
      simpa using ((hasDerivAt_id r).smul_const θ).const_sub y
    exact (((ha.differentiable one_ne_zero) (y - r • θ)).hasFDerivAt.comp_hasDerivAt r
      hline).deriv.trans (map_neg _ _)
  have key := HasCompactSupport.integral_Ioi_deriv_eq hh hhsupp 0
  simp_rw [hderiv, integral_neg, zero_smul, sub_zero] at key
  exact neg_injective key







private theorem potential_estimate_kernel_representation : ∀ (m : ℕ) (a : EuclideanSpace ℝ (Fin (m + 1)) → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a → HasCompactSupport a → ∀ y : EuclideanSpace ℝ (Fin (m + 1)), ∑ j : Fin (m + 1), ∫ t, t j / (((m : ℝ) + 1) * (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).toReal * ‖t‖ ^ (m + 1)) * fderiv ℝ a (y - t) (EuclideanSpace.single j (1 : ℝ)) = a y := by
  intro m a ha hca y
  set ω : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).toReal with hω
  set c : ℝ := ((m : ℝ) + 1) * ω with hc
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hc_pos : 0 < c := by positivity
  have hint : ∀ j : Fin (m + 1), Integrable fun t : EuclideanSpace ℝ (Fin (m + 1)) =>
      t j / (c * ‖t‖ ^ (m + 1)) * fderiv ℝ a (y - t) (EuclideanSpace.single j (1 : ℝ)) := fun j =>
    ((potential_estimate_convolution_contDiff_fderiv (m + 1) _ a
      (potential_estimate_kernel_locallyIntegrable m j c) ha hca).2 y _).1
  rw [← integral_finsetSum _ fun j _ => hint j]
  have hexp : ∀ (Λ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin (m + 1))),
      Λ v = ∑ j : Fin (m + 1), v j * Λ (EuclideanSpace.single j (1 : ℝ)) := by
    intro Λ v
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).sum_repr v]
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  set G : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun t => fderiv ℝ a (y - t) t / (c * ‖t‖ ^ (m + 1)) with hG
  have hsum : (fun t : EuclideanSpace ℝ (Fin (m + 1)) => ∑ j : Fin (m + 1),
      t j / (c * ‖t‖ ^ (m + 1)) * fderiv ℝ a (y - t) (EuclideanSpace.single j (1 : ℝ))) = G := by
    funext t
    simp only [hG]
    rw [hexp (fderiv ℝ a (y - t)) t, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hG_int : Integrable G := by
    rw [← hsum]
    exact integrable_finsetSum _ fun j _ => hint j
  rw [hsum]
  rw [potential_estimate_integral_eq_polar m G hG_int]
  have hray : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      ∫ r in Ioi (0 : ℝ), r ^ m * G (r • (θ : EuclideanSpace ℝ (Fin (m + 1)))) = a y / c := by
    intro θ
    calc ∫ r in Ioi (0 : ℝ), r ^ m * G (r • (θ : EuclideanSpace ℝ (Fin (m + 1))))
        = ∫ r in Ioi (0 : ℝ), fderiv ℝ a (y - r • (θ : EuclideanSpace ℝ (Fin (m + 1)))) θ / c := by
          refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
          simp only [hG]
          rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le, map_smul,
            smul_eq_mul]
          field_simp
          ring
      _ = (∫ r in Ioi (0 : ℝ), fderiv ℝ a (y - r • (θ : EuclideanSpace ℝ (Fin (m + 1)))) θ) / c := integral_div c _
      _ = a y / c := by
          rw [potential_estimate_ray_ftc (m + 1) a (ha.of_le (by norm_cast)) hca y θ
            (ne_zero_of_mem_unit_sphere θ)]
  rw [integral_congr_ae (Eventually.of_forall hray), integral_const, smul_eq_mul,
    Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, measureReal_def, ← hω,
    show ((m + 1 : ℕ) : ℝ) * ω = c by rw [hc]; push_cast; ring, mul_div_cancel₀ _ hc_pos.ne']







private theorem potential_estimate_kernel_sup_bound : ∀ m : ℕ, ∃ C : ℝ, ∀ a : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, HasCompactSupport a → ∀ M : ℝ, (∀ y, |a y| ≤ M) → ∀ (j : Fin (m + 1)) (y : EuclideanSpace ℝ (Fin (m + 1))), |∫ t, t j / (((m : ℝ) + 1) * (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).toReal * ‖t‖ ^ (m + 1)) * a (y - t)| ≤ C * M * ((volume (tsupport a)).toReal) ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by
  intro m
  set ω : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).toReal
  set c : ℝ := ((m : ℝ) + 1) * ω
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (m + 1))) one_pos).ne'
      measure_ball_lt_top.ne
  have hc_pos : 0 < c := mul_pos (by positivity) hω_pos
  refine ⟨((m : ℝ) + 2) * ω ^ ((m : ℝ) / ((m : ℝ) + 1)) / c, ?_⟩
  intro a ha M hM j y
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set S : Set (EuclideanSpace ℝ (Fin (m + 1))) := tsupport a
  set Sy : Set (EuclideanSpace ℝ (Fin (m + 1))) := (fun t => y - t) ⁻¹' S
  have hSy_meas : MeasurableSet Sy :=
    ((isClosed_tsupport a).preimage (continuous_const.sub continuous_id)).measurableSet
  have hvol : volume Sy = volume S :=
    (Measure.measurePreserving_sub_left volume y).measure_preimage
      (isClosed_tsupport a).measurableSet.nullMeasurableSet
  have hSy_fin : volume Sy ≠ ⊤ := by
    rw [hvol]
    exact (IsCompact.measure_lt_top ha).ne
  obtain ⟨hint, hbound⟩ := potential_estimate_inv_norm_pow_set_bound m Sy hSy_meas hSy_fin
  rw [hvol] at hbound
  have hg_int : Integrable (fun t => M / c * Sy.indicator (fun t : EuclideanSpace ℝ (Fin (m + 1)) => (‖t‖ ^ m)⁻¹) t) :=
    ((integrable_indicator_iff hSy_meas).2 hint).const_mul (M / c)
  have hdom : ∀ t : EuclideanSpace ℝ (Fin (m + 1)), ‖t j / (c * ‖t‖ ^ (m + 1)) * a (y - t)‖ ≤
      M / c * Sy.indicator (fun t : EuclideanSpace ℝ (Fin (m + 1)) => (‖t‖ ^ m)⁻¹) t := by
    intro t
    by_cases ht : t ∈ Sy
    · rw [indicator_of_mem ht, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hK : |t j / (c * ‖t‖ ^ (m + 1))| ≤ (‖t‖ ^ m)⁻¹ / c := by
        rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ c * ‖t‖ ^ (m + 1))]
        rcases (norm_nonneg t).eq_or_lt with h0 | hpos
        · rw [← h0, zero_pow (Nat.succ_ne_zero m), mul_zero, div_zero]
          positivity
        · rw [div_le_iff₀ (by positivity)]
          calc |t j| = ‖t j‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖t‖ := PiLp.norm_apply_le t j
            _ = (‖t‖ ^ m)⁻¹ / c * (c * ‖t‖ ^ (m + 1)) := by
              field_simp
              ring
      calc |t j / (c * ‖t‖ ^ (m + 1))| * |a (y - t)| ≤ (‖t‖ ^ m)⁻¹ / c * M :=
            mul_le_mul hK (hM _) (abs_nonneg _) (by positivity)
        _ = M / c * (‖t‖ ^ m)⁻¹ := by ring
    · have hyt : y - t ∉ tsupport a := ht
      rw [indicator_of_notMem ht, image_eq_zero_of_notMem_tsupport hyt]
      simp
  calc |∫ t, t j / (c * ‖t‖ ^ (m + 1)) * a (y - t)|
      = ‖∫ t, t j / (c * ‖t‖ ^ (m + 1)) * a (y - t)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t, M / c * Sy.indicator (fun t : EuclideanSpace ℝ (Fin (m + 1)) => (‖t‖ ^ m)⁻¹) t :=
        norm_integral_le_of_norm_le hg_int (Eventually.of_forall hdom)
    _ = M / c * ∫ t in Sy, (‖t‖ ^ m)⁻¹ := by
        rw [integral_const_mul, integral_indicator hSy_meas]
    _ ≤ M / c * (((m : ℝ) + 2) * ω ^ ((m : ℝ) / ((m : ℝ) + 1)) *
          (volume S).toReal ^ ((1 : ℝ) / ((m : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hbound (div_nonneg hM0 hc_pos.le)
    _ = ((m : ℝ) + 2) * ω ^ ((m : ℝ) / ((m : ℝ) + 1)) / c * M *
          (volume S).toReal ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by
        ring







private theorem potential_estimate : ∀ m : ℕ, ∃ C : ℝ, ∀ a : EuclideanSpace ℝ (Fin (m + 1)) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a → HasCompactSupport a → ∀ M : ℝ, (∀ y, |a y| ≤ M) → ∃ ψ : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ, (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ j)) ∧ (∀ y, ∑ j : Fin (m + 1), fderiv ℝ (ψ j) y (EuclideanSpace.single j (1 : ℝ)) = a y) ∧ ∀ j y, |ψ j y| ≤ C * M * ((volume (tsupport a)).toReal) ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by
  have hli := @potential_estimate_kernel_locallyIntegrable
  have hconv := @potential_estimate_convolution_contDiff_fderiv
  have hrep := @potential_estimate_kernel_representation
  have hsup := @potential_estimate_kernel_sup_bound
  intro m
  obtain ⟨C, hC⟩ := hsup m
  refine ⟨C, fun a ha hca M hM => ?_⟩
  have hψ := fun j : Fin (m + 1) => hconv (m + 1)
    (fun t : EuclideanSpace ℝ (Fin (m + 1)) =>
      t j / (((m : ℝ) + 1) * (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).toReal * ‖t‖ ^ (m + 1))) a
    (hli m j (((m : ℝ) + 1) * (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).toReal)) ha hca
  refine ⟨fun j y => ∫ t, t j / (((m : ℝ) + 1) * (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)).toReal *
      ‖t‖ ^ (m + 1)) * a (y - t), fun j => (hψ j).1, fun y => ?_, fun j y => hC a hca M hM j y⟩
  rw [← hrep m a ha hca y]
  exact Finset.sum_congr rfl fun j _ => ((hψ j).2 y (EuclideanSpace.single j 1)).2


private theorem potential_form_wedge_cons_isLinearMap :
    ∀ (P m : ℕ) (β : Fin m → (EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ)), IsLinearMap ℝ (fun γ : EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ =>
      wedgeCovectors (m + 1) (Fin.cons γ β : Fin (m + 1) → (EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ))) := by
  intro P m β
  constructor
  · intro γ δ
    simp only [wedgeCovectors, Fin.cons_zero, Fin.tail_cons]
    rw [← ContinuousAlternatingMap.alternatizeUncurryFin_add]
    congr 1
    ext v w
    simp [add_smul]
  · intro c γ
    simp only [wedgeCovectors, Fin.cons_zero, Fin.tail_cons]
    rw [← ContinuousAlternatingMap.alternatizeUncurryFin_smul]
    congr 1
    ext v w
    simp [mul_smul]



private theorem potential_form_wedge_cons_succAbove_sign :
    ∀ (P m : ℕ) (l : Fin (m + 1) → (EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ)) (j : Fin (m + 1)),
      wedgeCovectors (m + 1) (Fin.cons (l j) (fun k => l (j.succAbove k)) :
          Fin (m + 1) → (EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ)) = ((-1 : ℝ) ^ (j : ℕ)) • wedgeCovectors (m + 1) l ∧
        ∀ i : Fin (m + 1), i ≠ j → wedgeCovectors (m + 1) (Fin.cons (l i)
          (fun k => l (j.succAbove k)) : Fin (m + 1) → (EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ)) = 0 := by
  intro P m l j
  refine ⟨?_, fun i hij => ?_⟩
  · have hσ : (Fin.cons (l j) (fun k => l (j.succAbove k)) : Fin (m + 1) → (EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ)) =
        fun a => l (j.cycleRange.symm a) := by
      funext a
      cases a using Fin.cases <;> simp
    ext v
    have h := Matrix.det_permute j.cycleRange.symm (Matrix.of fun a b => l a (v b))
    rw [Equiv.Perm.sign_symm, Fin.sign_cycleRange] at h
    push_cast at h
    rw [hσ, ContinuousAlternatingMap.smul_apply, wedgeCovectors_apply_det,
      wedgeCovectors_apply_det, smul_eq_mul, ← h]
    rfl
  · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij
    ext v
    rw [wedgeCovectors_apply_det, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
    refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero k).symm ?_
    funext b
    simp [hk]




private theorem potential_form_extDeriv_sum_smul_wedge : ∀ (P m : ℕ) (ι : Type) [Fintype ι] (g : ι → EuclideanSpace ℝ (Fin P) → ℝ) (β : ι → Fin m → (EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ)) (x : EuclideanSpace ℝ (Fin P)), (∀ j, DifferentiableAt ℝ (g j) x) → extDeriv (fun z => ∑ j : ι, g j z • wedgeCovectors m (β j)) x = ∑ j : ι, wedgeCovectors (m + 1) (Fin.cons (fderiv ℝ (g j) x) (β j) : Fin (m + 1) → (EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ)) := by
  intro P m ι _ g β x hg
  have hD : HasFDerivAt (fun z => ∑ j : ι, g j z • wedgeCovectors m (β j))
      (∑ j : ι, (fderiv ℝ (g j) x).smulRight (wedgeCovectors m (β j))) x :=
    HasFDerivAt.fun_sum fun j _ => (hg j).hasFDerivAt.smul_const (wedgeCovectors m (β j))
  rw [extDeriv, hD.fderiv, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, wedgeCovectors, Fin.cons_zero,
    Fin.tail_cons]





private theorem potential_form_wedge_cons_comp_succAbove :
    ∀ (P m : ℕ) (L : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) (ℓ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) (j : Fin (m + 1)),
      wedgeCovectors (m + 1) (Fin.cons (ℓ.comp L)
          (fun i => (EuclideanSpace.proj (j.succAbove i) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).comp L) :
          Fin (m + 1) → (EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ)) =
        ((-1 : ℝ) ^ (j : ℕ) * ℓ (EuclideanSpace.single j (1 : ℝ))) •
          wedgeCovectors (m + 1)
            (fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).comp L) := by
  intro P m L ℓ j
  let lam : Fin (m + 1) → (EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ) := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).comp L
  let Λ := IsLinearMap.mk' _
    (potential_form_wedge_cons_isLinearMap P m fun k => lam (j.succAbove k))
  have hΛ : ∀ γ, Λ γ = wedgeCovectors (m + 1)
      (Fin.cons γ fun k => lam (j.succAbove k) : Fin (m + 1) → (EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ)) :=
    fun _ => rfl
  have hexp : ℓ.comp L = ∑ i, ℓ (EuclideanSpace.single i (1 : ℝ)) • lam i := by
    ext v
    have hv := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).sum_repr (L v)
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hv
    conv_lhs => rw [ContinuousLinearMap.comp_apply, ← hv]
    simp [lam, mul_comm]
  obtain ⟨hj, hne⟩ := potential_form_wedge_cons_succAbove_sign P m lam j
  calc wedgeCovectors (m + 1)
        (Fin.cons (ℓ.comp L) fun k => lam (j.succAbove k) : Fin (m + 1) → (EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ))
      = Λ (∑ i, ℓ (EuclideanSpace.single i (1 : ℝ)) • lam i) := by rw [hΛ, hexp]
    _ = ∑ i, ℓ (EuclideanSpace.single i (1 : ℝ)) • Λ (lam i) := by
        simp only [map_sum, map_smul]
    _ = ℓ (EuclideanSpace.single j (1 : ℝ)) • Λ (lam j) := by
        refine Finset.sum_eq_single j (fun i _ hij => ?_) (fun h => absurd (Finset.mem_univ j) h)
        rw [hΛ, hne i hij, smul_zero]
    _ = ((-1 : ℝ) ^ (j : ℕ) * ℓ (EuclideanSpace.single j (1 : ℝ))) •
          wedgeCovectors (m + 1) lam := by
        rw [hΛ, hj, smul_smul, mul_comm]





private theorem extDeriv_potential_form :
    ∀ (P m : ℕ) (L : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) (f : EuclideanSpace ℝ (Fin P) → ℝ)
      (ψ : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (x : EuclideanSpace ℝ (Fin P)),
      DifferentiableAt ℝ f x → (∀ j, DifferentiableAt ℝ (ψ j) (L x)) →
      extDeriv (fun z => ∑ j : Fin (m + 1), ((-1 : ℝ) ^ (j : ℕ) * (f z * ψ j (L z))) •
          wedgeCovectors m
            (fun i => (EuclideanSpace.proj (j.succAbove i) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).comp L)) x =
        (f x * ∑ j : Fin (m + 1), fderiv ℝ (ψ j) (L x) (EuclideanSpace.single j (1 : ℝ))) •
            wedgeCovectors (m + 1)
              (fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).comp L) +
          ∑ j : Fin (m + 1), ((-1 : ℝ) ^ (j : ℕ) * ψ j (L x)) •
            wedgeCovectors (m + 1) (Fin.cons (fderiv ℝ f x)
              (fun i => (EuclideanSpace.proj (j.succAbove i) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).comp L) :
              Fin (m + 1) → (EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ)) := by
  intro P m L f ψ x hf hψ
  have hg : ∀ j : Fin (m + 1), HasFDerivAt (fun z => (-1 : ℝ) ^ (j : ℕ) * (f z * ψ j (L z)))
      ((-1 : ℝ) ^ (j : ℕ) • (f x • (fderiv ℝ (ψ j) (L x)).comp L + ψ j (L x) • fderiv ℝ f x))
      x :=
    fun j => (hf.hasFDerivAt.fun_mul ((hψ j).hasFDerivAt.comp x L.hasFDerivAt)).const_mul _
  rw [potential_form_extDeriv_sum_smul_wedge P m (Fin (m + 1))
      (fun j z => (-1 : ℝ) ^ (j : ℕ) * (f z * ψ j (L z)))
      (fun j i => (EuclideanSpace.proj (j.succAbove i) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).comp L) x
      fun j => (hg j).differentiableAt,
    Finset.mul_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hlin := potential_form_wedge_cons_isLinearMap P m
    fun i => (EuclideanSpace.proj (j.succAbove i) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).comp L
  have hsq : (-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ (j : ℕ) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [(hg j).fderiv, hlin.map_smul, hlin.map_add, hlin.map_smul, hlin.map_smul,
    potential_form_wedge_cons_comp_succAbove P m L (fderiv ℝ (ψ j) (L x)) j, smul_add,
    smul_smul, smul_smul, smul_smul]
  congr 2
  linear_combination (f x * fderiv ℝ (ψ j) (L x) (EuclideanSpace.single j (1 : ℝ))) * hsq




private theorem abs_apply_le_opNorm_mul_massOn :
    ∀ (P n : ℕ) (U W : Set (EuclideanSpace ℝ (Fin P))) (T : CurrentOn U n) (ω : TestFormOn U n) (B C : ℝ),
      0 ≤ B → T.massOn W ≤ ENNReal.ofReal B → tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) ⊆ W →
      (∀ x, ‖(ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x‖ ≤ C) →
      |T ω| ≤ (P : ℝ) ^ n * B * C := by
  intro P n U W T ω B C hB hM hW hC
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hsqrt : Real.sqrt ((P : ℝ) ^ n) ≤ (P : ℝ) ^ n := by
    rw [Real.sqrt_le_self_iff]
    rcases (P ^ n).eq_zero_or_pos with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  have hE : ∀ x,
      euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) ≤ (P : ℝ) ^ n * C := by
    intro x
    calc euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x)
        ≤ Real.sqrt ((P : ℝ) ^ n) * ‖(ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x‖ :=
          euclideanCovectorNorm_le_opNorm P n _
      _ ≤ (P : ℝ) ^ n * C := mul_le_mul hsqrt (hC x) (norm_nonneg _) (by positivity)
  calc |T ω| ≤ B * ((P : ℝ) ^ n * C) :=
        abs_apply_le_of_massOn_le P n U W T ω B _ hB hM hW hE
    _ = (P : ℝ) ^ n * B * C := by ring




theorem current_apply_eq_zero_of_lt_degree :
    ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (X : CurrentOn U n), P < n →
      ∀ ω : TestFormOn U n, X ω = 0 := by
  intro P n U X hPn ω
  have hω : ω = 0 := by
    apply Subtype.ext
    funext x
    ext v
    refine AlternatingMap.map_linearDependent
      ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x).toAlternatingMap v fun hv => ?_
    have hle := hv.fintype_card_le_finrank
    rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hle
    exact absurd hle (Nat.not_le.2 hPn)
  change X.toAlgebraicCurrent ω = 0
  rw [hω, map_zero]











private theorem pullback_top_form_bound :
    ∀ (P m : ℕ) (U W : Set (EuclideanSpace ℝ (Fin P))) (T : CurrentOn U (m + 1)), W ⊆ U →
      T.massOn W < ∞ → T.boundary.massOn W < ∞ → ∀ f : EuclideanSpace ℝ (Fin P) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → HasCompactSupport f → tsupport f ⊆ W →
      ∀ L : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)), ∃ C : ℝ, ∀ a : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a → HasCompactSupport a → ∀ M : ℝ,
      (∀ y, |a y| ≤ M) → ∀ φ : TestFormOn U (m + 1),
      (∀ x, (φ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x = (f x * a (L x)) •
        wedgeCovectors (m + 1) (fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).comp L)) →
      |T φ| ≤ C * M * ((volume (tsupport a)).toReal) ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by
  intro P m U W T hWU hT hbT f hf hfc hfW L
  obtain ⟨C₁, hC₁⟩ := potential_estimate m
  let θ : Fin (m + 1) → Covector (EuclideanSpace ℝ (Fin P)) m := fun j =>
    wedgeCovectors m (fun i => (EuclideanSpace.proj (j.succAbove i) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).comp L)
  let η : Fin (m + 1) → EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1) := fun j x =>
    wedgeCovectors (m + 1) (Fin.cons (fderiv ℝ f x)
      (fun i => (EuclideanSpace.proj (j.succAbove i) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).comp L) :
        Fin (m + 1) → (EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ))
  have hηΛ : ∀ j, η j = fun x =>
      ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (EuclideanSpace ℝ (Fin P)) ℝ).comp
        ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin P)) (Covector (EuclideanSpace ℝ (Fin P)) m)).flip (θ j)))
          (fderiv ℝ f x) := by
    intro j
    funext x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.smulRightL_apply_apply,
      ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
    rfl
  have hηbdd : ∀ j, ∃ H : ℝ, ∀ x, ‖η j x‖ ≤ H := by
    intro j
    rw [hηΛ j]
    exact (ContinuousLinearMap.continuous _).comp (hf.continuous_fderiv (by simp))
      |>.bounded_above_of_compact_support ((hfc.fderiv ℝ).comp_left (map_zero _))
  choose H hH using hηbdd
  have hηzero : ∀ j x, x ∉ tsupport f → η j x = 0 := by
    intro j x hx
    rw [hηΛ j]
    simp only [fderiv_of_notMem_tsupport ℝ hx, map_zero]
  obtain ⟨F₀, hF₀⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have hF₀nn : 0 ≤ F₀ := (norm_nonneg _).trans (hF₀ 0)
  set B₀ : ℝ := (T.massOn W).toReal
  set B₁ : ℝ := (T.boundary.massOn W).toReal
  have hTB₀ : T.massOn W ≤ ENNReal.ofReal B₀ := (ENNReal.ofReal_toReal hT.ne).ge
  have hbTB₁ : T.boundary.massOn W ≤ ENNReal.ofReal B₁ := (ENNReal.ofReal_toReal hbT.ne).ge
  refine ⟨C₁ * ((P : ℝ) ^ m * B₁ * F₀ * ∑ j, ‖θ j‖ + (P : ℝ) ^ (m + 1) * B₀ * ∑ j, H j), ?_⟩
  intro a ha hac M hM φ hφ
  obtain ⟨ψ, hψ, hdiv, hψb⟩ := hC₁ a ha hac M hM
  set R : ℝ := C₁ * M * ((volume (tsupport a)).toReal) ^ ((1 : ℝ) / ((m : ℝ) + 1)) with hR
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hψb 0 0)
  let Φf : EuclideanForm (EuclideanSpace ℝ (Fin P)) m := fun z =>
    ∑ j : Fin (m + 1), ((-1 : ℝ) ^ (j : ℕ) * (f z * ψ j (L z))) • θ j
  have hΦsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φf :=
    ContDiff.sum fun j _ =>
      (contDiff_const.mul (hf.mul ((hψ j).comp L.contDiff))).smul contDiff_const
  have hΦsupp : Function.support Φf ⊆ Function.support f := by
    intro z hz
    rw [Function.mem_support] at hz ⊢
    contrapose! hz
    simp [Φf, hz]
  have hΦts : tsupport Φf ⊆ tsupport f := closure_mono hΦsupp
  let Φ : TestFormOn U m := ⟨Φf, ⟨⟨hΦsmooth, hfc.mono hΦsupp⟩, hΦts.trans (hfW.trans hWU)⟩⟩
  let dΦ : TestFormOn U (m + 1) := extDerivTestOn U m Φ
  have hdΦ : ∀ x, (dΦ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x =
      (f x * a (L x)) •
        wedgeCovectors (m + 1) (fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).comp L) +
      ∑ j : Fin (m + 1), ((-1 : ℝ) ^ (j : ℕ) * ψ j (L x)) • η j x := by
    intro x
    have hd := extDeriv_potential_form P m L f ψ x
      (hf.differentiable (by simp) x) (fun j => (hψ j).differentiable (by simp) (L x))
    rw [hdiv (L x)] at hd
    exact hd
  let Ξ : TestFormOn U (m + 1) := dΦ - φ
  have hΞ : ∀ x, (Ξ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x =
      ∑ j : Fin (m + 1), ((-1 : ℝ) ^ (j : ℕ) * ψ j (L x)) • η j x := by
    intro x
    change (dΦ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x -
      (φ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x = _
    rw [hdΦ x, hφ x, add_sub_cancel_left]
  have hΞts : tsupport (Ξ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) ⊆ W := by
    refine (closure_minimal (fun x hx => ?_) (isClosed_tsupport f)).trans hfW
    by_contra hxf
    exact hx (by rw [hΞ x]; simp [hηzero _ x hxf])
  have hsplit : T φ = T.boundary Φ - T Ξ := by
    rw [CurrentOn.boundary_apply]
    change T.toAlgebraicCurrent φ = T.toAlgebraicCurrent dΦ - T.toAlgebraicCurrent (dΦ - φ)
    rw [T.toAlgebraicCurrent.map_sub dΦ φ]
    ring
  have hΦbound : ∀ z, ‖(Φ : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) z‖ ≤ F₀ * R * ∑ j, ‖θ j‖ := by
    intro z
    change ‖∑ j : Fin (m + 1), ((-1 : ℝ) ^ (j : ℕ) * (f z * ψ j (L z))) • θ j‖ ≤ _
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul]
    have hfz : |f z| ≤ F₀ := by simpa only [Real.norm_eq_abs] using hF₀ z
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hfz (hψb j (L z)) (abs_nonneg _) hF₀nn) (norm_nonneg _)
  have hΞbound : ∀ x, ‖(Ξ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x‖ ≤ R * ∑ j, H j := by
    intro x
    rw [hΞ x, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact mul_le_mul (hψb j (L x)) (hH j x) (norm_nonneg _) hR0
  have hbΦ := abs_apply_le_opNorm_mul_massOn P m U W T.boundary Φ B₁
    (F₀ * R * ∑ j, ‖θ j‖) ENNReal.toReal_nonneg hbTB₁ (hΦts.trans hfW) hΦbound
  have hTΞ := abs_apply_le_opNorm_mul_massOn P (m + 1) U W T Ξ B₀
    (R * ∑ j, H j) ENNReal.toReal_nonneg hTB₀ hΞts hΞbound
  rw [hsplit]
  calc |T.boundary Φ - T Ξ| ≤ |T.boundary Φ| + |T Ξ| := abs_sub _ _
    _ ≤ (P : ℝ) ^ m * B₁ * (F₀ * R * ∑ j, ‖θ j‖) + (P : ℝ) ^ (m + 1) * B₀ * (R * ∑ j, H j) :=
      add_le_add hbΦ hTΞ
    _ = C₁ * ((P : ℝ) ^ m * B₁ * F₀ * ∑ j, ‖θ j‖ + (P : ℝ) ^ (m + 1) * B₀ * ∑ j, H j) * M *
        ((volume (tsupport a)).toReal) ^ ((1 : ℝ) / ((m : ℝ) + 1)) := by
      rw [hR]
      ring







theorem pairing_wedge_kronecker : ∀ (P n : ℕ) (I : IncreasingMultiIndex n P), euclideanCovectorCoordinate (wedgeCovectors n (fun j => EuclideanSpace.proj (I j))) I = 1 ∧ ∀ J : IncreasingMultiIndex n P, J ≠ I → euclideanCovectorCoordinate (wedgeCovectors n (fun j => EuclideanSpace.proj (I j))) J = 0 := by
  intro P n I
  have hdet : ∀ J : IncreasingMultiIndex n P,
      euclideanCovectorCoordinate (wedgeCovectors n (fun j => EuclideanSpace.proj (I j))) J =
        Matrix.det (Matrix.of fun i j => if I i = J j then (1 : ℝ) else 0) := by
    intro J
    rw [euclideanCovectorCoordinate, wedgeCovectors_apply_det]
    congr 1
    ext i j
    simp [PiLp.single_apply]
  refine ⟨?_, fun J hJ => ?_⟩
  · have hone : (Matrix.of fun i j => if I i = I j then (1 : ℝ) else 0) = 1 := by
      ext i j
      simp [Matrix.one_apply, I.injective.eq_iff]
    rw [hdet, hone, Matrix.det_one]
  · obtain ⟨i, hi⟩ : ∃ i, ∀ j, I i ≠ J j := by
      by_contra h
      have hsub : range I ⊆ range J := by
        rintro _ ⟨i, rfl⟩
        by_contra hi
        exact h ⟨i, fun j hj => hi ⟨j, hj.symm⟩⟩
      have hrange : range I = range J :=
        Set.eq_of_subset_of_ncard_le hsub (by
          rw [Set.ncard_range_of_injective I.injective, Set.ncard_range_of_injective J.injective])
      exact hJ (OrderEmbedding.range_inj_of_wellFoundedLT.mp hrange).symm
    rw [hdet]
    exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [hi j]






theorem pairing_covector_ext : ∀ (P n : ℕ) (α β : Covector (EuclideanSpace ℝ (Fin P)) n), (∀ I : IncreasingMultiIndex n P, euclideanCovectorCoordinate α I = euclideanCovectorCoordinate β I) → α = β := by
  intro P n α β h
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  refine Module.Basis.ext_alternating (EuclideanSpace.basisFun (Fin P) ℝ).toBasis fun v hv => ?_
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  have hsm : StrictMono (v ∘ Tuple.sort v) :=
    (Tuple.monotone_sort v).strictMono_of_injective (hv.comp (Tuple.sort v).injective)
  let I : IncreasingMultiIndex n P := OrderEmbedding.ofStrictMono _ hsm
  have he : (fun i => EuclideanSpace.single (v i) (1 : ℝ)) =
      (fun j => EuclideanSpace.single (I j) (1 : ℝ)) ∘ ⇑(Tuple.sort v)⁻¹ := by
    funext i
    simp [I]
  rw [he, AlternatingMap.map_perm, AlternatingMap.map_perm]
  congr 1
  exact h I








private theorem covector_rotated_expansion : ∀ (P n : ℕ) (Q : EuclideanSpace ℝ (Fin P) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin P)) (φ : Covector (EuclideanSpace ℝ (Fin P)) n), φ = ∑ α : IncreasingMultiIndex n P, φ (fun i => Q.symm (EuclideanSpace.single (α i) (1 : ℝ))) • wedgeCovectors n (fun i => (EuclideanSpace.proj (α i) : EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ).comp (Q : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P))) := by
  intro P n Q φ
  have hexp : ContinuousAlternatingMap.compContinuousLinearMapCLM (Q.symm : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P)) φ =
      ∑ α : IncreasingMultiIndex n P, φ (fun i => Q.symm (EuclideanSpace.single (α i) (1 : ℝ))) •
        wedgeCovectors n (fun i => EuclideanSpace.proj (α i)) := by
    refine pairing_covector_ext P n _ _ fun I => ?_
    have hK := pairing_wedge_kronecker P n
    simp only [euclideanCovectorCoordinate] at hK ⊢
    rw [ContinuousAlternatingMap.sum_apply, Finset.sum_eq_single I]
    · rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, (hK I).1, mul_one]
      rfl
    · intro α _ hα
      rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, (hK α).2 I (Ne.symm hα), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ I) h
  have hφ : φ = ContinuousAlternatingMap.compContinuousLinearMapCLM (Q : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P))
      (ContinuousAlternatingMap.compContinuousLinearMapCLM (Q.symm : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P)) φ) := by
    ext v
    simp [Function.comp_def]
  conv_lhs => rw [hφ, hexp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, compContinuousLinearMapCLM_wedgeCovectors]






private theorem null_compact_cutoff : ∀ (N : ℕ) (F : Set (EuclideanSpace ℝ (Fin N))), IsCompact F → (volume : Measure (EuclideanSpace ℝ (Fin N))) F = 0 → ∀ δ : ℝ, 0 < δ → ∃ b : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b ∧ HasCompactSupport b ∧ (∀ y, 0 ≤ b y ∧ b y ≤ 1) ∧ (∀ y ∈ F, b y = 1) ∧ ((volume : Measure (EuclideanSpace ℝ (Fin N))) (tsupport b)).toReal ≤ δ := by
  intro N F hF hF0 δ hδ
  obtain ⟨G, hFG, hGo, hGδ⟩ := Set.exists_isOpen_lt_of_lt F (ENNReal.ofReal δ)
    (by rw [hF0]; exact ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨V, hVo, hFV, hVG, hVc⟩ := exists_open_between_and_isCompact_closure hF hGo hFG
  obtain ⟨b, hb0, hb1, hb01⟩ := exists_contMDiffMap_zero_one_of_isClosed
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin N))) (n := ⊤) hVo.isClosed_compl hF.isClosed
    (Set.disjoint_compl_left_iff_subset.mpr hFV)
  have hsupp : tsupport b ⊆ closure V :=
    closure_mono fun x hx => by_contra fun hxV => hx (hb0 hxV)
  refine ⟨b, contMDiff_iff_contDiff.mp b.contMDiff,
    hVc.of_isClosed_subset (isClosed_tsupport _) hsupp, fun y => hb01 y, fun y hy => hb1 hy, ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal hδ.le ((measure_mono (hsupp.trans hVG)).trans hGδ.le)









private theorem massOn_le_mul_measure_diff : ∀ (P m : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (T : CurrentOn U (m + 1)), (∀ W, IsCompactlyContainedOpen W U → T.massOn W + T.boundary.massOn W < ∞) → ∀ (μ : Measure (EuclideanSpace ℝ (Fin P))) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) (m + 1)), CurrentOn.IsMeasureRepresentation T μ ξ → (∀ᵐ x ∂μ, ∑ β : IncreasingMultiIndex (m + 1) P, (euclideanNVectorCoordinate (ξ x) β) ^ 2 = 1) → ∀ (Q : EuclideanSpace ℝ (Fin P) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin P)) (K : Set (EuclideanSpace ℝ (Fin P))), IsCompact K → (∀ α : IncreasingMultiIndex (m + 1) P, (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) ((fun x : EuclideanSpace ℝ (Fin P) => (WithLp.toLp 2 (fun i : Fin (m + 1) => Q x (α i)) : EuclideanSpace ℝ (Fin (m + 1)))) '' K) = 0) → ∃ C : ℝ≥0, ∀ W, IsCompactlyContainedOpen W U → T.massOn W ≤ (C : ℝ≥0∞) * μ (W \ K) := by
  intro P m U T hmass μ ξ hrep hξ Q K hK hnull
  classical
  let π : IncreasingMultiIndex (m + 1) P → EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := fun α =>
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i =>
        (EuclideanSpace.proj (α i) : EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ).comp (Q : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P)))
  let θ : IncreasingMultiIndex (m + 1) P → Covector (EuclideanSpace ℝ (Fin P)) (m + 1) := fun α =>
    wedgeCovectors (m + 1)
      (fun i => (EuclideanSpace.proj (α i) : EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ).comp (Q : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin P)))
  have hθπ : ∀ α, wedgeCovectors (m + 1)
      (fun i => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).comp (π α)) = θ α := fun α =>
    congrArg (wedgeCovectors (m + 1)) (funext fun i => ContinuousLinearMap.ext fun x => rfl)
  have hπK : ∀ α, (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) (π α '' K) = 0 := hnull
  let e : IncreasingMultiIndex (m + 1) P → Fin (m + 1) → EuclideanSpace ℝ (Fin P) := fun α i =>
    Q.symm (EuclideanSpace.single (α i) (1 : ℝ))
  let c : IncreasingMultiIndex (m + 1) P → ℝ := fun α => ∑ β : IncreasingMultiIndex (m + 1) P,
    |wedgeCovectors (m + 1) (fun j => (EuclideanSpace.proj (β j) : EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ)) (e α)|
  let c' : IncreasingMultiIndex (m + 1) P → ℝ := fun α => ∑ β : IncreasingMultiIndex (m + 1) P,
    |euclideanCovectorCoordinate (θ α) β|
  have hc : ∀ α, 0 ≤ c α := fun α => Finset.sum_nonneg fun β _ => abs_nonneg _
  have hc' : ∀ α, 0 ≤ c' α := fun α => Finset.sum_nonneg fun β _ => abs_nonneg _
  set S : ℝ := ∑ α : IncreasingMultiIndex (m + 1) P, c α * c' α
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ => mul_nonneg (hc α) (hc' α)
  have hξθ : ∀ α, ∀ᵐ x ∂μ, |ξ x (θ α)| ≤ c' α := fun α =>
    hξ.mono fun x hx => mass_measure_abs_nvector_apply_le P (m + 1) (ξ x) (θ α) hx
  refine ⟨Real.toNNReal (1 + S), fun W hW => ?_⟩
  have hW' : IsOpen W ∧ IsCompact (closure W) ∧ closure W ⊆ U := hW
  have hWU : W ⊆ U := subset_closure.trans hW'.2.2
  have hfin := ENNReal.add_lt_top.mp (hmass W hW)
  have hC0 : ((Real.toNNReal (1 + S) : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    rw [ne_eq, ENNReal.coe_eq_zero, Real.toNNReal_eq_zero, not_le]
    linarith
  by_cases hD : μ (W \ K) = ∞
  · rw [hD, ENNReal.mul_top hC0]
    exact le_top
  apply sSup_le
  rintro _ ⟨ω, hω, rfl⟩
  let f : IncreasingMultiIndex (m + 1) P → EuclideanSpace ℝ (Fin P) → ℝ := fun α x =>
    (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x (e α)
  have hf_smooth : ∀ α, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f α) := fun α =>
    (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin P)) ℝ (e α)).contDiff.comp ω.property.1.1
  have hf_cs : ∀ α, HasCompactSupport (f α) := fun α =>
    ω.property.1.2.comp_left (g := fun φ : Covector (EuclideanSpace ℝ (Fin P)) (m + 1) => φ (e α)) rfl
  have hf_supp : ∀ α, tsupport (f α) ⊆ W := fun α =>
    (tsupport_comp_subset (g := fun φ : Covector (EuclideanSpace ℝ (Fin P)) (m + 1) => φ (e α)) rfl _).trans hω.1
  have hf_bound : ∀ α x, |f α x| ≤ c α := fun α x =>
    (mass_measure_abs_covector_apply_le P (m + 1) _ (e α)).trans
      (mul_le_of_le_one_right (hc α) (hω.2 x))
  choose ζ hζ using fun α => mass_measure_exists_testForm_smul P (m + 1) U (f α) (θ α)
    (hf_smooth α) (hf_cs α) ((hf_supp α).trans hWU)
  have hωζ : ω = ∑ α, ζ α := by
    apply Subtype.ext
    funext x
    rw [Submodule.coe_sum, Finset.sum_apply]
    simp only [hζ]
    exact covector_rotated_expansion P (m + 1) Q _
  have hTζ : ∀ α, |T (ζ α)| ≤ c α * c' α * (μ (W \ K)).toReal := fun α =>
    mass_measure_abs_apply_top_form_le P m U W K T μ ξ hrep hW'.1 hWU hK hD (π α) (f α)
      (c α) (c' α) (hf_smooth α) (hf_cs α) (hf_supp α) (hf_bound α)
      (by rw [hθπ α]; exact hξθ α)
      (pullback_top_form_bound P m U W T hWU hfin.1 hfin.2 (f α) (hf_smooth α)
        (hf_cs α) (hf_supp α) (π α))
      (fun δ hδ => null_compact_cutoff (m + 1) (π α '' K)
        (hK.image (π α).continuous) (hπK α) δ hδ)
      (ζ α) (fun x => by rw [hθπ α]; exact hζ α x)
  have hTω : T ω ≤ (1 + S) * (μ (W \ K)).toReal := by
    calc T ω = ∑ α, T (ζ α) := by rw [hωζ]; exact map_sum T.toAlgebraicCurrent ζ Finset.univ
      _ ≤ ∑ α, |T (ζ α)| := Finset.sum_le_sum fun α _ => le_abs_self _
      _ ≤ ∑ α, c α * c' α * (μ (W \ K)).toReal := Finset.sum_le_sum fun α _ => hTζ α
      _ = S * (μ (W \ K)).toReal := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + S) * (μ (W \ K)).toReal :=
        mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
  calc ENNReal.ofReal (T ω) ≤ ENNReal.ofReal ((1 + S) * (μ (W \ K)).toReal) :=
        ENNReal.ofReal_le_ofReal hTω
    _ = ((Real.toNNReal (1 + S) : ℝ≥0) : ℝ≥0∞) * μ (W \ K) := by
      rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_toReal hD]
      rfl





private theorem compact_null_of_le_mul_diff : ∀ (P : ℕ) (U K : Set (EuclideanSpace ℝ (Fin P))) (μ : Measure (EuclideanSpace ℝ (Fin P))) (C : ℝ≥0), IsOpen U → IsCompact K → K ⊆ U → (∀ W, IsCompactlyContainedOpen W U → μ W < ∞) → (∀ W, IsCompactlyContainedOpen W U → μ W ≤ (C : ℝ≥0∞) * μ (W \ K)) → μ K = 0 := by
  intro P U K μ C hU hK hKU hfin hle
  obtain ⟨r₀, hr₀, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  have hr_pos : ∀ q : ℕ, 0 < r₀ / ((q : ℝ) + 1) := fun q => div_pos hr₀ (Nat.cast_add_one_pos q)
  have hcc : ∀ q : ℕ, IsCompactlyContainedOpen (thickening (r₀ / ((q : ℝ) + 1)) K) U := by
    intro q
    have hle₀ : r₀ / ((q : ℝ) + 1) ≤ r₀ :=
      div_le_self hr₀.le (le_add_of_nonneg_left (Nat.cast_nonneg q))
    refine ⟨isOpen_thickening, ?_, ?_⟩
    · exact hK.cthickening.of_isClosed_subset isClosed_closure
        (closure_thickening_subset_cthickening _ K)
    · exact (closure_thickening_subset_cthickening _ K).trans ((cthickening_mono hle₀ K).trans hsub)
  have hanti : Antitone fun q : ℕ => thickening (r₀ / ((q : ℝ) + 1)) K := by
    intro p q hpq
    refine thickening_mono (div_le_div_of_nonneg_left hr₀.le (Nat.cast_add_one_pos p) ?_) K
    have hpq' : (p : ℝ) ≤ q := Nat.cast_le.mpr hpq
    linarith
  have hInter : ∀ x, (∀ q : ℕ, x ∈ thickening (r₀ / ((q : ℝ) + 1)) K) → x ∈ K := by
    intro x hx
    rw [← hK.isClosed.closure_eq, closure_eq_iInter_thickening, mem_iInter₂]
    intro δ hδ
    obtain ⟨q, hq⟩ := exists_nat_gt (r₀ / δ)
    have hqδ : r₀ / ((q : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ hδ] at hq
      rw [div_lt_iff₀ (Nat.cast_add_one_pos q)]
      nlinarith
    exact thickening_mono hqδ.le K (hx q)
  have hdiff : Tendsto (fun q : ℕ => μ (thickening (r₀ / ((q : ℝ) + 1)) K \ K)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ)
      (s := fun q : ℕ => thickening (r₀ / ((q : ℝ) + 1)) K \ K)
      (fun q => (isOpen_thickening.measurableSet.diff hK.isClosed.measurableSet).nullMeasurableSet)
      (fun p q hpq => sdiff_subset_sdiff_left (hanti hpq))
      ⟨0, ((measure_mono sdiff_subset).trans_lt (hfin _ (hcc 0))).ne⟩
    have hempty : ⋂ q : ℕ, (thickening (r₀ / ((q : ℝ) + 1)) K \ K) = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      rw [mem_iInter] at hx
      exact (hx 0).2 (hInter x fun q => (hx q).1)
    rw [hempty, measure_empty] at h
    exact h
  have hlim : Tendsto (fun q : ℕ => (C : ℝ≥0∞) * μ (thickening (r₀ / ((q : ℝ) + 1)) K \ K))
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hdiff (Or.inr ENNReal.coe_ne_top)
  refine le_antisymm (ge_of_tendsto' hlim fun q => ?_) bot_le
  exact (measure_mono (self_subset_thickening (hr_pos q) K)).trans (hle _ (hcc q))




private theorem null_of_compact_null : ∀ (P : ℕ) (U E : Set (EuclideanSpace ℝ (Fin P))) (μ : Measure (EuclideanSpace ℝ (Fin P))), IsOpen U → μ Uᶜ = 0 → (∀ W, IsCompactlyContainedOpen W U → μ W < ∞) → MeasurableSet E → (∀ K, IsCompact K → K ⊆ E → K ⊆ U → μ K = 0) → μ E = 0 := by
  intro P U E μ hU hUc hfin hE hK
  choose ε hε hεU using fun x : U => Metric.isOpen_iff.1 hU x x.2
  have hcc : ∀ x : U, IsCompactlyContainedOpen (ball (x : EuclideanSpace ℝ (Fin P)) (ε x / 2)) U := fun x =>
    ⟨isOpen_ball, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans ((closedBall_subset_ball (half_lt_self (hε x))).trans
        (hεU x))⟩
  obtain ⟨S, hS, hSU⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : U => ball (x : EuclideanSpace ℝ (Fin P)) (ε x / 2))
      fun _ => isOpen_ball
  have hcover : U ⊆ ⋃ x ∈ S, ball (x : EuclideanSpace ℝ (Fin P)) (ε x / 2) := fun y hy =>
    hSU.superset (mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (half_pos (hε _))⟩)
  have hpiece : ∀ x : U, μ (E ∩ ball (x : EuclideanSpace ℝ (Fin P)) (ε x / 2)) = 0 := by
    intro x
    obtain ⟨hVo, hVc, hVU⟩ := hcc x
    have : IsFiniteMeasure (μ.restrict (ball (x : EuclideanSpace ℝ (Fin P)) (ε x / 2))) :=
      ⟨(Measure.restrict_apply_univ _).trans_lt (hfin _ (hcc x))⟩
    have hA : MeasurableSet (E ∩ ball (x : EuclideanSpace ℝ (Fin P)) (ε x / 2)) := hE.inter hVo.measurableSet
    rw [← Measure.restrict_eq_self μ inter_subset_right]
    by_contra hne
    obtain ⟨F, hFA, hFc, hF⟩ :=
      hA.exists_lt_isClosed_of_ne_top (measure_ne_top _ _) (pos_iff_ne_zero.2 hne)
    have hFV : F ⊆ closure (ball (x : EuclideanSpace ℝ (Fin P)) (ε x / 2)) :=
      (hFA.trans inter_subset_right).trans subset_closure
    have hF0 : μ F = 0 :=
      hK F (hVc.of_isClosed_subset hFc hFV) (hFA.trans inter_subset_left) (hFV.trans hVU)
    exact lt_irrefl _ (hF.trans_le ((Measure.restrict_apply_le _ _).trans hF0.le))
  have hEU : μ (E ∩ U) = 0 := by
    refine measure_mono_null ?_ ((measure_biUnion_null_iff hS).2 fun x _ => hpiece x)
    rintro y ⟨hyE, hyU⟩
    obtain ⟨x, hxS, hyx⟩ := mem_iUnion₂.1 (hcover hyU)
    exact mem_iUnion₂.2 ⟨x, hxS, hyE, hyx⟩
  have hEUc : μ (E \ U) = 0 := measure_mono_null (sdiff_subset_compl E U) hUc
  refine nonpos_iff_eq_zero.1 ((measure_le_inter_add_sdiff μ E U).trans_eq ?_)
  rw [hEU, hEUc, add_zero]

open scoped CompactlySupported in
theorem mass_measure_representation : ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ T : CurrentOn U k, (∀ W, IsCompactlyContainedOpen W U → T.massOn W < ∞) → (∃ μ : Measure (EuclideanSpace ℝ (Fin P)), CurrentOn.IsMassMeasure T μ) ∧ ∀ μ : Measure (EuclideanSpace ℝ (Fin P)), CurrentOn.IsMassMeasure T μ → ∃ ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k, StronglyMeasurable ξ ∧ (∀ᵐ x ∂μ, ∑ α : IncreasingMultiIndex k P, (euclideanNVectorCoordinate (ξ x) α) ^ 2 = 1) ∧ CurrentOn.IsMeasureRepresentation T μ ξ := by
  have hexp := covector_eq_sum_euclideanCovectorCoordinate_smul_wedge
  have h_coordinates : ∀ (P k : ℕ), ∃ e : Covector (EuclideanSpace ℝ (Fin P)) k ≃L[ℝ] EuclideanSpace ℝ (IncreasingMultiIndex k P), (∀ (φ : Covector (EuclideanSpace ℝ (Fin P)) k) (α : IncreasingMultiIndex k P), e φ α = euclideanCovectorCoordinate φ α) ∧ (∀ φ : Covector (EuclideanSpace ℝ (Fin P)) k, ‖e φ‖ = euclideanCovectorNorm φ) ∧ (∀ α : IncreasingMultiIndex k P, euclideanCovectorCoordinate (wedgeCovectors k (fun j => EuclideanSpace.proj (α j))) α = 1) ∧ ∀ α β : IncreasingMultiIndex k P, α ≠ β → euclideanCovectorCoordinate (wedgeCovectors k (fun j => EuclideanSpace.proj (α j))) β = 0 := by
    intro P k
    classical
    have hK : ∀ β γ : IncreasingMultiIndex k P,
        euclideanCovectorCoordinate (wedgeCovectors k (fun j => EuclideanSpace.proj (β j))) γ =
          if β = γ then 1 else 0 := by
      intro β γ
      rw [euclideanCovectorCoordinate, wedgeCovectors_apply_det]
      split_ifs with hβγ
      · subst hβγ
        convert Matrix.det_one (n := Fin k) (R := ℝ)
        ext i j
        simp [Matrix.one_apply, PiLp.single_apply, β.injective.eq_iff]
      · obtain ⟨i, hi⟩ : ∃ i, ∀ j, β i ≠ γ j := by
          by_contra! h
          apply hβγ
          rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
          have hsub : Set.range β ⊆ Set.range γ := by
            rintro _ ⟨i, rfl⟩
            obtain ⟨j, hj⟩ := h i
            exact ⟨j, hj.symm⟩
          refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.finite_range γ)
          rw [Set.ncard_range_of_injective γ.injective, Set.ncard_range_of_injective β.injective]
        exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [PiLp.single_apply, hi j]
    set H := EuclideanSpace ℝ (IncreasingMultiIndex k P)
    set dx : IncreasingMultiIndex k P → Covector (EuclideanSpace ℝ (Fin P)) k :=
      fun β => wedgeCovectors k (fun j => EuclideanSpace.proj (β j)) with hdx
    let cL : Covector (EuclideanSpace ℝ (Fin P)) k →L[ℝ] H :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : IncreasingMultiIndex k P => ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun α =>
          ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin P)) ℝ (fun j => EuclideanSpace.single (α j) (1 : ℝ)))
    have hcL : ∀ φ α, cL φ α = euclideanCovectorCoordinate φ α := fun φ α => rfl
    let dL : H →L[ℝ] Covector (EuclideanSpace ℝ (Fin P)) k :=
      ∑ β : IncreasingMultiIndex k P, (EuclideanSpace.proj β : H →L[ℝ] ℝ).smulRight (dx β)
    have hdL : ∀ h : H, dL h = ∑ β, h β • dx β := by
      intro h
      simp only [dL, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
      rfl
    have h1 : Function.LeftInverse dL cL := by
      intro φ
      rw [hdL]
      exact (hexp P k φ).symm
    have h2 : Function.RightInverse dL cL := by
      intro h
      ext α
      rw [hcL, hdL]
      simp only [euclideanCovectorCoordinate, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      have : ∀ β, dx β (fun j => EuclideanSpace.single (α j) (1:ℝ)) = if β = α then 1 else 0 :=
        fun β => hK β α
      simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    let e : Covector (EuclideanSpace ℝ (Fin P)) k ≃L[ℝ] H := ContinuousLinearEquiv.equivOfInverse cL dL h1 h2
    refine ⟨e, fun φ α => rfl, ?_, fun α => by rw [hK]; simp, fun α β h => by rw [hK]; simp [h]⟩
    intro φ
    rw [EuclideanSpace.norm_eq, euclideanCovectorNorm]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun α => ⇑α) ?_ ?_ ?_ ?_
    · intro α _; simp [α.strictMono]
    · intro α _ β _ h; exact DFunLike.coe_injective h
    · intro I hI
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hI
      exact ⟨OrderEmbedding.ofStrictMono I hI, by simp, rfl⟩
    · intro α _
      change (e φ α) ^ 2 = _
      simp [e, ContinuousLinearEquiv.equivOfInverse, hcL, euclideanCovectorCoordinate, EuclideanSpace.basisFun_apply]
  have hexh := exists_compactlyContainedOpen_exhaustion
  have h_measure_uniqueness : ∀ (P : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin P)), μ₁ Uᶜ = 0 → μ₂ Uᶜ = 0 → (∀ W, IsCompactlyContainedOpen W U → μ₁ W = μ₂ W) → (∀ W, IsCompactlyContainedOpen W U → μ₁ W < ∞) → μ₁ = μ₂ := by
    intro P U hU μ₁ μ₂ h1 h2 hagree hfin
    obtain ⟨W, hW, hK⟩ := hexh P U hU
    have hUcov : U = ⋃ i, W i := by
      apply Subset.antisymm
      · intro x hx
        obtain ⟨i, hi⟩ := hK {x} isCompact_singleton (singleton_subset_iff.2 hx)
        exact mem_iUnion.2 ⟨i, hi rfl⟩
      · exact iUnion_subset fun i => subset_closure.trans (hW i).2.2
    let C : Set (Set (EuclideanSpace ℝ (Fin P))) := {S | IsCompactlyContainedOpen S U} ∪ {S | MeasurableSet S ∧ S ⊆ Uᶜ}
    have hcc_inter : ∀ S S', IsCompactlyContainedOpen S U → IsOpen S' → IsCompactlyContainedOpen (S ∩ S') U := by
      intro S S' hS hS'
      refine ⟨hS.1.inter hS', ?_, ?_⟩
      · exact hS.2.1.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)
      · exact (closure_mono inter_subset_left).trans hS.2.2
    have hpi : IsPiSystem C := by
      rintro S (hS | hS) S' (hS' | hS') _
      · exact Or.inl (hcc_inter S S' hS hS'.1)
      · right
        refine ⟨hS.1.measurableSet.inter hS'.1, ?_⟩
        exact inter_subset_right.trans hS'.2
      · right
        refine ⟨hS.1.inter hS'.1.measurableSet, inter_subset_left.trans hS.2⟩
      · exact Or.inr ⟨hS.1.inter hS'.1, inter_subset_left.trans hS.2⟩
    have hgen : (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin P))) = MeasurableSpace.generateFrom C := by
      apply le_antisymm
      · rw [BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin P))]
        refine MeasurableSpace.generateFrom_le fun O hO => ?_
        have hO : IsOpen O := hO
        have hO' : O = (O ∩ Uᶜ) ∪ ⋃ i, (W i ∩ O) := by
          ext x
          constructor
          · intro hx
            by_cases hxU : x ∈ U
            · rw [hUcov] at hxU
              obtain ⟨i, hi⟩ := mem_iUnion.1 hxU
              exact Or.inr (mem_iUnion.2 ⟨i, hi, hx⟩)
            · exact Or.inl ⟨hx, hxU⟩
          · rintro (hx | hx)
            · exact hx.1
            · obtain ⟨i, hi⟩ := mem_iUnion.1 hx; exact hi.2
        rw [hO']
        refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun i => ?_)
        · exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨hO.measurableSet.inter hU.isClosed_compl.measurableSet, inter_subset_right⟩)
        · exact MeasurableSpace.measurableSet_generateFrom (Or.inl (hcc_inter _ _ (hW i) hO))
      · refine MeasurableSpace.generateFrom_le fun S hS => ?_
        rcases hS with hS | hS
        · exact hS.1.measurableSet
        · exact hS.1
    let B : ℕ → Set (EuclideanSpace ℝ (Fin P)) := fun i => Nat.casesOn i Uᶜ (fun j => W j)
    refine Measure.ext_of_generateFrom_of_iUnion C B hgen hpi ?_ ?_ ?_ ?_
    · apply eq_univ_of_forall
      intro x
      by_cases hx : x ∈ U
      · rw [hUcov] at hx
        obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨i + 1, hi⟩
      · exact mem_iUnion.2 ⟨0, hx⟩
    · intro i
      cases i with
      | zero => exact Or.inr ⟨hU.isClosed_compl.measurableSet, subset_rfl⟩
      | succ j => exact Or.inl (hW j)
    · intro i
      cases i with
      | zero => simp [B, h1]
      | succ j => exact (hfin _ (hW j)).ne
    · rintro S (hS | hS)
      · exact hagree S hS
      · rw [measure_mono_null hS.2 h1, measure_mono_null hS.2 h2]
  have hmass := abs_apply_le_of_massOn_le
  have hmoll := exists_testFormOn_covectorEuclideanNorm_sub_le
  have hcoord := h_coordinates
  have h_extension : ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ T : CurrentOn U k, (∀ W, IsCompactlyContainedOpen W U → T.massOn W < ∞) → ∃ L : (EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k) → ℝ, (∀ ω : TestFormOn U k, L (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) = T ω) ∧ (∀ g₁ g₂ : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k, Continuous g₁ → HasCompactSupport g₁ → tsupport g₁ ⊆ U → Continuous g₂ → HasCompactSupport g₂ → tsupport g₂ ⊆ U → L (g₁ + g₂) = L g₁ + L g₂) ∧ (∀ (c : ℝ) (g : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k), Continuous g → HasCompactSupport g → tsupport g ⊆ U → L (c • g) = c * L g) ∧ ∀ (W : Set (EuclideanSpace ℝ (Fin P))) (g : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k), IsCompactlyContainedOpen W U → Continuous g → tsupport g ⊆ W → (∀ x, euclideanCovectorNorm (g x) ≤ 1) → ENNReal.ofReal (L g) ≤ T.massOn W := by
    intro P k U hU T hT
    classical
    obtain ⟨e, -, he_norm, -, -⟩ := hcoord P k
    have hN : ∀ a : Covector (EuclideanSpace ℝ (Fin P)) k, euclideanCovectorNorm a = ‖e a‖ := fun a => (he_norm a).symm
    have hN_add : ∀ a b : Covector (EuclideanSpace ℝ (Fin P)) k,
        euclideanCovectorNorm (a + b) ≤ euclideanCovectorNorm a + euclideanCovectorNorm b := by
      intro a b; simp only [hN, map_add]; exact norm_add_le _ _
    have hN_sub : ∀ a b : Covector (EuclideanSpace ℝ (Fin P)) k,
        euclideanCovectorNorm (a - b) ≤ euclideanCovectorNorm a + euclideanCovectorNorm b := by
      intro a b; simp only [hN, map_sub]; exact norm_sub_le _ _
    have hN_smul : ∀ (c : ℝ) (a : Covector (EuclideanSpace ℝ (Fin P)) k),
        euclideanCovectorNorm (c • a) = |c| * euclideanCovectorNorm a := by
      intro c a; simp only [hN, map_smul, norm_smul, Real.norm_eq_abs]
    have hcco_union : ∀ W₁ W₂, IsCompactlyContainedOpen W₁ U → IsCompactlyContainedOpen W₂ U →
        IsCompactlyContainedOpen (W₁ ∪ W₂) U := by
      intro W₁ W₂ h₁ h₂
      refine ⟨h₁.1.union h₂.1, ?_, ?_⟩
      · rw [closure_union]; exact h₁.2.1.union h₂.2.1
      · rw [closure_union]; exact union_subset h₁.2.2 h₂.2.2
    have hdiff : ∀ W, IsCompactlyContainedOpen W U → ∀ (η ζ : TestFormOn U k) (δ : ℝ),
        tsupport (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ W →
        tsupport (ζ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ W →
        (∀ x, euclideanCovectorNorm ((η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x -
          (ζ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ δ) →
        |T η - T ζ| ≤ (T.massOn W).toReal * δ := by
      intro W hW η ζ δ hη hζ hδ
      have hB : T.massOn W ≤ ENNReal.ofReal (T.massOn W).toReal := by
        rw [ENNReal.ofReal_toReal (hT W hW).ne]
      have hsupp : tsupport ((η - ζ : TestFormOn U k) : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ W := by
        have : ((η - ζ : TestFormOn U k) : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) =
            fun x => (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x - (ζ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x := rfl
        rw [this]
        exact (tsupport_sub _ _).trans (union_subset hη hζ)
      have h := hmass P k U W T (η - ζ) (T.massOn W).toReal δ ENNReal.toReal_nonneg hB hsupp
        (fun x => hδ x)
      have hsub : T (η - ζ) = T η - T ζ := map_sub T.toAlgebraicCurrent η ζ
      rwa [hsub] at h
    have happrox : ∀ g : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k, Continuous g → HasCompactSupport g →
        tsupport g ⊆ U → ∃ W, IsCompactlyContainedOpen W U ∧ tsupport g ⊆ W ∧
          ∃ η : ℕ → TestFormOn U k, (∀ j, tsupport (η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ W) ∧
            ∀ j x, euclideanCovectorNorm (g x - (η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤
              1 / ((j : ℝ) + 1) := by
      intro g hg hgc hgU
      obtain ⟨W, hWo, hgW, hWU, hWc⟩ :=
        exists_open_between_and_isCompact_closure hgc.isCompact hU hgU
      refine ⟨W, ⟨hWo, hWc, hWU⟩, hgW, ?_⟩
      have := fun j : ℕ => hmoll P k U W g hWo (subset_closure.trans hWU) hg hgc hgW
        (1 / ((j : ℝ) + 1)) (by positivity)
      choose η hηW hη using this
      exact ⟨η, hηW, hη⟩
    choose! Wg hWg hgWg ηg hηgW hηg using happrox
    let L : (EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k) → ℝ := fun g => limUnder atTop (fun j => T (ηg g j))
    have hinv : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hconv : ∀ g : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k, Continuous g → HasCompactSupport g →
        tsupport g ⊆ U → Tendsto (fun j => T (ηg g j)) atTop (𝓝 (L g)) := by
      intro g hg hgc hgU
      apply CauchySeq.tendsto_limUnder
      set B := (T.massOn (Wg g)).toReal with hBdef
      refine cauchySeq_of_le_tendsto_0 (fun M : ℕ => B * (2 * (1 / ((M : ℝ) + 1)))) ?_ ?_
      · intro n m M hn hm
        rw [Real.dist_eq]
        have hδ : ∀ x, euclideanCovectorNorm ((ηg g n : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x -
            (ηg g m : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ 1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by
          intro x
          have h1 := hηg g hg hgc hgU n x
          have h2 := hηg g hg hgc hgU m x
          have := hN_sub (g x - (ηg g m : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)
            (g x - (ηg g n : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)
          have hrw : (g x - (ηg g m : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) -
              (g x - (ηg g n : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) =
              (ηg g n : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x - (ηg g m : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x := by
            abel
          rw [hrw] at this
          linarith
        have h := hdiff (Wg g) (hWg g hg hgc hgU) (ηg g n) (ηg g m) _
          (hηgW g hg hgc hgU n) (hηgW g hg hgc hgU m) hδ
        have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
        have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast Nat.add_le_add_right hn 1
        have hm' : 1 / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast Nat.add_le_add_right hm 1
        calc |T (ηg g n) - T (ηg g m)| ≤ B * (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) := h
          _ ≤ B * (2 * (1 / ((M : ℝ) + 1))) := by
            apply mul_le_mul_of_nonneg_left _ hB0; linarith
      · have := (hinv.const_mul 2).const_mul B
        simpa using this
    have hlim : ∀ g : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k, Continuous g → HasCompactSupport g →
        tsupport g ⊆ U → ∀ (W : Set (EuclideanSpace ℝ (Fin P))) (ζ : ℕ → TestFormOn U k) (δ : ℕ → ℝ),
        IsCompactlyContainedOpen W U → (∀ j, tsupport (ζ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ W) →
        Tendsto δ atTop (𝓝 0) →
        (∀ j x, euclideanCovectorNorm (g x - (ζ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ δ j) →
        Tendsto (fun j => T (ζ j)) atTop (𝓝 (L g)) := by
      intro g hg hgc hgU W ζ δ hW hζW hδ hζ
      have hW' := hcco_union W (Wg g) hW (hWg g hg hgc hgU)
      set B := (T.massOn (W ∪ Wg g)).toReal
      refine (hconv g hg hgc hgU).congr_dist ?_
      refine squeeze_zero (fun j => dist_nonneg) (fun j => ?_) (g := fun j : ℕ => B * (1 / ((j : ℝ) + 1) + δ j)) ?_
      · rw [Real.dist_eq]
        apply hdiff (W ∪ Wg g) hW' (ηg g j) (ζ j)
        · exact (hηgW g hg hgc hgU j).trans subset_union_right
        · exact (hζW j).trans subset_union_left
        · intro x
          have h1 := hηg g hg hgc hgU j x
          have h2 := hζ j x
          have := hN_sub (g x - (ζ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)
            (g x - (ηg g j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)
          have hrw : (g x - (ζ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) -
              (g x - (ηg g j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) =
              (ηg g j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x - (ζ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x := by
            abel
          rw [hrw] at this
          linarith
      · have := (hinv.add hδ).const_mul B
        simpa using this
    have hmemω : ∀ ω : TestFormOn U k, Continuous (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ∧
        HasCompactSupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ∧
        tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ U :=
      fun ω => ⟨ω.property.1.1.continuous, ω.property.1.2, ω.property.2⟩
    refine ⟨L, ?_, ?_, ?_, ?_⟩
    · intro ω
      obtain ⟨hc, hcs, hsU⟩ := hmemω ω
      have h := hlim _ hc hcs hsU (Wg (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k)) (fun _ => ω) (fun _ => 0)
        (hWg _ hc hcs hsU) (fun _ => hgWg _ hc hcs hsU) tendsto_const_nhds
        (fun j x => by simp)
      exact tendsto_nhds_unique h tendsto_const_nhds
    · intro g₁ g₂ h1 h1c h1U h2 h2c h2U
      have h12 : Continuous (g₁ + g₂) := h1.add h2
      have h12c : HasCompactSupport (g₁ + g₂) := h1c.add h2c
      have h12U : tsupport (g₁ + g₂) ⊆ U := (tsupport_add g₁ g₂).trans (union_subset h1U h2U)
      have h := hlim (g₁ + g₂) h12 h12c h12U (Wg g₁ ∪ Wg g₂)
        (fun j => ηg g₁ j + ηg g₂ j) (fun j => 2 * (1 / ((j : ℝ) + 1)))
        (hcco_union _ _ (hWg g₁ h1 h1c h1U) (hWg g₂ h2 h2c h2U)) ?_ ?_ ?_
      · have hsum : Tendsto (fun j => T (ηg g₁ j + ηg g₂ j)) atTop (𝓝 (L g₁ + L g₂)) := by
          have := (hconv g₁ h1 h1c h1U).add (hconv g₂ h2 h2c h2U)
          refine this.congr fun j => ?_
          exact (map_add T.toAlgebraicCurrent (ηg g₁ j) (ηg g₂ j)).symm
        exact tendsto_nhds_unique h hsum
      · intro j
        have : ((ηg g₁ j + ηg g₂ j : TestFormOn U k) : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) =
            (ηg g₁ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) + (ηg g₂ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) := rfl
        rw [this]
        exact (tsupport_add _ _).trans (union_subset_union (hηgW g₁ h1 h1c h1U j)
          (hηgW g₂ h2 h2c h2U j))
      · simpa using hinv.const_mul 2
      · intro j x
        have e1 := hηg g₁ h1 h1c h1U j x
        have e2 := hηg g₂ h2 h2c h2U j x
        have := hN_add (g₁ x - (ηg g₁ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)
          (g₂ x - (ηg g₂ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)
        have hrw : (g₁ + g₂) x - ((ηg g₁ j + ηg g₂ j : TestFormOn U k) : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x
            = (g₁ x - (ηg g₁ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) +
              (g₂ x - (ηg g₂ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) := by
          simp only [Pi.add_apply, Submodule.coe_add]
          abel
        rw [hrw]
        linarith
    · intro c g hg hgc hgU
      have hcg : Continuous (c • g) := hg.const_smul c
      have hcgc : HasCompactSupport (c • g) := hgc.smul_left
      have hcgU : tsupport (c • g) ⊆ U := (tsupport_smul_subset_right (fun _ => c) g).trans hgU
      have h := hlim (c • g) hcg hcgc hcgU (Wg g) (fun j => c • ηg g j)
        (fun j => |c| * (1 / ((j : ℝ) + 1))) (hWg g hg hgc hgU) ?_ ?_ ?_
      · have hsc : Tendsto (fun j => T (c • ηg g j)) atTop (𝓝 (c * L g)) := by
          have := (hconv g hg hgc hgU).const_mul c
          refine this.congr fun j => ?_
          exact (map_smul T.toAlgebraicCurrent c (ηg g j)).symm
        exact tendsto_nhds_unique h hsc
      · intro j
        have : ((c • ηg g j : TestFormOn U k) : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) =
            fun x => c • (ηg g j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x := rfl
        rw [this]
        exact (tsupport_smul_subset_right (fun _ => c) _).trans (hηgW g hg hgc hgU j)
      · simpa using hinv.const_mul |c|
      · intro j x
        have e1 := hηg g hg hgc hgU j x
        have hrw : (c • g) x - ((c • ηg g j : TestFormOn U k) : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x =
            c • (g x - (ηg g j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) := by
          simp only [Pi.smul_apply, Submodule.coe_smul, smul_sub]
        rw [hrw, hN_smul]
        exact mul_le_mul_of_nonneg_left e1 (abs_nonneg c)
    · intro W g hW hg hgW hg1
      have hgc : HasCompactSupport g :=
        hW.2.1.of_isClosed_subset (isClosed_tsupport g) (hgW.trans subset_closure)
      have hgU : tsupport g ⊆ U := hgW.trans (subset_closure.trans hW.2.2)
      have := fun j : ℕ => hmoll P k U W g hW.1 (subset_closure.trans hW.2.2) hg hgc hgW
        (1 / ((j : ℝ) + 1)) (by positivity)
      choose η hηW hη using this
      have h := hlim g hg hgc hgU W η (fun j => 1 / ((j : ℝ) + 1)) hW hηW hinv hη
      set B := (T.massOn W).toReal with hBdef
      have hB : T.massOn W ≤ ENNReal.ofReal B := by rw [hBdef, ENNReal.ofReal_toReal (hT W hW).ne]
      have hbound : ∀ j, T (η j) ≤ B * (1 + 1 / ((j : ℝ) + 1)) := by
        intro j
        have hj := hmass P k U W T (η j) B (1 + 1 / ((j : ℝ) + 1)) ENNReal.toReal_nonneg hB (hηW j)
          (fun x => by
            have h1 := hη j x
            have h2 := hg1 x
            have := hN_sub (g x) (g x - (η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)
            have hrw : g x - (g x - (η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) =
                (η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x := by abel
            rw [hrw] at this
            linarith)
        exact (le_abs_self _).trans hj
      have hlimB : Tendsto (fun j : ℕ => B * (1 + 1 / ((j : ℝ) + 1))) atTop (𝓝 B) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
        simpa using this.const_mul B
      have hLB : L g ≤ B := le_of_tendsto_of_tendsto' h hlimB hbound
      calc ENNReal.ofReal (L g) ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hLB
        _ = T.massOn W := by rw [hBdef, ENNReal.ofReal_toReal (hT W hW).ne]
  have h_riesz_open : ∀ (P : ℕ) (ι : Type) [Fintype ι] (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ L : (EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ ι) → ℝ, (∀ g₁ g₂ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ ι, Continuous g₁ → HasCompactSupport g₁ → tsupport g₁ ⊆ U → Continuous g₂ → HasCompactSupport g₂ → tsupport g₂ ⊆ U → L (g₁ + g₂) = L g₁ + L g₂) → (∀ (c : ℝ) (g : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ ι), Continuous g → HasCompactSupport g → tsupport g ⊆ U → L (c • g) = c * L g) → (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ g : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ ι, Continuous g → tsupport g ⊆ K → (∀ x, ‖g x‖ ≤ 1) → L g ≤ C) → ∃ (μ : Measure (EuclideanSpace ℝ (Fin P))) (ν : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ ι), μ Uᶜ = 0 ∧ StronglyMeasurable ν ∧ (∀ᵐ x ∂μ, ‖ν x‖ = 1) ∧ (∀ g : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ ι, Continuous g → HasCompactSupport g → tsupport g ⊆ U → Integrable (fun x => inner ℝ (g x) (ν x)) μ ∧ L g = ∫ x, inner ℝ (g x) (ν x) ∂μ) ∧ ∀ W : Set (EuclideanSpace ℝ (Fin P)), IsOpen W → W ⊆ U → μ W = ⨆ (g : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ ι) (_ : Continuous g ∧ HasCompactSupport g ∧ tsupport g ⊆ W ∧ ∀ x, ‖g x‖ ≤ 1), ENNReal.ofReal (L g) := by
    intro P ι _ U hU L hLadd hLsmul hLbdd
    classical
    have : LocallyCompactSpace U := hU.locallyCompactSpace
    let ext : C_c(U, EuclideanSpace ℝ ι) → EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ ι :=
      fun f x => if hx : x ∈ U then f ⟨x, hx⟩ else 0
    have hext_eq : ∀ f : C_c(U, EuclideanSpace ℝ ι), ext f = Function.extend Subtype.val f 0 := by
      intro f; funext x
      by_cases hx : x ∈ U
      · simp only [ext, hx, ↓reduceDIte]
        exact (Subtype.val_injective.extend_apply f 0 ⟨x, hx⟩).symm
      · simp only [ext, hx, ↓reduceDIte]
        rw [Function.extend_apply']
        · rfl
        · rintro ⟨y, rfl⟩; exact hx y.2
    have hext_val : ∀ (f : C_c(U, EuclideanSpace ℝ ι)) (y : U), ext f y = f y := by
      intro f y; simp [ext, y.2]
    have hext_out : ∀ (f : C_c(U, EuclideanSpace ℝ ι)) (x : EuclideanSpace ℝ (Fin P)), x ∉ U → ext f x = 0 := by
      intro f x hx; simp [ext, hx]
    have hext_cont : ∀ f : C_c(U, EuclideanSpace ℝ ι), Continuous (ext f) := by
      intro f; rw [hext_eq]
      exact HasCompactSupport.continuous_extend_zero hU f.continuous f.hasCompactSupport
    have hext_tsupp : ∀ f : C_c(U, EuclideanSpace ℝ ι),
        tsupport (ext f) ⊆ Subtype.val '' tsupport f := by
      intro f
      have hK : IsCompact (Subtype.val '' tsupport f) :=
        f.hasCompactSupport.isCompact.image continuous_subtype_val
      apply closure_minimal _ hK.isClosed
      intro x hx
      by_cases hxU : x ∈ U
      · refine ⟨⟨x, hxU⟩, subset_tsupport _ ?_, rfl⟩
        rw [Function.mem_support] at hx ⊢
        rwa [← hext_val f ⟨x, hxU⟩]
      · exact absurd (hext_out f x hxU) hx
    have hext_cs : ∀ f : C_c(U, EuclideanSpace ℝ ι), HasCompactSupport (ext f) := by
      intro f
      exact (f.hasCompactSupport.isCompact.image continuous_subtype_val).of_isClosed_subset
        (isClosed_tsupport _) (hext_tsupp f)
    have hext_U : ∀ f : C_c(U, EuclideanSpace ℝ ι), tsupport (ext f) ⊆ U := by
      intro f
      refine (hext_tsupp f).trans ?_
      rintro _ ⟨y, -, rfl⟩; exact y.2
    have hext_add : ∀ f g : C_c(U, EuclideanSpace ℝ ι), ext (f + g) = ext f + ext g := by
      intro f g; funext x
      by_cases hx : x ∈ U
      · simp [ext, hx]
      · simp [ext, hx]
    have hext_smul : ∀ (c : ℝ) (f : C_c(U, EuclideanSpace ℝ ι)), ext (c • f) = c • ext f := by
      intro c f; funext x
      by_cases hx : x ∈ U
      · simp [ext, hx]
      · simp [ext, hx]
    have hext_norm : ∀ (f : C_c(U, EuclideanSpace ℝ ι)) (b : ℝ), 0 ≤ b → (∀ y, ‖f y‖ ≤ b) →
        ∀ x, ‖ext f x‖ ≤ b := by
      intro f b hb hf x
      by_cases hx : x ∈ U
      · rw [show ext f x = f ⟨x, hx⟩ from hext_val f ⟨x, hx⟩]; exact hf _
      · rw [hext_out f x hx, norm_zero]; exact hb
    let Λ : C_c(U, EuclideanSpace ℝ ι) →ₗ[ℝ] ℝ :=
      { toFun := fun f => L (ext f)
        map_add' := fun f g => by
          simp only [hext_add]
          exact hLadd _ _ (hext_cont f) (hext_cs f) (hext_U f) (hext_cont g) (hext_cs g) (hext_U g)
        map_smul' := fun c f => by
          simp only [hext_smul, RingHom.id_apply, smul_eq_mul]
          exact hLsmul c _ (hext_cont f) (hext_cs f) (hext_U f) }
    have hΛ : IsLocallyBoundedCcFunctional Λ := by
      intro K hK
      have hK' : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
      obtain ⟨C, hC⟩ := hLbdd _ hK' (by rintro _ ⟨y, -, rfl⟩; exact y.2)
      refine ⟨C, ?_⟩
      rintro _ ⟨ω, ⟨hω1, hωK⟩, rfl⟩
      exact hC (ext ω) (hext_cont ω) ((hext_tsupp ω).trans (image_mono hωK))
        (hext_norm ω 1 zero_le_one hω1)
    obtain ⟨ν₀, hν₀, hν₀1, hrep⟩ := riesz_representation_caratheodory Λ hΛ
    set μU := vectorFunctionalEnvelopeMeasure Λ hΛ with hμU
    have : SigmaCompactSpace U := inferInstance
    have : IsFiniteMeasureOnCompacts μU := inferInstance
    have hcarath_null : ∀ A : Set U, MeasurableSet[μU.toOuterMeasure.caratheodory] A →
        NullMeasurableSet A μU := by
      intro A hA
      set An : ℕ → Set U := fun n => A ∩ compactCovering U n
      have hAn : ∀ n, MeasurableSet[μU.toOuterMeasure.caratheodory] (An n) := fun n =>
        hA.inter (le_toOuterMeasure_caratheodory μU _
          (isCompact_compactCovering U n).isClosed.measurableSet)
      have hfin : ∀ n, μU (An n) < ∞ := fun n =>
        (measure_mono inter_subset_right).trans_lt (isCompact_compactCovering U n).measure_lt_top
      set B : ℕ → Set U := fun n => toMeasurable μU (An n)
      have hnull : ∀ n, μU (B n \ An n) = 0 := by
        intro n
        have h := (OuterMeasure.isCaratheodory_iff μU.toOuterMeasure).1 (hAn n) (B n)
        have hinter : B n ∩ An n = An n := inter_eq_right.2 (subset_toMeasurable μU _)
        rw [hinter] at h
        change μU (B n) = μU (An n) + μU (B n \ An n) at h
        rw [measure_toMeasurable] at h
        exact (ENNReal.add_right_inj (hfin n).ne).1 (h.symm.trans (add_zero _).symm)
      have hAB : A ⊆ ⋃ n, B n := by
        intro x hx
        obtain ⟨n, hn⟩ := mem_iUnion.1 ((iUnion_compactCovering U).symm ▸ mem_univ x)
        exact mem_iUnion.2 ⟨n, subset_toMeasurable μU _ ⟨hx, hn⟩⟩
      have hdiff : μU ((⋃ n, B n) \ A) = 0 := by
        apply measure_mono_null _ (measure_iUnion_null hnull)
        intro x hx
        obtain ⟨n, hn⟩ := mem_iUnion.1 hx.1
        exact mem_iUnion.2 ⟨n, hn, fun h => hx.2 h.1⟩
      refine (MeasurableSet.iUnion fun n => measurableSet_toMeasurable μU (An n)).nullMeasurableSet.congr ?_
      refine ae_eq_set.2 ⟨hdiff, ?_⟩
      rw [sdiff_eq_empty.2 hAB, measure_empty]
    have hν₀null : NullMeasurable ν₀ μU := by
      intro s hs
      exact hcarath_null _ (hν₀.measurable hs)
    have hν₀ae : AEMeasurable ν₀ μU := hν₀null.aemeasurable
    have hν₀1' : ∀ᵐ y ∂μU, ‖ν₀ y‖ = 1 :=
      (ae_toOuterMeasure_caratheodory_iff μU).1 hν₀1
    obtain ⟨ν₂, hν₂m, hν₂le, hν₀₂⟩ : ∃ ν₂ : U → EuclideanSpace ℝ ι, Measurable ν₂ ∧
        (∀ y, ‖ν₂ y‖ ≤ 1) ∧ ν₀ =ᵐ[μU] ν₂ := by
      obtain ⟨ν₁, hν₁m, hν₀₁⟩ : ∃ ν₁ : U → EuclideanSpace ℝ ι, Measurable ν₁ ∧ ν₀ =ᵐ[μU] ν₁ :=
        ⟨hν₀ae.mk ν₀, hν₀ae.measurable_mk, hν₀ae.ae_eq_mk⟩
      refine ⟨fun y => if ‖ν₁ y‖ ≤ 1 then ν₁ y else 0,
        Measurable.ite (measurableSet_le hν₁m.norm measurable_const) hν₁m measurable_const,
        fun y => ?_, ?_⟩
      · change ‖(if ‖ν₁ y‖ ≤ 1 then ν₁ y else 0)‖ ≤ 1
        split_ifs with h
        · exact h
        · simp
      · filter_upwards [hν₀₁, hν₀1'] with y h1 h2
        simp only [← h1, h2, le_refl, ite_true]
    have hν₂1 : ∀ᵐ y ∂μU, ‖ν₂ y‖ = 1 := by
      filter_upwards [hν₀₂, hν₀1'] with y h1 h2
      rw [← h1, h2]
    have hrepU : ∀ f : C_c(U, EuclideanSpace ℝ ι), Λ f = ∫ y, inner ℝ (f y) (ν₂ y) ∂μU := by
      intro f
      rw [hrep f]
      have hae : (fun y => inner ℝ (f y) (ν₀ y)) =ᵐ[(isRadonOuterMeasure_toOuterMeasure μU).toCaratheodoryMeasure]
          (fun y => inner ℝ (f y) (ν₂ y)) := by
        refine (ae_toOuterMeasure_caratheodory_iff μU).2 ?_
        filter_upwards [hν₀₂] with y hy
        rw [hy]
      rw [integral_congr_ae hae]
      apply integral_radonCaratheodoryMeasure
      have : Measurable fun y => inner ℝ (f y) (ν₂ y) :=
        (continuous_fst.inner continuous_snd).measurable.comp (f.continuous.measurable.prodMk hν₂m)
      exact this.stronglyMeasurable
    have hintU : ∀ f : C_c(U, EuclideanSpace ℝ ι), Integrable (fun y => inner ℝ (f y) (ν₂ y)) μU := by
      intro f
      have hf : Integrable (fun y => f y) μU := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
      refine hf.norm.mono' ?_ (Eventually.of_forall fun y => ?_)
      · exact ((continuous_fst.inner continuous_snd).measurable.comp
          (f.continuous.measurable.prodMk hν₂m)).aestronglyMeasurable
      · calc ‖inner ℝ (f y) (ν₂ y)‖ ≤ ‖f y‖ * ‖ν₂ y‖ := norm_inner_le_norm _ _
          _ ≤ ‖f y‖ * 1 := mul_le_mul_of_nonneg_left (hν₂le y) (norm_nonneg _)
          _ = ‖f y‖ := mul_one _
    have hemb : MeasurableEmbedding (Subtype.val : U → EuclideanSpace ℝ (Fin P)) :=
      MeasurableEmbedding.subtype_coe hU.measurableSet
    obtain ⟨μ, hμdef⟩ : ∃ μ : Measure (EuclideanSpace ℝ (Fin P)), μ = Measure.map Subtype.val μU := ⟨_, rfl⟩
    obtain ⟨ν, hνval, hνout, hνm⟩ : ∃ ν : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ ι, (∀ y : U, ν y = ν₂ y) ∧
        (∀ x, x ∉ U → ν x = 0) ∧ Measurable ν := by
      refine ⟨fun x => if hx : x ∈ U then ν₂ ⟨x, hx⟩ else 0, fun y => by simp,
        fun x hx => by simp [hx], ?_⟩
      exact Measurable.dite (f := ν₂) (g := fun _ => (0 : EuclideanSpace ℝ ι)) hν₂m
        measurable_const hU.measurableSet
    have hνle : ∀ x, ‖ν x‖ ≤ 1 := by
      intro x; by_cases hx : x ∈ U
      · rw [show ν x = ν₂ ⟨x, hx⟩ from hνval ⟨x, hx⟩]; exact hν₂le _
      · rw [hνout x hx, norm_zero]; exact zero_le_one
    have hrestr : ∀ g : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ ι, Continuous g → HasCompactSupport g →
        tsupport g ⊆ U → ∃ f : C_c(U, EuclideanSpace ℝ ι), (∀ y : U, f y = g y) ∧ ext f = g := by
      intro g hg hgc hgU
      have hcomp : IsCompact (Subtype.val ⁻¹' tsupport g : Set U) := by
        rw [Subtype.isCompact_iff]
        have : Subtype.val '' (Subtype.val ⁻¹' tsupport g : Set U) = tsupport g := by
          rw [image_preimage_eq_inter_range, Subtype.range_coe]; exact inter_eq_left.2 hgU
        rw [this]; exact hgc.isCompact
      let f : C_c(U, EuclideanSpace ℝ ι) :=
        { toFun := fun y => g y
          continuous_toFun := hg.comp continuous_subtype_val
          hasCompactSupport' := hcomp.of_isClosed_subset (isClosed_tsupport _)
            (tsupport_comp_subset_preimage g continuous_subtype_val) }
      refine ⟨f, fun y => rfl, ?_⟩
      funext x
      by_cases hx : x ∈ U
      · rw [show ext f x = f ⟨x, hx⟩ from hext_val f ⟨x, hx⟩]; rfl
      · rw [hext_out f x hx]
        exact (image_eq_zero_of_notMem_tsupport fun h => hx (hgU h)).symm
    refine ⟨μ, ν, ?_, hνm.stronglyMeasurable, ?_, ?_, ?_⟩
    · rw [hμdef, hemb.map_apply]
      have : (Subtype.val ⁻¹' Uᶜ : Set U) = ∅ := by
        ext y; simp
      rw [this, measure_empty]
    · rw [hμdef, hemb.ae_map_iff]
      filter_upwards [hν₂1] with y hy
      rw [hνval]; exact hy
    · intro g hg hgc hgU
      obtain ⟨f, hf, hfg⟩ := hrestr g hg hgc hgU
      have hcomp : (fun y : U => inner ℝ (g y) (ν y)) = fun y => inner ℝ (f y) (ν₂ y) := by
        funext y; rw [hf, hνval]
      constructor
      · rw [hμdef, hemb.integrable_map_iff]
        change Integrable (fun y : U => inner ℝ (g y) (ν y)) μU
        rw [hcomp]; exact hintU f
      · rw [hμdef, hemb.integral_map, hcomp, ← hrepU f]
        change L g = L (ext f)
        rw [hfg]
    · intro W hWo hWU
      set S : ℝ≥0∞ := ⨆ (g : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ ι) (_ : Continuous g ∧ HasCompactSupport g ∧
        tsupport g ⊆ W ∧ ∀ x, ‖g x‖ ≤ 1), ENNReal.ofReal (L g) with hS
      have hμW : μ W = μU (Subtype.val ⁻¹' W) := by rw [hμdef]; exact hemb.map_apply μU W
      apply le_antisymm
      · rw [hμW]
        have hW'o : IsOpen (Subtype.val ⁻¹' W : Set U) := hWo.preimage continuous_subtype_val
        rw [hW'o.measure_eq_iSup_isCompact μU]
        refine iSup_le fun K => iSup_le fun hKW => iSup_le fun hK => ?_
        obtain ⟨φ, hφ1, hφc, hφW, hφr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hW'o hKW
        obtain ⟨u, hu⟩ : ∃ u : C_c(U, ℝ≥0), ∀ y, (u y : ℝ) = φ y := by
          refine ⟨⟨⟨fun y => ⟨φ y, (Set.mem_Icc.1 (hφr y)).1⟩, φ.continuous.subtype_mk _⟩, ?_⟩,
            fun y => rfl⟩
          refine hφc.of_isClosed_subset (isClosed_tsupport _) (closure_mono ?_)
          intro y hy h0
          exact hy (Subtype.ext h0)
        have hu_int : Integrable (fun y => (u y : ℝ)) μU :=
          (NNReal.continuous_coe.comp u.continuous).integrable_of_hasCompactSupport
            (u.hasCompactSupport.comp_left (by simp))
        have hKu : μU K ≤ ENNReal.ofReal (∫ y, (u y : ℝ) ∂μU) := by
          rw [ofReal_integral_eq_lintegral_ofReal hu_int (Eventually.of_forall fun y => (u y).2),
            ← lintegral_indicator_one hK.isClosed.measurableSet]
          apply lintegral_mono
          intro y
          by_cases hy : y ∈ K
          · simp [indicator_of_mem hy, hu, hφ1 hy]
          · simp [indicator_of_notMem hy]
        have henv := riesz_representation_positive_envelope Λ hΛ u
        rw [← henv] at hKu
        refine hKu.trans ?_
        by_cases hStop : S = ∞
        · rw [hStop]; exact le_top
        · have hbd : ∀ b ∈ Λ '' {ω : C_c(U, EuclideanSpace ℝ ι) | ∀ x, ‖ω x‖ ≤ (u x : ℝ)},
              b ≤ S.toReal := by
            rintro _ ⟨ω, hω, rfl⟩
            have hωsupp : tsupport ω ⊆ tsupport φ := by
              apply closure_mono
              intro y hy
              rw [Function.mem_support] at hy ⊢
              intro h0
              apply hy
              have := hω y
              rw [hu, h0] at this
              exact norm_le_zero_iff.1 this
            have hadm : Continuous (ext ω) ∧ HasCompactSupport (ext ω) ∧ tsupport (ext ω) ⊆ W ∧
                ∀ x, ‖ext ω x‖ ≤ 1 := by
              refine ⟨hext_cont ω, hext_cs ω, ?_, hext_norm ω 1 zero_le_one fun y => ?_⟩
              · refine (hext_tsupp ω).trans ?_
                rintro _ ⟨y, hy, rfl⟩
                exact hφW (hωsupp hy)
              · exact (hω y).trans (by rw [hu]; exact (Set.mem_Icc.1 (hφr y)).2)
            have hle : ENNReal.ofReal (L (ext ω)) ≤ S :=
              le_iSup₂_of_le (f := fun (g : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ ι)
                (_ : Continuous g ∧ HasCompactSupport g ∧ tsupport g ⊆ W ∧ ∀ x, ‖g x‖ ≤ 1) =>
                  ENNReal.ofReal (L g)) (ext ω) hadm le_rfl
            exact (ENNReal.ofReal_le_iff_le_toReal hStop).1 hle
          have hne : (Λ '' {ω : C_c(U, EuclideanSpace ℝ ι) | ∀ x, ‖ω x‖ ≤ (u x : ℝ)}).Nonempty :=
            ⟨Λ 0, 0, fun x => by simp, rfl⟩
          calc ENNReal.ofReal (sSup (Λ '' {ω : C_c(U, EuclideanSpace ℝ ι) | ∀ x, ‖ω x‖ ≤ (u x : ℝ)}))
              ≤ ENNReal.ofReal S.toReal := ENNReal.ofReal_le_ofReal (csSup_le hne hbd)
            _ = S := ENNReal.ofReal_toReal hStop
      · refine iSup₂_le fun g hg => ?_
        obtain ⟨hgc, hgcs, hgW, hg1⟩ := hg
        have hgU : tsupport g ⊆ U := hgW.trans hWU
        obtain ⟨f, hf, hfg⟩ := hrestr g hgc hgcs hgU
        have hLg : L g = ∫ y, inner ℝ (f y) (ν₂ y) ∂μU := by
          rw [← hrepU f]; change L g = L (ext f); rw [hfg]
        rw [hLg, hμW]
        set A : Set U := Subtype.val ⁻¹' tsupport g
        have hA : MeasurableSet A := (isClosed_tsupport g).measurableSet.preimage measurable_subtype_coe
        have hAW : A ⊆ Subtype.val ⁻¹' W := preimage_mono hgW
        have hAfin : μU A < ∞ := by
          have : IsCompact A := by
            rw [Subtype.isCompact_iff]
            have : Subtype.val '' A = tsupport g := by
              rw [image_preimage_eq_inter_range, Subtype.range_coe]; exact inter_eq_left.2 hgU
            rw [this]; exact hgcs.isCompact
          exact this.measure_lt_top
        have hle : ∫ y, inner ℝ (f y) (ν₂ y) ∂μU ≤ ∫ y, A.indicator 1 y ∂μU := by
          apply integral_mono (hintU f)
          · exact (integrable_indicator_iff hA).2 (integrableOn_const hAfin.ne)
          · intro y
            by_cases hy : y ∈ A
            · rw [indicator_of_mem hy]
              calc inner ℝ (f y) (ν₂ y) ≤ ‖f y‖ * ‖ν₂ y‖ := real_inner_le_norm _ _
                _ ≤ 1 * 1 := by
                  apply mul_le_mul _ (hν₂le y) (norm_nonneg _) zero_le_one
                  rw [hf]; exact hg1 _
                _ = 1 := one_mul 1
            · rw [indicator_of_notMem hy]
              have : f y = 0 := by rw [hf]; exact image_eq_zero_of_notMem_tsupport hy
              simp [this]
        rw [integral_indicator_one hA] at hle
        calc ENNReal.ofReal (∫ y, inner ℝ (f y) (ν₂ y) ∂μU) ≤ ENNReal.ofReal (μU.real A) :=
              ENNReal.ofReal_le_ofReal hle
          _ = μU A := by rw [measureReal_def, ENNReal.ofReal_toReal hAfin.ne]
          _ ≤ μU (Subtype.val ⁻¹' W) := measure_mono hAW
  intro P k U hU T hT
  by_cases hkP : P < k
  · have hT0 : ∀ ω : TestFormOn U k, T ω = 0 :=
      current_apply_eq_zero_of_lt_degree P k U T hkP
    have hmass0 : ∀ W, T.massOn W = 0 := by
      intro W
      refine le_antisymm (sSup_le ?_) bot_le
      rintro _ ⟨ω, -, rfl⟩
      simp [hT0 ω]
    have hMM0 : CurrentOn.IsMassMeasure T (0 : Measure (EuclideanSpace ℝ (Fin P))) :=
      ⟨by simp, fun W _ => by simp [hmass0 W]⟩
    refine ⟨⟨0, hMM0⟩, fun μ hμ => ?_⟩
    have hμ0 : μ = 0 := h_measure_uniqueness P U hU μ 0 hμ.1 (by simp)
      (fun W hW => by rw [hμ.2 W hW, hmass0 W]; simp)
      (fun W hW => by rw [hμ.2 W hW, hmass0 W]; exact ENNReal.zero_lt_top)
    subst hμ0
    exact ⟨fun _ => 0, stronglyMeasurable_const, by simp, fun ω => ⟨by simp, by simp [hT0 ω]⟩⟩
  · obtain ⟨e, he_coord, he_norm, he_diag, he_off⟩ := h_coordinates P k
    obtain ⟨L, hLT, hLadd, hLsmul, hLmass⟩ := h_extension P k U hU T hT
    let LH : (EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (IncreasingMultiIndex k P)) → ℝ :=
      fun g => L (fun x => e.symm (g x))
    have hcont : ∀ g : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (IncreasingMultiIndex k P), Continuous g →
        Continuous (fun x => e.symm (g x)) := fun g hg => e.symm.continuous.comp hg
    have htsupp : ∀ g : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (IncreasingMultiIndex k P),
        tsupport (fun x => e.symm (g x)) ⊆ tsupport g := fun g =>
      tsupport_comp_subset (g := fun v => e.symm v) (map_zero e.symm) g
    have hcs : ∀ g : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (IncreasingMultiIndex k P), HasCompactSupport g →
        HasCompactSupport (fun x => e.symm (g x)) := fun g hg =>
      hg.comp_left (g := fun v => e.symm v) (map_zero e.symm)
    have hnorm_symm : ∀ v : EuclideanSpace ℝ (IncreasingMultiIndex k P),
        euclideanCovectorNorm (e.symm v) = ‖v‖ := fun v => by
      rw [← he_norm, e.apply_symm_apply]
    have hLHadd : ∀ g₁ g₂ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (IncreasingMultiIndex k P), Continuous g₁ →
        HasCompactSupport g₁ → tsupport g₁ ⊆ U → Continuous g₂ → HasCompactSupport g₂ →
        tsupport g₂ ⊆ U → LH (g₁ + g₂) = LH g₁ + LH g₂ := by
      intro g₁ g₂ h1 h1c h1U h2 h2c h2U
      have := hLadd _ _ (hcont g₁ h1) (hcs g₁ h1c) ((htsupp g₁).trans h1U)
        (hcont g₂ h2) (hcs g₂ h2c) ((htsupp g₂).trans h2U)
      have hf : (fun x => e.symm ((g₁ + g₂) x)) =
          (fun x => e.symm (g₁ x)) + (fun x => e.symm (g₂ x)) := by
        funext x; simp
      simp only [LH, hf]
      exact this
    have hLHsmul : ∀ (c : ℝ) (g : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (IncreasingMultiIndex k P)), Continuous g →
        HasCompactSupport g → tsupport g ⊆ U → LH (c • g) = c * LH g := by
      intro c g hg hgc hgU
      have := hLsmul c _ (hcont g hg) (hcs g hgc) ((htsupp g).trans hgU)
      have hf : (fun x => e.symm ((c • g) x)) = c • (fun x => e.symm (g x)) := by
        funext x; simp
      simp only [LH, hf]
      exact this
    have hLHbdd : ∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → ∃ C : ℝ,
        ∀ g : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (IncreasingMultiIndex k P), Continuous g → tsupport g ⊆ K →
          (∀ x, ‖g x‖ ≤ 1) → LH g ≤ C := by
      intro K hK hKU
      obtain ⟨W, hWo, hKW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
      have hW : IsCompactlyContainedOpen W U := ⟨hWo, hWc, hWU⟩
      refine ⟨(T.massOn W).toReal, fun g hg hgK hg1 => ?_⟩
      have h := hLmass W _ hW (hcont g hg) ((htsupp g).trans (hgK.trans hKW))
        (fun x => by rw [hnorm_symm]; exact hg1 x)
      exact (ENNReal.ofReal_le_iff_le_toReal (hT W hW).ne).1 h
    obtain ⟨μ₀, ν, hμ₀U, hνmeas, hνunit, hrep, hμ₀W⟩ :=
      h_riesz_open P (IncreasingMultiIndex k P) U hU LH hLHadd hLHsmul hLHbdd
    have hLHω : ∀ ω : TestFormOn U k,
        LH (fun x => e ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) = T ω := by
      intro ω
      have : (fun x => e.symm (e ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x))) =
          (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) := by
        funext x; simp
      simp only [LH, this, hLT]
    have hωcont : ∀ ω : TestFormOn U k, Continuous (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) :=
      fun ω => ω.property.1.1.continuous
    have hωcs : ∀ ω : TestFormOn U k,
        HasCompactSupport (fun x => e ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) := fun ω =>
      ω.property.1.2.comp_left (g := fun v => e v) (map_zero e)
    have hωts : ∀ ω : TestFormOn U k,
        tsupport (fun x => e ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) ⊆
          tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) := fun ω =>
      tsupport_comp_subset (g := fun v => e v) (map_zero e) _
    have hmass : ∀ W, IsCompactlyContainedOpen W U → μ₀ W = T.massOn W := by
      intro W hW
      rw [hμ₀W W hW.1 (subset_closure.trans hW.2.2)]
      apply le_antisymm
      · refine iSup₂_le fun g hg => ?_
        exact hLmass W _ hW (hcont g hg.1) ((htsupp g).trans hg.2.2.1)
          (fun x => by rw [hnorm_symm]; exact hg.2.2.2 x)
      · refine sSup_le ?_
        rintro _ ⟨ω, hω, rfl⟩
        change ENNReal.ofReal (T ω) ≤ _
        rw [← hLHω ω]
        refine le_iSup₂_of_le (f := fun (g : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (IncreasingMultiIndex k P))
          (_ : Continuous g ∧ HasCompactSupport g ∧ tsupport g ⊆ W ∧ ∀ x, ‖g x‖ ≤ 1) =>
            ENNReal.ofReal (LH g))
          (fun x => e ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) ⟨e.continuous.comp (hωcont ω),
            hωcs ω, (hωts ω).trans hω.1, fun x => by rw [he_norm]; exact hω.2 x⟩ le_rfl
    have hMM : CurrentOn.IsMassMeasure T μ₀ := ⟨hμ₀U, hmass⟩
    refine ⟨⟨μ₀, hMM⟩, fun μ hμ => ?_⟩
    have hμeq : μ = μ₀ := h_measure_uniqueness P U hU μ μ₀ hμ.1 hμ₀U
      (fun W hW => by rw [hμ.2 W hW, hmass W hW]) (fun W hW => by rw [hμ.2 W hW]; exact hT W hW)
    subst hμeq
    let eL : Covector (EuclideanSpace ℝ (Fin P)) k →L[ℝ] EuclideanSpace ℝ (IncreasingMultiIndex k P) := e
    let Φ : EuclideanSpace ℝ (IncreasingMultiIndex k P) → NVector (EuclideanSpace ℝ (Fin P)) k :=
      fun v => (innerSL ℝ v).comp eL
    have hΦc : Continuous Φ := (innerSL ℝ).continuous.clm_comp_const eL
    have hΦ : ∀ v φ, Φ v φ = inner ℝ v (e φ) := fun v φ => rfl
    refine ⟨fun x => Φ (ν x), hΦc.comp_stronglyMeasurable hνmeas, ?_, ?_⟩
    · filter_upwards [hνunit] with x hx
      have hcoord : ∀ α, euclideanNVectorCoordinate (Φ (ν x)) α = ν x α := by
        intro α
        rw [euclideanNVectorCoordinate, hΦ, PiLp.inner_apply]
        rw [Finset.sum_eq_single α]
        · rw [he_coord, he_diag]; simp
        · intro β _ hβ
          rw [he_coord, he_off α β (Ne.symm hβ)]; simp
        · simp
      simp only [hcoord]
      have h2 := EuclideanSpace.norm_eq (ν x)
      rw [hx] at h2
      have h3 : (∑ i, ‖(ν x) i‖ ^ 2) = 1 := by
        have h4 := congrArg (· ^ 2) h2
        simp only [one_pow] at h4
        rw [h4, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
      simpa [Real.norm_eq_abs, sq_abs] using h3
    · intro ω
      have hfun : (fun x => Φ (ν x) ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) =
          (fun x => inner ℝ (e ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) (ν x)) := by
        funext x; rw [hΦ, real_inner_comm]
      obtain ⟨hint, heq⟩ := hrep (fun x => e ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x))
        (e.continuous.comp (hωcont ω)) (hωcs ω) ((hωts ω).trans ω.property.2)
      refine ⟨by rw [hfun]; exact hint, ?_⟩
      rw [hfun, ← heq, hLHω ω]








theorem projection_null : ∀ (P m : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ T : CurrentOn U (m + 1), (∀ W, IsCompactlyContainedOpen W U → T.massOn W + T.boundary.massOn W < ∞) → ∀ μ : Measure (EuclideanSpace ℝ (Fin P)), CurrentOn.IsMassMeasure T μ → ∀ (Q : EuclideanSpace ℝ (Fin P) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin P)) (E : Set (EuclideanSpace ℝ (Fin P))), MeasurableSet E → (∀ α : IncreasingMultiIndex (m + 1) P, (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) ((fun x : EuclideanSpace ℝ (Fin P) => (WithLp.toLp 2 (fun i : Fin (m + 1) => Q x (α i)) : EuclideanSpace ℝ (Fin (m + 1)))) '' E) = 0) → μ E = 0 := by
  intro P m U hU T hmass μ hμ Q E hE hproj
  have hT : ∀ W, IsCompactlyContainedOpen W U → T.massOn W < ∞ := fun W hW =>
    (ENNReal.add_lt_top.1 (hmass W hW)).1
  obtain ⟨ξ, -, hξ, hrep⟩ :=
    (mass_measure_representation P (m + 1) U hU T hT).2 μ hμ
  have hfin : ∀ W, IsCompactlyContainedOpen W U → μ W < ∞ := fun W hW =>
    (hμ.2 W hW).trans_lt (hT W hW)
  refine null_of_compact_null P U E μ hU hμ.1 hfin hE fun K hK hKE hKU => ?_
  obtain ⟨C, hC⟩ := massOn_le_mul_measure_diff P m U T hmass μ ξ hrep hξ Q K hK
    fun α => measure_mono_null (image_mono hKE) (hproj α)
  exact compact_null_of_le_mul_diff P U K μ C hU hK hKU hfin fun W hW =>
    (hμ.2 W hW).trans_le (hC W hW)






theorem mass_measure_abs_continuous :
    ∀ (P m : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ T : CurrentOn U (m + 1),
      (∀ W, IsCompactlyContainedOpen W U → T.massOn W + T.boundary.massOn W < ∞) →
      ∀ μ : Measure (EuclideanSpace ℝ (Fin P)), CurrentOn.IsMassMeasure T μ → μ ≪ (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin P))) := by
  intro P m U hU T hT μ hμ
  refine Measure.AbsolutelyContinuous.mk fun B hB hB0 => ?_
  refine projection_null P m U hU T hT μ hμ
    (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin P))) B hB fun α => nonpos_iff_eq_zero.mp ?_
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume (m + 1)]
  refine (LipschitzOnWith.euclideanHausdorffMeasure_image_le (K := 1)
    (m + 1) (LipschitzWith.lipschitzOnWith ?_)).trans_eq (by rw [hB0, mul_zero])
  refine LipschitzWith.mk_one fun x y => ?_
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [LinearIsometryEquiv.coe_refl, id]
  exact Finset.sum_le_sum_of_injOn α α.injective.injOn (Finset.subset_univ _)
    (fun _ _ => le_rfl) fun _ _ _ => sq_nonneg _

end

end DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
