/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Integrality.CycleReduction
public import DifferentialGeometry.Analysis.GeometricMeasure.Integrality.IntegerDensity
public import DifferentialGeometry.Analysis.GeometricMeasure.Integrality.Localization
public import DifferentialGeometry.Analysis.GeometricMeasure.Isoperimetric.IsoperimetricInequality
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.RectifiabilityTheorem
public import DifferentialGeometry.Analysis.GeometricMeasure.Slicing.Slicing

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal _root_.Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Integrality

open DifferentialGeometry.Analysis.GeometricMeasure.Currents
open CurrentOn
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

local notation "Eucl " n:max => EuclideanSpace ℝ (Fin n)

private theorem slicing_theorem :
  ∀ (P m : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ T : CurrentOn U (m + 1),
    (∀ W, IsCompactlyContainedOpen W U → T.massOn W < ∞ ∧ T.boundary.massOn W < ∞) →
    ∀ (f : Eucl P → ℝ) (L : ℝ≥0), LipschitzOnWith L f U →
    ∃ S : ℝ → CurrentOn U m,
      (∀ t, CurrentOn.IsSlice T f t (S t)) ∧
      (∀ t, (S t).support ⊆ T.support ∩ {x | f x = t}) ∧
      (CurrentOn.IsIntegerMultiplicity T → ∀ᵐ t ∂(volume : Measure ℝ), CurrentOn.IsIntegerMultiplicity (S t)) ∧
      ∀ W, IsOpen W → W ⊆ U →
      ∀ LW : ℝ≥0, (∀ᵐ x ∂(volume : Measure (Eucl P)), x ∈ W → ‖fderiv ℝ f x‖₊ ≤ LW) →
      ∀ a b : ℝ, a < b →
        ∀ R : CurrentOn U (m + 1), CurrentOn.IsRestriction T {x | x ∈ U ∧ a < f x ∧ f x < b} R →
          ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ t ∈ Ioo a b, (S t).massOn W ≤ g t) ∧
            ∫⁻ t in Ioo a b, g t ≤ (LW : ℝ≥0∞) * R.massOn W := by
  intro P m U hU T hT f L hf
  choose S hS using Slicing.exists_slice P m U hU T hT f L hf
  exact ⟨S, hS, fun t => Slicing.support_slice_subset P m U hU T f L hf t (S t) (hS t),
    fun hIM => by
      filter_upwards [Slicing.integer_multiplicity_ae P m U hU T hT f L hf hIM] with t ht
      exact ht (S t) (hS t),
    Slicing.mass_bound P m U hU T hT f L hf S hS⟩

theorem isIntegerMultiplicity_int_linear_comb :
    ∀ (P n : ℕ) (U : Set (Eucl P)), IsOpen U → ∀ (T₁ T₂ S : CurrentOn U n) (a b : ℤ),
      CurrentOn.IsIntegerMultiplicity T₁ → CurrentOn.IsIntegerMultiplicity T₂ →
      (∀ ω, S ω = (a : ℝ) * T₁ ω + (b : ℝ) * T₂ ω) → CurrentOn.IsIntegerMultiplicity S := by
  intro P n U hU T₁ T₂ S a b h₁ h₂ hS
  have hfin : ∀ X : CurrentOn U n, CurrentOn.IsIntegerMultiplicity X →
      ∀ W, IsCompactlyContainedOpen W U → X.massOn W < ∞ := by
    rintro X ⟨M, θ, ξ, hM, -, hX⟩ W ⟨hWo, hWc, hWU⟩
    rw [mass_rectifiableCurrentIntegral P n U hU X M θ ξ hM hX W hWo]
    exact (lintegral_mono_set (inter_subset_inter_right M subset_closure)).trans_lt
      (hM.integrableOn _ hWc hWU).setLIntegral_lt_top
  obtain ⟨T, hT0, hT1, hT⟩ : ∃ T : ℕ → CurrentOn U n,
      T 0 = T₁ ∧ T 1 = T₂ ∧ ∀ r, CurrentOn.IsIntegerMultiplicity (T r) :=
    ⟨fun r => if r = 1 then T₂ else T₁, rfl, rfl, fun r => by
      change CurrentOn.IsIntegerMultiplicity (if r = 1 then T₂ else T₁)
      split_ifs <;> assumption⟩
  obtain ⟨c, hc0, hc1, hc⟩ : ∃ c : ℕ → ℤ,
      c 0 = a ∧ c 1 = b ∧ ∀ r ∉ ({0, 1} : Finset ℕ), c r = 0 :=
    ⟨fun r => if r = 0 then a else if r = 1 then b else 0, rfl, rfl, fun r hr => by
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      change (if r = 0 then a else if r = 1 then b else 0) = 0
      rw [ite_eq_right hr.1, ite_eq_right hr.2]⟩
  obtain ⟨S', hS', -, hS'im⟩ := integer_multiplicity_tsum P n U hU T c hT fun W hW => by
    have h0 : ∀ r ∉ ({0, 1} : Finset ℕ), ((c r).natAbs : ℝ≥0∞) * (T r).massOn W = 0 :=
      fun r hr => by rw [hc r hr, Int.natAbs_zero, Nat.cast_zero, zero_mul]
    rw [tsum_eq_sum h0, Finset.sum_pair (zero_ne_one : (0 : ℕ) ≠ 1), hT0, hT1, hc0, hc1]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (hfin T₁ h₁ W hW),
      ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (hfin T₂ h₂ W hW)⟩
  have hS'S : S' = S := CurrentOn.ext fun ω => by
    have h0 : ∀ r ∉ ({0, 1} : Finset ℕ), (c r : ℝ) * T r ω = 0 :=
      fun r hr => by rw [hc r hr, Int.cast_zero, zero_mul]
    have h : HasSum (fun r => (c r : ℝ) * T r ω) (∑ r ∈ ({0, 1} : Finset ℕ), (c r : ℝ) * T r ω) :=
      hasSum_sum_of_ne_finset_zero h0
    rw [Finset.sum_pair (zero_ne_one : (0 : ℕ) ≠ 1), hT0, hT1, hc0, hc1, ← hS ω] at h
    exact (hS' ω).unique h
  exact hS'S ▸ hS'im

private theorem localization : ∀ (P m : ℕ), (∀ (K : Set (EuclideanSpace ℝ (Fin P))), IsCompact K → ∀ (Tj : ℕ → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)) (T : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)), (∀ j, IsIntegral (Tj j)) → (∀ j, (Tj j).support ⊆ K) → (⨆ j, ((Tj j).mass + (Tj j).boundary.mass)) < ∞ → WeaklyConvergesOn Tj T → IsIntegerMultiplicity T) → (∀ (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (Tj : ℕ → CurrentOn U (m + 1)) (T : CurrentOn U (m + 1)), (∀ j, IsIntegral (Tj j)) → (∀ W, IsCompactlyContainedOpen W U → (⨆ j, ((Tj j).massOn W + (Tj j).boundary.massOn W)) < ∞) → WeaklyConvergesOn Tj T → IsIntegerMultiplicity T) := by
  have restr_congr : ∀ {P k : ℕ} {U A : Set (EuclideanSpace ℝ (Fin P))} {X S : CurrentOn U k},
      IsRestriction X A S → ∀ ω ω' : TestFormOn U k,
      (∀ x ∈ A, (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) →
      S ω = S ω' := by
    intro P k U A X S hS ω ω' h
    obtain ⟨hA, μ, v, -, hSω⟩ := hS
    rw [hSω, hSω]
    refine setIntegral_congr_fun hA ?_
    intro x hx
    exact congrArg (v x) (h x hx)
  have abs_apply_orthonormal_le : ∀ {P k : ℕ} {τ : Fin k → EuclideanSpace ℝ (Fin P)}, Orthonormal ℝ τ →
      ∀ (α : Covector (EuclideanSpace ℝ (Fin P)) k), |α τ| ≤ ‖α‖ := by
    intro P k τ hτ α
    have h1 := α.le_opNorm τ
    have h2 : ∏ j, ‖τ j‖ = 1 := Finset.prod_eq_one (fun j _ => hτ.1 j)
    rw [h2, mul_one, Real.norm_eq_abs] at h1
    exact h1
  have cEN_small : ∀ {P k : ℕ} (η : ℝ), 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ α : Covector (EuclideanSpace ℝ (Fin P)) k, ‖α‖ < δ → euclideanCovectorNorm α < η := by
    intro P k η hη
    have hN : (0 : ℝ) ≤ (Fintype.card (Fin k → Fin P) : ℝ) := Nat.cast_nonneg _
    have hN1 : (0 : ℝ) < (Fintype.card (Fin k → Fin P) : ℝ) + 1 := by linarith
    refine ⟨η / ((Fintype.card (Fin k → Fin P) : ℝ) + 1), div_pos hη hN1, fun α hα => ?_⟩
    have hcEN : euclideanCovectorNorm α ≤ ((Fintype.card (Fin k → Fin P) : ℝ) + 1) * ‖α‖ := by
      unfold euclideanCovectorNorm
      rw [Real.sqrt_le_left (mul_nonneg hN1.le (norm_nonneg α))]
      refine (Finset.sum_le_card_nsmul _ _ (‖α‖ ^ 2) fun I _ => ?_).trans ?_
      · split_ifs with hI
        · have h := abs_apply_orthonormal_le
            ((EuclideanSpace.basisFun (Fin P) ℝ).orthonormal.comp I hI.injective) α
          exact sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
        · exact sq_nonneg _
      · rw [Finset.card_univ, nsmul_eq_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    calc euclideanCovectorNorm α ≤ ((Fintype.card (Fin k → Fin P) : ℝ) + 1) * ‖α‖ := hcEN
      _ < ((Fintype.card (Fin k → Fin P) : ℝ) + 1) *
          (η / ((Fintype.card (Fin k → Fin P) : ℝ) + 1)) := mul_lt_mul_of_pos_left hα hN1
      _ = η := mul_div_cancel₀ η hN1.ne'
  have ext_current : ∀ {P k : ℕ} {U : Set (EuclideanSpace ℝ (Fin P))}
      (cut : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) k →ₗ[ℝ] TestFormOn U k),
      (∀ w x, euclideanCovectorNorm ((cut w : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤
        euclideanCovectorNorm ((w : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) →
      ∀ Z : CurrentOn U k, Z.massOn U < ∞ →
      ∃ Y : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) k, ∀ w, Y w = Z (cut w) := by
    intro P k U cut hcut Z hZ
    refine ⟨⟨Z.toAlgebraicCurrent ∘ₗ cut, fun ws hws => ?_⟩, fun _ => rfl⟩
    obtain ⟨K', -, -, hsupp, -, hder⟩ := hws
    have hB0 : 0 ≤ (Z.massOn U).toReal := ENNReal.toReal_nonneg
    have hB1 : 0 < (Z.massOn U).toReal + 1 := by linarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hη : 0 < ε / ((Z.massOn U).toReal + 1) := div_pos hε hB1
    obtain ⟨δ, hδ, hδη⟩ := cEN_small (P := P) (k := k) _ hη
    obtain ⟨L, hL⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 (hder 0) δ hδ)
    refine ⟨L, fun l hl => ?_⟩
    have hsmall : ∀ x, euclideanCovectorNorm ((cut (ws l) : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤
        ε / ((Z.massOn U).toReal + 1) := by
      intro x
      refine (hcut _ x).trans (hδη _ ?_).le
      by_cases hx : x ∈ K'
      · have h1 := hL l hl x hx
        have h0 : ((0 : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) k) : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) =
            0 := rfl
        rw [h0, iteratedFDeriv_zero, Pi.zero_apply, dist_zero_left,
          norm_iteratedFDeriv_zero] at h1
        exact h1
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp l h)), norm_zero]
        exact hδ
    have hle := DifferentialGeometry.Analysis.GeometricMeasure.Currents.abs_apply_le_of_massOn_le P k U U Z (cut (ws l)) _ _ hB0
      (ENNReal.ofReal_toReal hZ.ne).ge (cut (ws l)).property.2 hsmall
    rw [dist_zero_right, Real.norm_eq_abs]
    calc |(Z.toAlgebraicCurrent ∘ₗ cut) (ws l)| ≤
          (Z.massOn U).toReal * (ε / ((Z.massOn U).toReal + 1)) := hle
      _ < ((Z.massOn U).toReal + 1) * (ε / ((Z.massOn U).toReal + 1)) :=
          mul_lt_mul_of_pos_right (lt_add_one _) hη
      _ = ε := mul_div_cancel₀ ε hB1.ne'
  have good_radius : ∀ (a b : ℝ), a < b → ∀ (g : ℕ → ℝ → ℝ≥0∞) (Λ : ℝ≥0∞)
      (E : Set ℝ) (Q : ℕ → ℝ → Prop), (∀ j, Measurable (g j)) →
      (∀ j, ∫⁻ t in Ioo a b, g j t ≤ Λ) → Λ < ∞ → E.Countable →
      (∀ j, ∀ᵐ t ∂(volume : Measure ℝ), Q j t) → ∃ r ∈ Ioo a b, r ∉ E ∧ (∀ j, Q j r) ∧
      ∃ (C : ℝ≥0∞) (σ : ℕ → ℕ), C < ∞ ∧ StrictMono σ ∧ ∀ j, g (σ j) r ≤ C := by
    intro a b hab g Λ E Q hgm hgint hΛ hE hQ
    set h : ℝ → ℝ≥0∞ := fun t => liminf (fun j => g j t) atTop with hh
    have hhm : Measurable h := Measurable.liminf hgm
    have hfatou : ∫⁻ t in Ioo a b, h t ≤ Λ := by
      calc ∫⁻ t in Ioo a b, h t ≤ liminf (fun j => ∫⁻ t in Ioo a b, g j t) atTop :=
            lintegral_liminf_le hgm
        _ ≤ Λ := liminf_le_of_le (by isBoundedDefault) fun c hc => by
            obtain ⟨j, hj⟩ := hc.exists
            exact hj.trans (hgint j)
    have hfin : ∀ᵐ t ∂(volume.restrict (Ioo a b)), h t < ∞ :=
      ae_lt_top hhm (ne_of_lt (lt_of_le_of_lt hfatou hΛ))
    have hEnull : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ E := hE.ae_notMem _
    have hQall : ∀ᵐ t ∂(volume : Measure ℝ), ∀ j, Q j t := ae_all_iff.2 hQ
    have hall : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
        t ∈ Ioo a b ∧ t ∉ E ∧ (∀ j, Q j t) ∧ h t < ∞ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hEnull,
        ae_restrict_of_ae hQall, hfin] with t h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    have hne : (volume.restrict (Ioo a b)) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
      simpa using hab
    have : (ae (volume.restrict (Ioo a b))).NeBot := ae_neBot.2 hne
    obtain ⟨r, hr1, hr2, hr3, hr4⟩ := hall.exists
    refine ⟨r, hr1, hr2, hr3, h r + 1, ?_⟩
    have hlt : liminf (fun j => g j r) atTop < h r + 1 :=
      ENNReal.lt_add_right hr4.ne one_ne_zero
    have hfreq : ∃ᶠ j in atTop, g j r < h r + 1 :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    obtain ⟨σ, hσ, hσP⟩ := extraction_of_frequently_atTop hfreq
    exact ⟨σ, ENNReal.add_lt_top.2 ⟨hr4, ENNReal.one_lt_top⟩, hσ, fun j => (hσP j).le⟩
  have covector_finiteDimensional : ∀ (P k : ℕ), FiniteDimensional ℝ (Covector (EuclideanSpace ℝ (Fin P)) k) := by
    intro P k
    let Φ : Covector (EuclideanSpace ℝ (Fin P)) k →ₗ[ℝ] ((Fin k → Fin P) → ℝ) :=
      { toFun := fun α J => α (fun i => EuclideanSpace.single (J i) (1 : ℝ))
        map_add' := by intro α β; ext J; simp
        map_smul' := by intro c α; ext J; simp }
    refine FiniteDimensional.of_injective Φ ?_
    intro α β h
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply Module.Basis.ext_alternating (EuclideanSpace.basisFun (Fin P) ℝ).toBasis
    intro v _
    have := congrFun h v
    simpa [Φ] using this
  have wedge_inner_apply_orthonormal : ∀ {P k : ℕ} {τ : Fin k → EuclideanSpace ℝ (Fin P)}, Orthonormal ℝ τ →
      wedgeCovectors k (fun i => (innerSL ℝ (τ i) : EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ)) τ = 1 := by
    intro P k τ hτ
    rw [wedgeCovectors_apply_det]
    have hM : (Matrix.of fun i j => (innerSL ℝ (τ i) : EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ) (τ j)) = 1 := by
      ext i j
      rw [Matrix.of_apply, innerSL_apply_apply, Matrix.one_apply]
      exact orthonormal_iff_ite.1 hτ i j
    rw [hM, Matrix.det_one]
  have tau_carrier_null : ∀ (P k : ℕ) (U O M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ)
      (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k), IsOpen O → O ⊆ U → IsRectifiableTriple U k M θ ξ →
      (∀ ω : TestFormOn U k, tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ O →
        rectifiableCurrentIntegral k M θ ξ (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) = 0) →
      (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) (M ∩ O) = 0 := by
    intro P k U O M θ ξ hO hOU hT hvan
    have : FiniteDimensional ℝ (Covector (EuclideanSpace ℝ (Fin P)) k) := covector_finiteDimensional P k
    let b := Module.finBasis ℝ (Covector (EuclideanSpace ℝ (Fin P)) k)
    have hbound : ∀ i, ∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M),
        |ξ x (b i)| ≤ ‖b i‖ := by
      intro i
      filter_upwards [hT.orients] with x hx
      obtain ⟨τ, hτ, -, hξ⟩ := hx
      have key := abs_apply_orthonormal_le hτ (b i)
      rcases hξ with h | h
      · rw [h, simpleNVector_apply]; exact key
      · rw [h, neg_apply, simpleNVector_apply, abs_neg]; exact key
    have hne : ∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), ξ x ≠ 0 := by
      filter_upwards [hT.orients] with x hx
      obtain ⟨τ, hτ, -, hξ⟩ := hx
      intro h0
      have h1 := wedge_inner_apply_orthonormal hτ
      set α := wedgeCovectors k (fun i => (innerSL ℝ (τ i) : EuclideanSpace ℝ (Fin P) →L[ℝ] ℝ)) with hα
      rcases hξ with h | h
      · have h2 : ξ x α = simpleNVector τ α := by rw [h]
        rw [h0, simpleNVector_apply, h1] at h2
        simp at h2
      · have h2 : ξ x α = (-simpleNVector τ) α := by rw [h]
        rw [h0, neg_apply, simpleNVector_apply, h1] at h2
        simp at h2
    have hzero : ∀ i, ∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M),
        x ∈ O → θ x * ξ x (b i) = 0 := by
      intro i
      refine hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (f := fun x => θ x * ξ x (b i)) ?_ ?_
      · rw [locallyIntegrableOn_iff hO.isLocallyClosed]
        intro K hKO hK
        have hθK : Integrable θ (((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M).restrict K) := by
          rw [Measure.restrict_restrict hK.measurableSet, inter_comm]
          exact hT.integrableOn K hK (hKO.trans hOU)
        have hc : Continuous (fun L : NVector (EuclideanSpace ℝ (Fin P)) k => L (b i)) :=
          (ContinuousLinearMap.apply ℝ ℝ (b i)).continuous
        change Integrable _ _
        refine Integrable.mono' (hθK.norm.mul_const ‖b i‖) ?_ ?_
        · exact hθK.aestronglyMeasurable.mul
            (hc.comp_aestronglyMeasurable hT.aestronglyMeasurable.restrict)
        · filter_upwards [ae_restrict_of_ae (hbound i)] with x hx
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
      · intro g hg hgc hgO
        let ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k := fun x => g x • b i
        have hsupp : Function.support ω ⊆ Function.support g := by
          intro x hx
          rw [Function.mem_support] at hx ⊢
          intro hgx
          apply hx
          simp [ω, hgx]
        have hωO : tsupport ω ⊆ O := (closure_mono hsupp).trans hgO
        have hωmem : ω ∈ TestFormOn U k := by
          change (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω ∧ HasCompactSupport ω) ∧ tsupport ω ⊆ U
          exact ⟨⟨hg.smul contDiff_const, hgc.mono hsupp⟩, hωO.trans hOU⟩
        have h := hvan ⟨ω, hωmem⟩ hωO
        have heq : (fun x => g x • (θ x * ξ x (b i))) = fun x => θ x * ξ x (ω x) := by
          funext x
          simp only [ω, map_smul, smul_eq_mul]
          ring
        calc ∫ x, g x • (θ x * ξ x (b i)) ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M)
            = ∫ x, θ x * ξ x (ω x) ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) := by rw [heq]
          _ = 0 := h
    have hmem : ∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), x ∈ M :=
      ae_restrict_mem₀ hT.nullMeasurableSet
    have hnot : ∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), x ∉ O := by
      have hall := ae_all_iff.2 hzero
      filter_upwards [hall, hne, hmem] with x hx hxne hxM hxO
      apply hxne
      have hθ : 0 < θ x := hT.pos x hxM
      have hvan' : ∀ i, ξ x (b i) = 0 := fun i => by
        rcases mul_eq_zero.1 (hx i hxO) with h | h
        · exact absurd h hθ.ne'
        · exact h
      have hlin : (ξ x : Covector (EuclideanSpace ℝ (Fin P)) k →ₗ[ℝ] ℝ) = 0 :=
        b.ext (fun i => by simpa using hvan' i)
      ext α
      simpa using LinearMap.congr_fun hlin α
    have h0 : ((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) O = 0 :=
      measure_eq_zero_iff_ae_notMem.2 hnot
    rw [Measure.restrict_apply hO.measurableSet] at h0
    rwa [inter_comm]
  have exists_cutoff : ∀ {P : ℕ} {U K : Set (EuclideanSpace ℝ (Fin P))}, IsOpen U → IsCompact K → K ⊆ U →
      ∃ χ : EuclideanSpace ℝ (Fin P) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ U ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
        ∃ N : Set (EuclideanSpace ℝ (Fin P)), IsOpen N ∧ K ⊆ N ∧ ∀ x ∈ N, χ x = 1 := by
    intro P U K hU hK hKU
    obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
    obtain ⟨f, hf, hrange, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
      (isOpen_thickening (δ := δ) (E := K)) (isClosed_cthickening (δ := δ / 2) (E := K))
      (cthickening_subset_thickening' hδ (half_lt_self hδ) K)
    have htsupp : tsupport f ⊆ cthickening δ K := by
      rw [tsupport, hsupp]
      exact closure_thickening_subset_cthickening δ K
    refine ⟨f, hf, ?_, htsupp.trans hδU, fun x => hrange (mem_range_self x),
      thickening (δ / 2) K, isOpen_thickening, self_subset_thickening (half_pos hδ) K,
      fun x hx => (hone x).1 (thickening_subset_cthickening _ _ hx)⟩
    exact hK.cthickening.of_isClosed_subset (isClosed_tsupport f) htsupp
  have euclideanCovectorNorm_smul_le : ∀ {P n : ℕ} {t : ℝ}, (0 ≤ t ∧ t ≤ 1) →
      ∀ (α : Covector (EuclideanSpace ℝ (Fin P)) n), euclideanCovectorNorm (t • α) ≤ euclideanCovectorNorm α := by
    intro P n t ht α
    unfold euclideanCovectorNorm
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro I _
    split_ifs
    · rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_pow]
      have h1 : t ^ 2 ≤ 1 := by nlinarith
      have h2 : 0 ≤ (α (fun i ↦ EuclideanSpace.basisFun (Fin P) ℝ (I i))) ^ 2 := sq_nonneg _
      nlinarith
    · exact le_refl _
  have cut_mem : ∀ {P j : ℕ} {U : Set (EuclideanSpace ℝ (Fin P))} (χ : EuclideanSpace ℝ (Fin P) → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ → tsupport χ ⊆ U →
      ∀ (w : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) j),
      (fun x => χ x • (w : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) x) ∈ TestFormOn U j := by
    intro P j U χ hχ hχU w
    have hw : IsTestForm (w : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) ∧
        tsupport (w : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) ⊆ univ := w.property
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact hχ.smul hw.1.1
    · refine hw.1.2.mono ?_
      intro x hx
      by_contra h
      apply hx
      simp only
      rw [Function.notMem_support.1 h, smul_zero]
    · exact (tsupport_smul_subset_left _ _).trans hχU
  have extension_im : ∀ (P k : ℕ) (U K : Set (EuclideanSpace ℝ (Fin P))) (χ : EuclideanSpace ℝ (Fin P) → ℝ), IsOpen U →
      IsCompact K → K ⊆ U → (∀ x ∈ K, χ x = 1) → ∀ (Z : CurrentOn U k)
      (Y : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) k)
      (cut : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) k → TestFormOn U k),
      (∀ w x, (cut w : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x =
        χ x • (w : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) →
      IsIntegerMultiplicity Z →
      (∀ ω : TestFormOn U k, tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ U \ K → Z ω = 0) →
      (∀ w, Y w = Z (cut w)) → IsIntegerMultiplicity Y := by
    intro P k U K χ hU hK hKU hχK Z Y cut hcut hZ hvan hYZ
    obtain ⟨M, θ, ξ, hT, hθ, hZτ⟩ := hZ
    have hnull : (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) (M \ K) = 0 := by
      refine measure_mono_null ?_ (tau_carrier_null P k U (U \ K) M θ ξ
        (hU.sdiff hK.isClosed) sdiff_subset hT fun ω hω => (hZτ ω).symm.trans (hvan ω hω))
      intro x hx
      exact ⟨hx.1, hT.subset hx.1, hx.2⟩
    have hsub : M ∩ K ⊆ M := inter_subset_left
    have hMK : NullMeasurableSet (M ∩ K) (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) :=
      hT.nullMeasurableSet.inter hK.isClosed.measurableSet.nullMeasurableSet
    have hsd : (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) (symmDiff M (M ∩ K) ∩ univ) = 0 := by
      refine measure_mono_null (fun x hx => ?_) hnull
      rcases mem_symmDiff.1 hx.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, fun h3 => h2 ⟨h1, h3⟩⟩
      · exact absurd h1.1 h2
    refine ⟨M ∩ K, θ, ξ, ⟨subset_univ _, hMK, hT.countablyRectifiable.mono hsub,
      fun x hx => hT.pos x hx.1, fun K' _ _ => (hT.integrableOn K hK hKU).mono_set
        inter_subset_left,
      hT.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl), ?_⟩,
      fun x hx => hθ x hx.1, fun w => ?_⟩
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hT.orients] with x hx
      obtain ⟨τ, hτ, htan, hξ⟩ := hx
      exact ⟨τ, hτ, DifferentialGeometry.Analysis.GeometricMeasure.Currents.hasWeightedApproximateTangentSpaceAt_congr_on_open P k M (M ∩ K) θ θ x univ isOpen_univ
        (mem_univ x) hsd (Eventually.of_forall fun _ => rfl) rfl _ htan, hξ⟩
    · rw [hYZ, hZτ]
      unfold rectifiableCurrentIntegral
      have hae : M =ᵐ[(μHE[k] : Measure (EuclideanSpace ℝ (Fin P)))] (M ∩ K) := by
        refine ae_eq_set.2 ⟨?_, ?_⟩
        · rw [sdiff_self_inter]; exact hnull
        · rw [sdiff_eq_empty.2 hsub]; exact measure_empty
      rw [setIntegral_congr_set hae]
      refine setIntegral_congr_fun₀ hMK ?_
      intro x hx
      change θ x * ξ x ((cut w : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) =
        θ x * ξ x ((w : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)
      rw [hcut, hχK x hx.2, one_smul]
  have restrict_domain_im : ∀ (P k : ℕ) (U V : Set (EuclideanSpace ℝ (Fin P))) (hVU : V ⊆ U), IsOpen V →
      ∀ (Y : CurrentOn U k) (X : CurrentOn V k), IsIntegerMultiplicity Y →
      (∀ ω : TestFormOn V k, X ω = Y (testFormInclusion hVU k ω)) →
      IsIntegerMultiplicity X := by
    intro P k U V hVU hV Y X hY hXY
    obtain ⟨M, θ, ξ, hT, hθint, hYω⟩ := hY
    have hMV : NullMeasurableSet (M ∩ V) (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) :=
      hT.nullMeasurableSet.inter hV.measurableSet.nullMeasurableSet
    refine ⟨M ∩ V, θ, ξ, ?_, fun x hx => hθint x hx.1, ?_⟩
    · refine
        { subset := fun x hx => hx.2
          nullMeasurableSet := hMV
          countablyRectifiable := hT.countablyRectifiable.mono inter_subset_left
          pos := fun x hx => hT.pos x hx.1
          integrableOn := fun K hK hKV =>
            (hT.integrableOn K hK (hKV.trans hVU)).mono_set
              (fun x hx => ⟨hx.1.1, hx.2⟩)
          aestronglyMeasurable :=
            hT.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
          orients := ?_ }
      have hsdV : (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) (symmDiff M (M ∩ V) ∩ V) = 0 := by
        refine measure_mono_null (fun y hy => ?_) measure_empty
        rcases mem_symmDiff.1 hy.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2 ⟨h1, hy.2⟩
        · exact h2 h1.1
      have h1 := ae_restrict_of_ae_restrict_of_subset (inter_subset_left : M ∩ V ⊆ M) hT.orients
      have h2 := ae_restrict_mem₀ hMV
      filter_upwards [h1, h2] with x hx hxMV
      obtain ⟨τ, hτ, htan, hξ⟩ := hx
      exact ⟨τ, hτ, DifferentialGeometry.Analysis.GeometricMeasure.Currents.hasWeightedApproximateTangentSpaceAt_congr_on_open P k M (M ∩ V) θ θ x V hV hxMV.2 hsdV
        (Eventually.of_forall fun _ => rfl) rfl _ htan, hξ⟩
    · intro ω
      rw [hXY ω, hYω]
      have hsupp : ∀ x, x ∉ V → θ x * ξ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) = 0 := by
        intro x hx
        have h0 : (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hx (ω.property.2 h))
        rw [h0, map_zero, mul_zero]
      change ∫ x in M, θ x * ξ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)
          ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) =
        ∫ x in M ∩ V, θ x * ξ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)
          ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P)))
      rw [inter_comm M V, ← Measure.restrict_restrict hV.measurableSet,
        setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  have hSlice := slicing_theorem
  intro P m hCpt U hU Tj T hTj hbd hconv
  have hR2 := DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_isMassMeasure_and_isRestriction
  have hIMb := DifferentialGeometry.Analysis.GeometricMeasure.Integrality.isIntegerMultiplicity_of_isRestriction
  have hIMc := isIntegerMultiplicity_int_linear_comb
  have hTjfin : ∀ j, ∀ W, IsCompactlyContainedOpen W U →
      (Tj j).massOn W < ∞ ∧ (Tj j).boundary.massOn W < ∞ := by
    intro j W hW
    have hlt := lt_of_le_of_lt
      (le_iSup (fun j => (Tj j).massOn W + (Tj j).boundary.massOn W) j) (hbd W hW)
    exact ⟨lt_of_le_of_lt le_self_add hlt, lt_of_le_of_lt le_add_self hlt⟩
  have hTfin : ∀ W, IsCompactlyContainedOpen W U → T.massOn W < ∞ := by
    intro W hW
    refine lt_of_le_of_lt (hconv.massOn_le_liminf W) (lt_of_le_of_lt ?_ (hbd W hW))
    exact (Filter.liminf_le_limsup (u := fun j => (Tj j).massOn W) (f := atTop)).trans
      (limsup_le_iSup.trans (iSup_mono fun j => le_self_add))
  apply DifferentialGeometry.Analysis.GeometricMeasure.Currents.CurrentOn.isIntegerMultiplicity_of_local P (m + 1) U hU T
  intro ξ₀ hξ₀
  obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.mp hU ξ₀ hξ₀
  obtain ⟨r₀, hr₀pos, hr₀ε⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ 2 * r₀ < ε :=
    ⟨ε / 3, by positivity, by linarith⟩
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : EuclideanSpace ℝ (Fin P) → ℝ, ∀ x, d₀ x = dist x ξ₀ :=
    ⟨fun x => dist x ξ₀, fun _ => rfl⟩
  have h2r₀ : (2 * r₀) ≠ 0 := by positivity
  have hcW₀U : closedBall ξ₀ (2 * r₀) ⊆ U := (closedBall_subset_ball hr₀ε).trans hballU
  have hW₀U : ball ξ₀ (2 * r₀) ⊆ U := ball_subset_closedBall.trans hcW₀U
  have hW₀cc : IsCompactlyContainedOpen (ball ξ₀ (2 * r₀)) U := by
    refine ⟨isOpen_ball, ?_, ?_⟩
    · rw [closure_ball _ h2r₀]; exact isCompact_closedBall _ _
    · rw [closure_ball _ h2r₀]; exact hcW₀U
  obtain ⟨Λ₀, hΛ₀⟩ : ∃ Λ₀ : ℝ≥0∞, Λ₀ = ⨆ j, ((Tj j).massOn (ball ξ₀ (2 * r₀)) +
      (Tj j).boundary.massOn (ball ξ₀ (2 * r₀))) := ⟨_, rfl⟩
  have hΛ₀fin : Λ₀ < ∞ := by rw [hΛ₀]; exact hbd _ hW₀cc
  have hΛ₀le : ∀ j, (Tj j).massOn (ball ξ₀ (2 * r₀)) +
      (Tj j).boundary.massOn (ball ξ₀ (2 * r₀)) ≤ Λ₀ := fun j => by
    rw [hΛ₀]
    exact le_iSup (fun j => (Tj j).massOn (ball ξ₀ (2 * r₀)) +
      (Tj j).boundary.massOn (ball ξ₀ (2 * r₀))) j
  have hd₀lip : LipschitzWith 1 d₀ := by
    rw [show d₀ = fun x => dist x ξ₀ from funext hd₀]
    exact LipschitzWith.dist_left ξ₀
  have hd₀cont : Continuous d₀ := hd₀lip.continuous
  have hfderiv : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin P))), x ∈ U → ‖fderiv ℝ d₀ x‖₊ ≤ (1 : ℝ≥0) :=
    Eventually.of_forall fun x _ => by
      have := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hd₀lip
      rw [← NNReal.coe_le_coe]; simpa using this
  choose S hSslice hSsupp hSim hSmass using
    fun j => hSlice P m U hU (Tj j) (hTjfin j) d₀ 1 hd₀lip.lipschitzOnWith
  choose μ hμmass hμex hμid using
    fun j => hR2 P (m + 1) U hU (Tj j) (fun W hW => (hTjfin j W hW).1)
  choose μ' hμ'mass hμ'ex hμ'id using
    fun j => hR2 P m U hU (Tj j).boundary (fun W hW => (hTjfin j W hW).2)
  have hmeasLt : ∀ s : ℝ, MeasurableSet {x | x ∈ U ∧ d₀ x < s} := fun s =>
    hU.measurableSet.inter (measurableSet_lt hd₀cont.measurable measurable_const)
  have hg : ∀ j, ∃ g : ℝ → ℝ≥0∞, Measurable g ∧
      (∀ t ∈ Ioo (r₀ / 2) r₀, (S j t).massOn U ≤ g t) ∧
      ∫⁻ t in Ioo (r₀ / 2) r₀, g t ≤ Λ₀ := by
    intro j
    have hmeasA : MeasurableSet {x | x ∈ U ∧ r₀ / 2 < d₀ x ∧ d₀ x < r₀} :=
      hU.measurableSet.inter ((measurableSet_lt measurable_const hd₀cont.measurable).inter
        (measurableSet_lt hd₀cont.measurable measurable_const))
    obtain ⟨R, hR⟩ := hμex j _ hmeasA
    obtain ⟨g, hgm, hgle, hgint⟩ :=
      hSmass j U hU subset_rfl 1 hfderiv (r₀ / 2) r₀ (half_lt_self hr₀pos) R hR
    refine ⟨g, hgm, hgle, hgint.trans ?_⟩
    rw [hμid j _ R hR U hU subset_rfl, ENNReal.coe_one, one_mul]
    calc μ j (U ∩ {x | x ∈ U ∧ r₀ / 2 < d₀ x ∧ d₀ x < r₀})
        ≤ μ j (ball ξ₀ (2 * r₀)) := by
          refine measure_mono fun x hx => ?_
          have h1 : d₀ x < r₀ := hx.2.2.2
          rw [hd₀] at h1
          exact h1.trans (lt_two_mul_self hr₀pos)
      _ = (Tj j).massOn (ball ξ₀ (2 * r₀)) := (hμmass j).2 _ hW₀cc
      _ ≤ Λ₀ := le_self_add.trans (hΛ₀le j)
  choose g hgm hgle hgint using hg
  have hsupW₀ : (⨆ j, (Tj j).massOn (ball ξ₀ (2 * r₀))) < ∞ :=
    lt_of_le_of_lt (iSup_le fun j => le_self_add.trans (hΛ₀le j)) hΛ₀fin
  obtain ⟨ψ, E, hψ, hEc, hRWLprop⟩ :=
    DifferentialGeometry.Analysis.GeometricMeasure.Currents.restriction_weak_limit P (m + 1) U hU Tj T (ball ξ₀ (2 * r₀)) d₀ hconv
      isOpen_ball hW₀U hsupW₀ hd₀cont.continuousOn
  obtain ⟨r, hrI, hrE, hrIM, C, σ, hCfin, hσ, hgC⟩ :=
    good_radius (r₀ / 2) r₀ (half_lt_self hr₀pos) (fun j => g (ψ j)) Λ₀ E
      (fun j t => IsIntegerMultiplicity (S (ψ j) t)) (fun j => hgm (ψ j))
      (fun j => hgint (ψ j)) hΛ₀fin hEc (fun j => hSim (ψ j) (hTj (ψ j)).1)
  choose R' B' hR' hB' hSAB using fun j => hSslice (ψ j) r
  obtain ⟨μT, hμTmass, hμTex, hμTid⟩ := hR2 P (m + 1) U hU T hTfin
  obtain ⟨A, hA⟩ := hμTex {x | x ∈ U ∧ d₀ x < r} (hmeasLt r)
  have hK₀c : IsCompact (closedBall ξ₀ r) := isCompact_closedBall ξ₀ r
  have hK₀W₀ : closedBall ξ₀ r ⊆ ball ξ₀ (2 * r₀) :=
    closedBall_subset_ball (hrI.2.trans (lt_two_mul_self hr₀pos))
  have hK₀U : closedBall ξ₀ r ⊆ U := hK₀W₀.trans hW₀U
  have hBrK₀ : {x | x ∈ U ∧ d₀ x < r} ⊆ closedBall ξ₀ r := fun x hx => by
    have h1 : d₀ x < r := hx.2
    rw [hd₀] at h1
    exact h1.le
  have hlevel : {x | x ∈ U ∧ d₀ x ≤ r} ⊆ closedBall ξ₀ r := fun x hx => by
    have h1 : d₀ x ≤ r := hx.2
    rw [hd₀] at h1
    exact h1
  have hR'conv : WeaklyConvergesOn R' A :=
    (hRWLprop r hrE R' A hR' hA).2 _ hK₀c hK₀W₀ hlevel
  have hAjim : ∀ j, IsIntegerMultiplicity (R' (σ j)) := fun j =>
    hIMb P (m + 1) U hU _ _ _ (hTj (ψ (σ j))).1 (hR' (σ j))
  have hBjim : ∀ j, IsIntegerMultiplicity (B' (σ j)) := fun j =>
    hIMb P m U hU _ _ _ (hTj (ψ (σ j))).2 (hB' (σ j))
  have hAjbim : ∀ j, IsIntegerMultiplicity (R' (σ j)).boundary := fun j =>
    hIMc P m U hU (S (ψ (σ j)) r) (B' (σ j)) (R' (σ j)).boundary 1 1 (hrIM (σ j)) (hBjim j)
      (fun ω => by rw [hSAB (σ j) ω, Int.cast_one, one_mul, one_mul, sub_add_cancel])
  have hball_sub : U ∩ {x | x ∈ U ∧ d₀ x < r} ⊆ ball ξ₀ (2 * r₀) := fun x hx =>
    hK₀W₀ (hBrK₀ hx.2)
  have hAjmass : ∀ j, (R' (σ j)).mass ≤ Λ₀ := fun j => by
    calc (R' (σ j)).mass = μ (ψ (σ j)) (U ∩ {x | x ∈ U ∧ d₀ x < r}) :=
          hμid (ψ (σ j)) _ _ (hR' (σ j)) U hU subset_rfl
      _ ≤ μ (ψ (σ j)) (ball ξ₀ (2 * r₀)) := measure_mono hball_sub
      _ = (Tj (ψ (σ j))).massOn (ball ξ₀ (2 * r₀)) := (hμmass (ψ (σ j))).2 _ hW₀cc
      _ ≤ Λ₀ := le_self_add.trans (hΛ₀le _)
  have hBjmass : ∀ j, (B' (σ j)).mass ≤ Λ₀ := fun j => by
    calc (B' (σ j)).mass = μ' (ψ (σ j)) (U ∩ {x | x ∈ U ∧ d₀ x < r}) :=
          hμ'id (ψ (σ j)) _ _ (hB' (σ j)) U hU subset_rfl
      _ ≤ μ' (ψ (σ j)) (ball ξ₀ (2 * r₀)) := measure_mono hball_sub
      _ = (Tj (ψ (σ j))).boundary.massOn (ball ξ₀ (2 * r₀)) := (hμ'mass (ψ (σ j))).2 _ hW₀cc
      _ ≤ Λ₀ := le_add_self.trans (hΛ₀le _)
  have hAjbmass : ∀ j, (R' (σ j)).boundary.mass ≤ C + Λ₀ := fun j => by
    refine sSup_le ?_
    rintro _ ⟨ω, hω, rfl⟩
    have heq : (R' (σ j)).boundary ω = S (ψ (σ j)) r ω + B' (σ j) ω := by
      rw [hSAB (σ j) ω, sub_add_cancel]
    change ENNReal.ofReal ((R' (σ j)).boundary ω) ≤ C + Λ₀
    rw [heq]
    exact (ENNReal.ofReal_add_le).trans (add_le_add
      (((S (ψ (σ j)) r).le_massOn hω).trans ((hgle (ψ (σ j)) r hrI).trans (hgC j)))
      (((B' (σ j)).le_massOn hω).trans (hBjmass j)))
  have hAmass : A.massOn U < ∞ := by
    calc A.massOn U = μT (U ∩ {x | x ∈ U ∧ d₀ x < r}) := hμTid _ _ hA U hU subset_rfl
      _ ≤ μT (ball ξ₀ (2 * r₀)) := measure_mono hball_sub
      _ = T.massOn (ball ξ₀ (2 * r₀)) := hμTmass.2 _ hW₀cc
      _ < ∞ := hTfin _ hW₀cc
  obtain ⟨χ, hχ, -, hχU, hχ01, N, hN, hK₀N, hχN⟩ := exists_cutoff hU hK₀c hK₀U
  obtain ⟨cutMul, hcoe⟩ : ∃ cutMul : ∀ j : ℕ,
      TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) j →ₗ[ℝ] TestFormOn U j,
      ∀ (j : ℕ) (w : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) j),
        ((cutMul j w : TestFormOn U j) : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) =
          fun x => χ x • (w : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) x :=
    ⟨fun j =>
      { toFun := fun w => ⟨fun x => χ x • (w : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) x,
          cut_mem χ hχ hχU w⟩
        map_add' := fun w η => Subtype.ext (funext fun x => smul_add (χ x) _ _)
        map_smul' := fun c w => Subtype.ext (funext fun x => smul_comm (χ x) c _) },
      fun _ _ => rfl⟩
  have hcutle : ∀ (j : ℕ) (w : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) j) (x : EuclideanSpace ℝ (Fin P)),
      euclideanCovectorNorm ((cutMul j w : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) x) ≤
        euclideanCovectorNorm ((w : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) x) := fun j w x => by
    rw [hcoe]; exact euclideanCovectorNorm_smul_le (hχ01 x) _
  have hcutAd : ∀ {j : ℕ} {W : Set (EuclideanSpace ℝ (Fin P))} (w : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) j),
      w ∈ massAdmissibleOn univ j W → cutMul j w ∈ massAdmissibleOn U j U := fun w hw =>
    ⟨(cutMul _ w).property.2, fun x => (hcutle _ w x).trans (hw.2 x)⟩
  have hK₀1 : ∀ x ∈ closedBall ξ₀ r, χ x = 1 := fun x hx => hχN x (hK₀N hx)
  have hcutd : ∀ (w : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) m) (x : EuclideanSpace ℝ (Fin P)), x ∈ N →
      ((cutMul (m + 1) (extDerivTestOn univ m w) : TestFormOn U (m + 1)) :
        EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x =
      ((extDerivTestOn U m (cutMul m w) : TestFormOn U (m + 1)) :
        EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x := by
    intro w x hx
    have hev : (fun y => χ y • (w : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) y) =ᶠ[𝓝 x]
        (w : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) := by
      filter_upwards [hN.mem_nhds hx] with y hy
      rw [hχN y hy, one_smul]
    rw [hcoe]
    change χ x • extDeriv (w : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x =
      extDeriv ((cutMul m w : TestFormOn U m) : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x
    rw [hcoe, hev.extDeriv_eq, hχN x hx, one_smul]
  choose Xj hXj using fun j => ext_current (cutMul (m + 1)) (hcutle (m + 1)) (R' (σ j))
    ((hAjmass j).trans_lt hΛ₀fin)
  obtain ⟨Ã, hÃ⟩ := ext_current (cutMul (m + 1)) (hcutle (m + 1)) A hAmass
  have hXjb : ∀ j (w : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) m),
      (Xj j).boundary w = (R' (σ j)).boundary (cutMul m w) := fun j w => by
    rw [CurrentOn.boundary_apply, hXj, CurrentOn.boundary_apply]
    exact restr_congr (hR' (σ j)) _ _ fun x hx => hcutd w x (hK₀N (hBrK₀ hx))
  have hAjvan : ∀ j (ω : TestFormOn U (m + 1)),
      tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) ⊆ U \ closedBall ξ₀ r →
      R' (σ j) ω = 0 := fun j ω hω =>
    (restr_congr (hR' (σ j)) ω 0 fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => (hω h).2 (hBrK₀ hx)).trans (map_zero _)
  have hAjbvan : ∀ j (ω : TestFormOn U m),
      tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) ⊆ U \ closedBall ξ₀ r →
      (R' (σ j)).boundary ω = 0 := fun j ω hω => by
    rw [CurrentOn.boundary_apply]
    exact (restr_congr (hR' (σ j)) _ 0 fun x hx => image_eq_zero_of_notMem_tsupport fun h =>
      (hω (tsupport_extDeriv_subset _ h)).2 (hBrK₀ hx)).trans (map_zero _)
  have hsuppK₀ : ∀ Y : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
      (∀ w : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
        (∀ x ∈ closedBall ξ₀ r, (w : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x = 0) → Y w = 0) →
      Y.support ⊆ closedBall ξ₀ r := by
    intro Y hY x hx
    by_contra hxK
    obtain ⟨ε', hε', hball'⟩ := Metric.isOpen_iff.1 isClosed_closedBall.isOpen_compl x hxK
    apply hx.2
    refine Set.mem_sUnion.2 ⟨ball x (ε' / 2), ⟨⟨isOpen_ball, ?_, subset_univ _⟩, fun w hw => ?_⟩,
      mem_ball_self (half_pos hε')⟩
    · rw [closure_ball x (half_pos hε').ne']
      exact isCompact_closedBall x _
    · refine hY w fun y hy => image_eq_zero_of_notMem_tsupport fun h => ?_
      exact hball' (ball_subset_ball (half_le_self hε'.le) (hw h)) hy
  have hXsupp : ∀ j, (Xj j).support ⊆ closedBall ξ₀ r := fun j =>
    hsuppK₀ (Xj j) fun w hw => (hXj j w).trans ((restr_congr (hR' (σ j)) _ 0 fun x hx => by
      rw [hcoe]
      change χ x • (w : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x = 0
      rw [hw x (hBrK₀ hx), smul_zero]).trans (map_zero _))
  have hXmass : ∀ j, (Xj j).mass ≤ Λ₀ := fun j => by
    refine (sSup_le ?_).trans (hAjmass j)
    rintro _ ⟨w, hw, rfl⟩
    change ENNReal.ofReal (Xj j w) ≤ (R' (σ j)).massOn U
    rw [hXj]
    exact (R' (σ j)).le_massOn (hcutAd w hw)
  have hXbmass : ∀ j, (Xj j).boundary.mass ≤ C + Λ₀ := fun j => by
    refine (sSup_le ?_).trans (hAjbmass j)
    rintro _ ⟨w, hw, rfl⟩
    change ENNReal.ofReal ((Xj j).boundary w) ≤ (R' (σ j)).boundary.massOn U
    rw [hXjb]
    exact (R' (σ j)).boundary.le_massOn (hcutAd w hw)
  have hXint : ∀ j, IsIntegral (Xj j) := fun j =>
    ⟨extension_im P (m + 1) U _ χ hU hK₀c hK₀U hK₀1 (R' (σ j)) (Xj j) (cutMul (m + 1))
        (fun w x => congrFun (hcoe _ w) x) (hAjim j) (hAjvan j) (hXj j),
      extension_im P m U _ χ hU hK₀c hK₀U hK₀1 (R' (σ j)).boundary (Xj j).boundary (cutMul m)
        (fun w x => congrFun (hcoe _ w) x) (hAjbim j) (hAjbvan j) (hXjb j)⟩
  have hXbd : (⨆ j, ((Xj j).mass + (Xj j).boundary.mass)) < ∞ :=
    lt_of_le_of_lt (iSup_le fun j => add_le_add (hXmass j) (hXbmass j))
      (ENNReal.add_lt_top.2 ⟨hΛ₀fin, ENNReal.add_lt_top.2 ⟨hCfin, hΛ₀fin⟩⟩)
  have hXconv : WeaklyConvergesOn Xj Ã := fun w => by
    rw [hÃ]
    exact ((hR'conv (cutMul (m + 1) w)).comp hσ.tendsto_atTop).congr fun j => (hXj j w).symm
  have hÃim : IsIntegerMultiplicity Ã :=
    hCpt (closedBall ξ₀ r) hK₀c Xj Ã hXint hXsupp hXbd hXconv
  have hAim : IsIntegerMultiplicity A :=
    restrict_domain_im P (m + 1) univ U (subset_univ U) hU Ã A hÃim fun ω => by
      rw [hÃ]
      refine restr_congr hA _ _ fun x hx => ?_
      rw [hcoe]
      change _ = χ x • (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x
      rw [hK₀1 x (hBrK₀ hx), one_smul]
  refine ⟨ball ξ₀ r, isOpen_ball, mem_ball_self ((half_pos hr₀pos).trans hrI.1),
    ball_subset_closedBall.trans hK₀U, A, hAim, fun ω hω => ?_⟩
  obtain ⟨-, μ₁, v₁, hrep, hAω⟩ := hA
  rw [hAω, (hrep ω).2]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  have hxω : x ∉ tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) := fun hxt =>
    hx ⟨hK₀U (ball_subset_closedBall (hω hxt)), (hd₀ x).trans_lt (hω hxt)⟩
  rw [image_eq_zero_of_notMem_tsupport hxω, map_zero]

private theorem positive_density_filling
    (P m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin P)))
    (S : EuclideanSpace ℝ (Fin P) → ℝ → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) m)
    (AB : EuclideanSpace ℝ (Fin P) → ℝ → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1))
    (F : EuclideanSpace ℝ (Fin P) → ℝ → ℝ)
    (hFdef : ∀ (x : EuclideanSpace ℝ (Fin P)) (r : ℝ), F x r = (μ (ball x r)).toReal ^ (((m + 1 : ℕ) : ℝ)⁻¹))
    (hSsupp : ∀ (x : EuclideanSpace ℝ (Fin P)) (r : ℝ), (S x r).support ⊆ sphere x r)
    (hSeq : ∀ (x : EuclideanSpace ℝ (Fin P)) (r : ℝ), S x r = (AB x r).boundary)
    (hIsoP : ∀ m' : ℕ, m = m' + 1 → ∃ c₁ : ℝ≥0,
      ∀ Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m' + 1),
      IsIntegerMultiplicity Z → IsCompact Z.support → Z.boundary = 0 →
      ∃ R : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m' + 2), IsIntegerMultiplicity R ∧
        IsCompact R.support ∧ R.boundary = Z ∧
        R.mass ^ (((m' + 1 : ℕ) : ℝ) / ((m' + 2 : ℕ) : ℝ)) ≤ c₁ * Z.mass)
    (hcomp : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : EuclideanSpace ℝ (Fin P)) (r : ℝ), 0 < r →
      ∃ Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ ∧
        (∀ y ∈ ball x (2 * r), Φ =ᶠ[𝓝 y] id) ∧ (∀ y, Φ y ∈ ball x (3 * r)) ∧
        (∀ y, ‖fderiv ℝ Φ y‖ ≤ C) ∧ (∀ y, 3 * r < dist y x → Φ =ᶠ[𝓝 y] fun _ => x))
    (hF2 : ∀ {k : ℕ} (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) k)
      (θ₁ θ₂ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) k) (N : Set (EuclideanSpace ℝ (Fin P))), IsOpen N →
      X.support ⊆ N → (∀ y ∈ N, (θ₁ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) y =
        (θ₂ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) y) → X θ₁ = X θ₂)
    (hZD : ∀ Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) 0, IsIntegerMultiplicity Z → Z.mass < 1 → Z = 0)
    (hmass_zero : ∀ {k : ℕ} (W : Set (EuclideanSpace ℝ (Fin P))),
      (0 : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) k).massOn W = 0)
    [IsFiniteMeasure μ] :
∃ κ : ℝ, 0 < κ ∧ ∀ (x : EuclideanSpace ℝ (Fin P)) (r : ℝ), 0 < r → IsIntegerMultiplicity (S x r) →
      (S x r).mass ≤ ENNReal.ofReal (κ * F x r ^ m) →
      ∃ Sr : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
        (∀ θ, Sr.boundary θ = (AB x r).boundary θ) ∧
        (∀ θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
          Disjoint (tsupport (θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1))) (closedBall x (3 * r)) →
            Sr θ = 0) ∧
        Sr.mass ≤ 2⁻¹ * μ (ball x r) := by
  have pullSmooth : ∀ {k : ℕ} (Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)) (ω : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y => (ω (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) := by
    intro k Φ ω hΦ hω
    have hexp : (fun y => (ω (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) = fun y =>
        ∑ I : IncreasingMultiIndex k P, euclideanCovectorCoordinate
          ((ω (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) I •
            wedgeCovectors k (fun j => EuclideanSpace.proj (I j)) := by
      funext y
      exact DifferentialGeometry.Analysis.GeometricMeasure.Currents.covector_eq_sum_euclideanCovectorCoordinate_smul_wedge P k _
    rw [hexp]
    refine ContDiff.sum fun I _ => ?_
    suffices hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => euclideanCovectorCoordinate
        ((ω (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) I) from hc.smul contDiff_const
    have hD : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => fderiv ℝ Φ y) :=
      hΦ.fderiv_right (by simp)
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y =>
        ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
          (fun _ : Fin k => EuclideanSpace ℝ (Fin P)) (fun _ : Fin k => EuclideanSpace ℝ (Fin P)) ℝ (fun _ => fderiv ℝ Φ y)) :=
      (ContinuousMultilinearMap.contDiff _).comp (contDiff_pi.2 fun _ => hD)
    let L : Covector (EuclideanSpace ℝ (Fin P)) k →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin P)) ℝ :=
      ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => L (ω (Φ y))) :=
      L.contDiff.comp (hω.comp hΦ)
    have h3 := h1.clm_apply h2
    have h4 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin P)) ℝ
      (fun j => EuclideanSpace.single (I j) (1 : ℝ))).contDiff.comp h3
    convert h4 using 1
    funext y
    rfl
  have hSsph := hSsupp
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst hm0
    refine ⟨1 / 2, by norm_num, fun x r hr him hmass => ⟨0, fun θ => ?_, fun θ _ => rfl, ?_⟩⟩
    · have hlt : (S x r).mass < 1 := by
        refine hmass.trans_lt ?_
        rw [pow_zero, mul_one, ← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)
      have hS0 : S x r = 0 := hZD (S x r) him hlt
      rw [← hSeq, hS0]
      rfl
    · rw [show (0 : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (0 + 1)).mass = 0 from
        hmass_zero (k := 0 + 1) univ]
      exact bot_le
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨c₁, hc₁⟩ := hIsoP m' rfl
    obtain ⟨CΦ, hCΦ0, hΦ⟩ := hcomp
    set κ : ℝ := 1 / (4 * (CΦ + 1) ^ (m' + 2) * ((c₁ : ℝ) + 1)) with hκdef
    have hκpos : 0 < κ := by positivity
    refine ⟨κ, hκpos, fun x r hr him hmass => ?_⟩
    set Z := S x r with hZdef
    have hZb : Z.boundary = 0 := by
      rw [hZdef, hSeq]; exact CurrentOn.boundary_boundary _
    have hZsupp : Z.support ⊆ sphere x r := hSsph x r
    have hZcl : IsClosed Z.support := by
      have h : Z.support = Z.zeroRegionᶜ := by
        ext y; simp [CurrentOn.support]
      rw [h]; exact Z.isOpen_zeroRegion.isClosed_compl
    have hZcpt : IsCompact Z.support := (isCompact_sphere x r).of_isClosed_subset hZcl hZsupp
    obtain ⟨S', hS'im, hS'cpt, hS'b, hS'mass⟩ := hc₁ Z him hZcpt hZb
    obtain ⟨Φ, hΦs, hΦid, hΦball, hΦd, hΦfar⟩ := hΦ x r hr
    obtain ⟨Sr, -, hSrval, hSrbval, hSrmass⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Currents.smooth_pushforward P P (m' + 1) univ univ
      isOpen_univ isOpen_univ S' Φ hS'im hΦs (mapsTo_univ _ _)
      (fun K hK _ => hS'cpt.inter_left (hK.isClosed.preimage hΦs.continuous))
    refine ⟨Sr, fun θ => ?_, fun θ hθ => ?_, ?_⟩
    · have hpbs := pullSmooth (k := m' + 1) Φ (θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m' + 1)) hΦs θ.property.1.1
      have hpbc : HasCompactSupport (fun y => ((θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m' + 1))
          (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) := by
        refine HasCompactSupport.intro (isCompact_closedBall x (3 * r)) fun y hy => ?_
        have hfar : 3 * r < dist y x := by
          rw [mem_closedBall, not_le] at hy; exact hy
        have hd0 : fderiv ℝ Φ y = 0 := by
          rw [(hΦfar y hfar).fderiv_eq]; exact fderiv_const_apply x
        rw [hd0]
        ext v
        simp
      let η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m' + 1) := ⟨_, ⟨hpbs, hpbc⟩, subset_univ _⟩
      have h1 := hSrbval θ η ⟨univ, isOpen_univ, subset_univ _, fun y _ => rfl⟩
      have h2 : S'.boundary η = Z η := congrArg (fun T => T η) hS'b
      have h3 : Z η = Z θ := by
        apply hF2 Z η θ (ball x (2 * r)) isOpen_ball
        · refine hZsupp.trans fun y hy => ?_
          rw [mem_sphere] at hy
          rw [mem_ball, hy]
          linarith
        · intro y hy
          have hev := hΦid y hy
          have hΦy : Φ y = y := hev.eq_of_nhds
          have hdy : fderiv ℝ Φ y = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin P)) := by
            rw [hev.fderiv_eq]; exact fderiv_id
          change ((θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m' + 1)) (Φ y)).compContinuousLinearMap
            (fderiv ℝ Φ y) = (θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m' + 1)) y
          rw [hΦy, hdy]
          ext v
          simp
      rw [h1, h2, h3, hZdef, hSeq]
    · have h := hSrval θ 0 ⟨univ, isOpen_univ, subset_univ _, fun y _ => by
        have hy : (θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m' + 1 + 1)) (Φ y) = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h =>
            Set.disjoint_left.1 hθ h (ball_subset_closedBall (hΦball y)))
        change (0 : Covector (EuclideanSpace ℝ (Fin P)) (m' + 1 + 1)) =
          ((θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m' + 1 + 1)) (Φ y)).compContinuousLinearMap
            (fderiv ℝ Φ y)
        rw [hy]
        ext v
        simp⟩
      rw [h]
      exact map_zero S'.toAlgebraicCurrent
    · have hm1 : Sr.mass ≤ ENNReal.ofReal (CΦ ^ (m' + 2)) * S'.mass := by
        have h := (hSrmass CΦ hCΦ0 hΦd univ).1
        rw [preimage_univ, inter_univ] at h
        exact h
      set f : ℝ := (μ (ball x r)).toReal with hfdef
      have hf0 : 0 ≤ f := ENNReal.toReal_nonneg
      set y₁ : ℝ := (c₁ : ℝ) * κ with hy₁def
      have hc₁0 : (0 : ℝ) ≤ c₁ := c₁.coe_nonneg
      have hy₁0 : 0 ≤ y₁ := by positivity
      have hApos : 0 < (CΦ + 1) ^ (m' + 2) := by positivity
      have hA1 : 1 ≤ (CΦ + 1) ^ (m' + 2) := one_le_pow₀ (by linarith)
      have hkap : ((c₁ : ℝ) + 1) * κ = 1 / (4 * (CΦ + 1) ^ (m' + 2)) := by
        rw [hκdef]; field_simp
      have hy₁le : y₁ ≤ ((c₁ : ℝ) + 1) * κ := by
        rw [hy₁def]; exact mul_le_mul_of_nonneg_right (by linarith) hκpos.le
      have hy₁1 : y₁ ≤ 1 := by
        refine hy₁le.trans ?_
        rw [hkap, div_le_one (by positivity)]
        linarith
      have hprod : CΦ ^ (m' + 2) * y₁ ≤ 1 / 4 := by
        calc CΦ ^ (m' + 2) * y₁ ≤ (CΦ + 1) ^ (m' + 2) * (((c₁ : ℝ) + 1) * κ) :=
              mul_le_mul (pow_le_pow_left₀ hCΦ0 (by linarith) _) hy₁le hy₁0 hApos.le
          _ = 1 / 4 := by rw [hkap]; field_simp
      have hFpow' : F x r ^ (m' + 1) = f ^ (((m' + 1 : ℕ) : ℝ) / ((m' + 2 : ℕ) : ℝ)) := by
        rw [hFdef x r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hf0, inv_mul_eq_div]
      have hS'le : S'.mass ≤ ENNReal.ofReal (y₁ * f) := by
        by_contra hgt
        push Not at hgt
        set q : ℝ := ((m' + 1 : ℕ) : ℝ) / ((m' + 2 : ℕ) : ℝ) with hqdef
        have hq0 : 0 < q := by positivity
        have hq1 : q ≤ 1 := by
          rw [hqdef, div_le_one (by positivity)]; push_cast; linarith
        have h1 : ENNReal.ofReal (y₁ * f) ^ q < S'.mass ^ q := ENNReal.rpow_lt_rpow hgt hq0
        have h2 : S'.mass ^ q ≤ ENNReal.ofReal (y₁ * F x r ^ (m' + 1)) := by
          refine hS'mass.trans ?_
          calc (c₁ : ℝ≥0∞) * Z.mass ≤ (c₁ : ℝ≥0∞) * ENNReal.ofReal (κ * F x r ^ (m' + 1)) :=
                by gcongr
            _ = ENNReal.ofReal (y₁ * F x r ^ (m' + 1)) := by
                rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hc₁0, hy₁def, mul_assoc]
        have h3 : ENNReal.ofReal (y₁ * F x r ^ (m' + 1)) ≤ ENNReal.ofReal (y₁ * f) ^ q := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le]
          apply ENNReal.ofReal_le_ofReal
          rw [Real.mul_rpow hy₁0 hf0, hFpow']
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hf0 _)
          rcases hy₁0.eq_or_lt with h0 | hpos
          · rw [← h0, Real.zero_rpow hq0.ne']
          · calc y₁ = y₁ ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ y₁ ^ q := Real.rpow_le_rpow_of_exponent_ge hpos hy₁1 hq1
        exact absurd (h3.trans_lt (h1.trans_le h2)) (lt_irrefl _)
      calc Sr.mass ≤ ENNReal.ofReal (CΦ ^ (m' + 2)) * S'.mass := hm1
        _ ≤ ENNReal.ofReal (CΦ ^ (m' + 2)) * ENNReal.ofReal (y₁ * f) := by gcongr
        _ = ENNReal.ofReal (CΦ ^ (m' + 2) * (y₁ * f)) := (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ ENNReal.ofReal (2⁻¹ * f) := by
            apply ENNReal.ofReal_le_ofReal
            rw [← mul_assoc]
            apply mul_le_mul_of_nonneg_right _ hf0
            linarith
        _ = 2⁻¹ * μ (ball x r) := by
            rw [ENNReal.ofReal_mul (by norm_num), hfdef, ENNReal.ofReal_toReal (measure_ne_top μ _),
              ENNReal.ofReal_inv_of_pos (by norm_num)]
            norm_num

private theorem positive_density_final
    (P m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin P)))
    (T : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1))
    (S : EuclideanSpace ℝ (Fin P) → ℝ → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) m)
    (AB : EuclideanSpace ℝ (Fin P) → ℝ → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1))
    (F : EuclideanSpace ℝ (Fin P) → ℝ → ℝ)
    (κ : ℝ) (hκ : 0 < κ)
    (hDκ : ∀ (x : EuclideanSpace ℝ (Fin P)) (r : ℝ), 0 < r → IsIntegerMultiplicity (S x r) →
      (S x r).mass ≤ ENNReal.ofReal (κ * F x r ^ m) →
      ∃ Sr : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
        (∀ θ, Sr.boundary θ = (AB x r).boundary θ) ∧
        (∀ θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
          Disjoint (tsupport (θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1))) (closedBall x (3 * r)) →
            Sr θ = 0) ∧
        Sr.mass ≤ 2⁻¹ * μ (ball x r))
    (euclNormLe : ∀ {k : ℕ} (α : Covector (EuclideanSpace ℝ (Fin P)) k),
      euclideanCovectorNorm α ≤ Real.sqrt (Fintype.card (Fin k → Fin P)) * ‖α‖)
    (hμuniv : μ univ = T.mass)
    (hμres : ∀ (A : Set (EuclideanSpace ℝ (Fin P))), MeasurableSet A →
      ∃ S : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1), IsRestriction T A S)
    (hAB : ∀ (x : EuclideanSpace ℝ (Fin P)) (r : ℝ),
      IsRestriction T {y | y ∈ (univ : Set (EuclideanSpace ℝ (Fin P))) ∧ dist y x < r} (AB x r))
    (μ' : Measure (EuclideanSpace ℝ (Fin P)))
    (v' : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) (m + 1))
    (hresval : ∀ (A : Set (EuclideanSpace ℝ (Fin P))) (R : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)),
      IsRestriction T A R → ∀ θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
        R θ = ∫ y in A, v' y ((θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ∂μ')
    (hresmass : ∀ (A : Set (EuclideanSpace ℝ (Fin P))) (R : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)),
      IsRestriction T A R → R.mass = μ A)
    (hsmul : ∀ {k : ℕ} (t : ℝ) (α : Covector (EuclideanSpace ℝ (Fin P)) k),
      euclideanCovectorNorm (t • α) = |t| * euclideanCovectorNorm α)
    (habs : ∀ {k : ℕ} (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) k)
      (θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) k) (C : ℝ), X.mass ≠ ∞ →
      (∀ y, euclideanCovectorNorm ((θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) y) ≤ C) →
      |X θ| ≤ X.mass.toReal * C)
    (hC : ∀ (x : EuclideanSpace ℝ (Fin P)) (κ δ : ℝ), 0 < κ → 0 < δ →
      (μ (ball x δ)).toReal < (κ * δ / (4 * 2 ^ m * ((m : ℝ) + 1))) ^ (m + 1) →
      ∃ r ∈ Ioo 0 δ, IsIntegerMultiplicity (S x r) ∧ μ (sphere x r) = 0 ∧
        (S x r).mass ≤ ENNReal.ofReal (κ * F x r ^ m))
    (hrep : IsMeasureRepresentation T μ' v')
    (hballSet : ∀ (x : EuclideanSpace ℝ (Fin P)) (r : ℝ),
      {y | y ∈ (univ : Set (EuclideanSpace ℝ (Fin P))) ∧ dist y x < r} = ball x r)
    [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, 0 < dimensionalUpperDensity μ.toOuterMeasure ((m + 1 : ℕ) : ℝ) (by positivity) univ x := by
  have hcone : ∀ ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1), ∃ L : ℝ, 0 ≤ L ∧
      ∀ (Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)) (x : EuclideanSpace ℝ (Fin P)) (R K : ℝ),
      0 < R → 0 ≤ K → Z.boundary = 0 →
      (∀ θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
        Disjoint (tsupport (θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1))) (closedBall x R) → Z θ = 0) →
      (∀ (θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)) (C : ℝ),
        (∀ y, euclideanCovectorNorm ((θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ≤ C) →
          |Z θ| ≤ K * C) →
      |Z ω| ≤ K * L * R := by
    intro ω
    set ωf : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1) := (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) with hωf
    have hωs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ωf := ω.property.1.1
    have hωc : HasCompactSupport ωf := ω.property.1.2
    obtain ⟨C₁, hC₁⟩ := (hωs.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (HasCompactSupport.fderiv (𝕜 := ℝ) hωc)
    have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
    have hlip : ∀ y y', ‖ωf y - ωf y'‖ ≤ C₁ * ‖y - y'‖ := by
      intro y y'
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => (hωs.differentiable (by simp)).differentiableAt) (fun z _ => hC₁ z)
        (mem_univ y') (mem_univ y)
    set N : ℝ := Real.sqrt (Fintype.card (Fin (m + 1) → Fin P)) with hN
    have hN0 : 0 ≤ N := Real.sqrt_nonneg _
    refine ⟨2 * (N * C₁), by positivity, ?_⟩
    intro Z x R K hR hK hZb hZv hZm
    set α : Covector (EuclideanSpace ℝ (Fin P)) (m + 1) := ωf x with hα
    let L0 : EuclideanSpace ℝ (Fin P) →L[ℝ] Covector (EuclideanSpace ℝ (Fin P)) m := (((m : ℝ) + 1)⁻¹ • α).curryLeft
    let η₀ : EuclideanForm (EuclideanSpace ℝ (Fin P)) m := fun y => L0 y - L0 x
    have hη₀d : ∀ y, HasFDerivAt η₀ L0 y := fun y => L0.hasFDerivAt.sub_const (L0 x)
    have hη₀s : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η₀ := L0.contDiff.sub contDiff_const
    have hη₀ext : ∀ y, extDeriv η₀ y = α := by
      intro y
      rw [extDeriv, (hη₀d y).fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      have : ((m + 1 : ℕ) : ℝ) * ((m : ℝ) + 1)⁻¹ = 1 := by
        push_cast
        exact mul_inv_cancel₀ (by positivity)
      rw [this, one_smul]
    let χ : ContDiffBump x := ⟨2 * R, 3 * R, by positivity, by linarith⟩
    let β : EuclideanForm (EuclideanSpace ℝ (Fin P)) m := fun y => χ y • η₀ y
    have hβs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β := χ.contDiff.smul hη₀s
    have hβc : HasCompactSupport β := χ.hasCompactSupport.smul_right
    let βT : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) m := ⟨β, ⟨hβs, hβc⟩, subset_univ _⟩
    have hdβ : ∀ y ∈ ball x (2 * R), extDeriv β y = α := by
      intro y hy
      have h : β =ᶠ[𝓝 y] η₀ := by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz
        have : χ z = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hz)
        simp [β, this]
      rw [h.extDeriv_eq, hη₀ext]
    have hZd : Z (extDerivTestOn univ m βT) = 0 := by
      have h := congrArg (fun S : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) m => S βT) hZb
      simpa using h
    let θT : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1) := ω - extDerivTestOn univ m βT
    have hθval : ∀ y ∈ ball x (2 * R), (θT : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y = ωf y - α := by
      intro y hy
      change ωf y - extDeriv β y = ωf y - α
      rw [hdβ y hy]
    have hZθ : Z ω = Z θT := by
      have h := map_sub Z.toAlgebraicCurrent ω (extDerivTestOn univ m βT)
      change Z ω = Z.toAlgebraicCurrent (ω - extDerivTestOn univ m βT)
      rw [h]
      change Z ω = Z ω - Z (extDerivTestOn univ m βT)
      rw [hZd, sub_zero]
    let ψ : ContDiffBump x := ⟨3 / 2 * R, 2 * R, by positivity, by linarith⟩
    let θ'f : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1) :=
      fun y => ψ y • (θT : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y
    have hθ's : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ'f := ψ.contDiff.smul θT.property.1.1
    have hθ'c : HasCompactSupport θ'f := ψ.hasCompactSupport.smul_right
    let θ'T : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1) := ⟨θ'f, ⟨hθ's, hθ'c⟩, subset_univ _⟩
    have hZθ' : Z θT = Z θ'T := by
      have hdiff : Z (θT - θ'T) = 0 := by
        apply hZv
        have hsub : tsupport ((θT - θ'T : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)) :
            EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) ⊆ (ball x (3 / 2 * R))ᶜ := by
          apply closure_minimal _ isOpen_ball.isClosed_compl
          intro y hy hyb
          apply hy
          have h1 : ψ y = 1 := ψ.one_of_mem_closedBall (ball_subset_closedBall hyb)
          change (θT : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y - ψ y • (θT : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y = 0
          rw [h1, one_smul, sub_self]
        refine Disjoint.mono_left hsub ?_
        rw [disjoint_compl_left_iff_subset]
        exact closedBall_subset_ball (by linarith)
      have h := map_sub Z.toAlgebraicCurrent θT θ'T
      change Z.toAlgebraicCurrent (θT - θ'T) = 0 at hdiff
      rw [h] at hdiff
      change Z θT - Z θ'T = 0 at hdiff
      linarith
    have hbound : ∀ y, euclideanCovectorNorm (θ'f y) ≤ 2 * R * (N * C₁) := by
      intro y
      change euclideanCovectorNorm (ψ y • (θT : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ≤ _
      rw [hsmul]
      by_cases hy : y ∈ ball x (2 * R)
      · rw [hθval y hy, abs_of_nonneg ψ.nonneg]
        have h1 : euclideanCovectorNorm (ωf y - α) ≤ N * (C₁ * ‖y - x‖) :=
          (euclNormLe _).trans (mul_le_mul_of_nonneg_left (hlip y x) hN0)
        have h2 : ‖y - x‖ < 2 * R := by rwa [mem_ball, dist_eq_norm] at hy
        have h3 : euclideanCovectorNorm (ωf y - α) ≤ 2 * R * (N * C₁) := by
          refine h1.trans ?_
          have : N * (C₁ * ‖y - x‖) = (N * C₁) * ‖y - x‖ := by ring
          rw [this, mul_comm (2 * R)]
          exact mul_le_mul_of_nonneg_left h2.le (by positivity)
        calc ψ y * euclideanCovectorNorm (ωf y - α) ≤ 1 * euclideanCovectorNorm (ωf y - α) :=
              mul_le_mul_of_nonneg_right ψ.le_one (euclideanCovectorNorm_nonneg _)
          _ ≤ 2 * R * (N * C₁) := by rw [one_mul]; exact h3
      · have h0 : ψ y = 0 := by
          by_contra h
          have : y ∈ Function.support ψ := h
          rw [ψ.support_eq] at this
          exact hy this
        rw [h0, abs_zero, zero_mul]
        positivity
    calc |Z ω| = |Z θ'T| := by rw [hZθ, hZθ']
      _ ≤ K * (2 * R * (N * C₁)) := hZm θ'T _ hbound
      _ = K * (2 * (N * C₁)) * R := by ring
  set c' : ℝ := κ / (4 * 2 ^ m * ((m : ℝ) + 1)) with hc'
  have hc'pos : 0 < c' := by positivity
  set ωN : ℝ≥0∞ := MeasureTheory.realUnitBallVolume ((m + 1 : ℕ) : ℝ) (by positivity) with hωN
  have hωN0 : ωN ≠ 0 := (MeasureTheory.realUnitBallVolume_pos (by positivity)).ne'
  have hωNtop : ωN ≠ ∞ := MeasureTheory.realUnitBallVolume_ne_top _ (by positivity)
  set ε₀ : ℝ≥0∞ := ENNReal.ofReal (c' ^ (m + 1)) / ωN with hε₀
  have hε₀pos : 0 < ε₀ := ENNReal.div_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' hωNtop
  set A₀ : Set (EuclideanSpace ℝ (Fin P)) :=
    {x | dimensionalUpperDensity μ.toOuterMeasure ((m + 1 : ℕ) : ℝ) (by positivity) univ x < ε₀} with hA₀def
  have hsmallball : ∀ x ∈ A₀, ∀ δ₀ > 0, ∃ δ ∈ Ioo 0 δ₀,
      (μ (ball x δ)).toReal < (κ * δ / (4 * 2 ^ m * ((m : ℝ) + 1))) ^ (m + 1) := by
    intro x hx δ₀ hδ₀
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), MeasureTheory.dimensionalDensityQuotient
        μ.toOuterMeasure ((m + 1 : ℕ) : ℝ) (by positivity) univ x r < ε₀ :=
      eventually_lt_of_limsup_lt hx (by isBoundedDefault)
    have hev2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 δ₀ := Ioo_mem_nhdsGT hδ₀
    obtain ⟨δ, hδq, hδI⟩ := (hev.and hev2).exists
    refine ⟨δ, hδI, ?_⟩
    have hδ0 : 0 < δ := hδI.1
    unfold MeasureTheory.dimensionalDensityQuotient at hδq
    rw [Measure.toOuterMeasure_apply, univ_inter] at hδq
    have hpowne : ENNReal.ofReal δ ^ (((m + 1 : ℕ) : ℝ)) ≠ 0 := by
      rw [ENNReal.ofReal_rpow_of_nonneg hδ0.le (by positivity)]
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hpowtop : ENNReal.ofReal δ ^ (((m + 1 : ℕ) : ℝ)) ≠ ∞ := by
      rw [ENNReal.ofReal_rpow_of_nonneg hδ0.le (by positivity)]
      exact ENNReal.ofReal_ne_top
    rw [ENNReal.div_lt_iff (Or.inl (mul_ne_zero hωN0 hpowne))
      (Or.inl (ENNReal.mul_ne_top hωNtop hpowtop))] at hδq
    have heq : ε₀ * (ωN * ENNReal.ofReal δ ^ (((m + 1 : ℕ) : ℝ))) =
        ENNReal.ofReal ((κ * δ / (4 * 2 ^ m * ((m : ℝ) + 1))) ^ (m + 1)) := by
      rw [hε₀, ← mul_assoc, ENNReal.div_mul_cancel hωN0 hωNtop,
        ENNReal.ofReal_rpow_of_nonneg hδ0.le (by positivity), Real.rpow_natCast,
        ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      congr 2
      rw [hc', div_mul_eq_mul_div]
    rw [heq] at hδq
    have hlt := (measure_mono (μ := μ) ball_subset_closedBall).trans_lt hδq
    exact (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).2 hlt |>.trans_le
      (by rw [ENNReal.toReal_ofReal (by positivity)])
  let fadm : EuclideanSpace ℝ (Fin P) → Set ℝ := fun x => {r | 0 < r ∧ μ (sphere x r) = 0 ∧
    ∃ Sr : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
      (∀ θ, Sr.boundary θ = (AB x r).boundary θ) ∧
      (∀ θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
        Disjoint (tsupport (θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1))) (closedBall x (3 * r)) →
          Sr θ = 0) ∧
      Sr.mass ≤ 2⁻¹ * μ (ball x r)}
  have hfadm : ∀ x ∈ A₀, ∀ δ > 0, (fadm x ∩ Ioo 0 δ).Nonempty := by
    intro x hx δ₀ hδ₀
    obtain ⟨δ, hδI, hδs⟩ := hsmallball x hx δ₀ hδ₀
    obtain ⟨r, hrI, him, hsp, hmass⟩ := hC x κ δ hκ hδI.1 hδs
    obtain ⟨Sr, h1, h2, h3⟩ := hDκ x r hrI.1 him hmass
    exact ⟨r, ⟨hrI.1, hsp, Sr, h1, h2, h3⟩, hrI.1, hrI.2.trans hδI.2⟩
  have hA₀ : μ A₀ = 0 := by
    by_contra hne
    set a : ℝ≥0∞ := μ A₀ with ha
    have hatop : a ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top μ univ) (measure_mono (subset_univ _))
    have hapos : 0 < a.toReal := ENNReal.toReal_pos hne hatop
    have haU : a.toReal ≤ (μ univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ _))
    have hkey : ∀ ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
        (∀ y, euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ≤ 1) →
        T ω ≤ (μ univ).toReal - a.toReal / 2 := by
      intro ω hω1
      obtain ⟨L, hL0, hL⟩ := hcone ω
      have hint : Integrable (fun y => v' y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y)) μ' :=
        (hrep ω).1
      have hl : ∀ l : ℕ, T ω ≤ (μ univ).toReal - a.toReal / 2 +
          9 / 2 * L * (μ univ).toReal * (1 / ((l : ℝ) + 1)) := by
        intro l
        have hRpos : (0 : ℝ) < 1 / ((l : ℝ) + 1) := by positivity
        obtain ⟨t, rr, htc, -, htr, htnull, htdisj⟩ :=
          Besicovitch.exists_disjoint_closedBall_covering_ae μ fadm A₀ hfadm
            (fun _ => 1 / ((l : ℝ) + 1)) (fun _ _ => hRpos)
        have hSx : ∀ i : t, ∃ Sr : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
            (∀ θ, Sr.boundary θ = (AB (i : EuclideanSpace ℝ (Fin P)) (rr i)).boundary θ) ∧
            (∀ θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
              Disjoint (tsupport (θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)))
                (closedBall (i : EuclideanSpace ℝ (Fin P)) (3 * rr i)) → Sr θ = 0) ∧
            Sr.mass ≤ 2⁻¹ * μ (ball (i : EuclideanSpace ℝ (Fin P)) (rr i)) := fun i => (htr i i.2).1.2.2
        choose SS hSSb hSSv hSSm using hSx
        have : Countable t := htc.to_subtype
        have hBm : ∀ i : t, MeasurableSet (closedBall (i : EuclideanSpace ℝ (Fin P)) (rr i)) :=
          fun i => measurableSet_closedBall
        have hBd : Pairwise (Function.onFun Disjoint fun i : t => closedBall (i : EuclideanSpace ℝ (Fin P)) (rr i)) :=
          fun i j hij => htdisj i.2 j.2 (fun h => hij (Subtype.ext h))
        set U : Set (EuclideanSpace ℝ (Fin P)) := ⋃ i : t, closedBall (i : EuclideanSpace ℝ (Fin P)) (rr i) with hUdef
        have hUm : MeasurableSet U := MeasurableSet.iUnion hBm
        have hAU : a ≤ μ U := by
          have hU' : (⋃ x ∈ t, closedBall x (rr x)) = U := Set.biUnion_eq_iUnion _ _
          rw [hU'] at htnull
          calc a = μ A₀ := rfl
            _ ≤ μ (A₀ \ U ∪ U) := measure_mono (fun y hy => by
                by_cases hyU : y ∈ U
                · exact Or.inr hyU
                · exact Or.inl ⟨hy, hyU⟩)
            _ ≤ μ (A₀ \ U) + μ U := measure_union_le _ _
            _ = μ U := by rw [htnull, zero_add]
        have hTω : T ω = ∫ y in Uᶜ, v' y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ∂μ' +
            ∫ y in U, v' y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ∂μ' := by
          rw [(hrep ω).2]
          exact (integral_add_compl hUm hint).symm.trans (add_comm _ _)
        have hsum : HasSum (fun i : t => ∫ y in closedBall (i : EuclideanSpace ℝ (Fin P)) (rr i),
            v' y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ∂μ')
            (∫ y in U, v' y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ∂μ') :=
          hasSum_integral_iUnion hBm hBd hint.integrableOn
        obtain ⟨Rc, hRc⟩ := hμres Uᶜ hUm.compl
        have hcompl : ∫ y in Uᶜ, v' y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ∂μ' ≤
            (μ Uᶜ).toReal := by
          rw [← hresval _ _ hRc ω]
          have h := habs Rc ω 1 (by rw [hresmass _ _ hRc]; exact measure_ne_top μ _) hω1
          rw [hresmass _ _ hRc, mul_one] at h
          exact (le_abs_self _).trans h
        set cl : ℝ := 9 / 2 * L * (1 / ((l : ℝ) + 1)) with hcl
        have hcl0 : 0 ≤ cl := by positivity
        have hball : ∀ i : t, ∫ y in closedBall (i : EuclideanSpace ℝ (Fin P)) (rr i),
            v' y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ∂μ' ≤
              (2⁻¹ + cl) * (μ (closedBall (i : EuclideanSpace ℝ (Fin P)) (rr i))).toReal := by
          rintro ⟨x, hxt⟩
          have hr := htr x hxt
          obtain ⟨⟨hr0, hsp, -⟩, -, hrl⟩ := hr
          change ∫ y in closedBall x (rr x), v' y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ∂μ' ≤
            (2⁻¹ + cl) * (μ (closedBall x (rr x))).toReal
          have hcb : ∫ y in closedBall x (rr x), v' y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ∂μ' =
              AB x (rr x) ω := by
            rw [hresval _ _ (hAB x (rr x)) ω, hballSet]
            obtain ⟨Rs, hRs⟩ := hμres (sphere x (rr x)) isClosed_sphere.measurableSet
            have hs0 : ∫ y in sphere x (rr x), v' y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ∂μ'
                = 0 := by
              rw [← hresval _ _ hRs ω]
              have h := habs Rs ω 1 (by rw [hresmass _ _ hRs]; exact measure_ne_top μ _) hω1
              rw [hresmass _ _ hRs, hsp, ENNReal.toReal_zero, zero_mul] at h
              exact abs_nonpos_iff.1 h
            have hdisj : Disjoint (ball x (rr x)) (sphere x (rr x)) :=
              Set.disjoint_left.2 fun y h1 h2 => by
                rw [mem_ball] at h1; rw [mem_sphere] at h2; linarith
            rw [← ball_union_sphere, setIntegral_union hdisj isClosed_sphere.measurableSet
              hint.integrableOn hint.integrableOn, hs0, add_zero]
          set Sx := SS ⟨x, hxt⟩ with hSxdef
          set Ax := AB x (rr x) with hAxdef
          let Zx : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1) :=
            ⟨Sx.toAlgebraicCurrent - Ax.toAlgebraicCurrent, fun ωs h => by
              simpa using (Sx.continuous' ωs h).sub (Ax.continuous' ωs h)⟩
          have hZxapp : ∀ θ, Zx θ = Sx θ - Ax θ := fun θ => rfl
          have hZxb : Zx.boundary = 0 := by
            apply CurrentOn.ext
            intro θ
            have h := hSSb ⟨x, hxt⟩ θ
            rw [CurrentOn.boundary_apply, CurrentOn.boundary_apply] at h
            rw [CurrentOn.boundary_apply, hZxapp, CurrentOn.zero_apply]
            rw [hSxdef, h, sub_self]
          have hZxv : ∀ θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
              Disjoint (tsupport (θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)))
                (closedBall x (3 * rr x)) → Zx θ = 0 := by
            intro θ hθ
            rw [hZxapp, hSSv ⟨x, hxt⟩ θ hθ, hAxdef, hresval _ _ (hAB x (rr x)) θ, zero_sub,
              neg_eq_zero]
            apply setIntegral_eq_zero_of_forall_eq_zero
            intro y hy
            have hyb : y ∈ closedBall x (3 * rr x) := by
              have h := hy.2
              rw [mem_closedBall]
              linarith
            have h0 : (θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y = 0 :=
              image_eq_zero_of_notMem_tsupport (fun h => Set.disjoint_left.1 hθ h hyb)
            rw [h0, map_zero]
          have hSxfin : Sx.mass ≠ ∞ :=
            ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) (measure_ne_top μ _))
              (hSSm ⟨x, hxt⟩)
          have hAxm : Ax.mass = μ (ball x (rr x)) := by
            rw [hAxdef, hresmass _ _ (hAB x (rr x)), hballSet]
          have hAxfin : Ax.mass ≠ ∞ := by rw [hAxm]; exact measure_ne_top μ _
          have hZxm : ∀ (θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)) (C : ℝ),
              (∀ y, euclideanCovectorNorm ((θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ≤ C) →
                |Zx θ| ≤ (Sx.mass.toReal + Ax.mass.toReal) * C := by
            intro θ C hC
            rw [hZxapp]
            calc |Sx θ - Ax θ| ≤ |Sx θ| + |Ax θ| := abs_sub _ _
              _ ≤ Sx.mass.toReal * C + Ax.mass.toReal * C :=
                add_le_add (habs Sx θ C hSxfin hC) (habs Ax θ C hAxfin hC)
              _ = (Sx.mass.toReal + Ax.mass.toReal) * C := by ring
          have hcone' := hL Zx x (3 * rr x) (Sx.mass.toReal + Ax.mass.toReal) (by linarith)
            (by positivity) hZxb hZxv hZxm
          have hμbc : μ (ball x (rr x)) ≤ μ (closedBall x (rr x)) :=
            measure_mono ball_subset_closedBall
          have hSxm' : Sx.mass.toReal ≤ 2⁻¹ * (μ (closedBall x (rr x))).toReal := by
            have h1 : Sx.mass ≤ 2⁻¹ * μ (closedBall x (rr x)) :=
              (hSSm ⟨x, hxt⟩).trans (mul_le_mul_of_nonneg_left hμbc bot_le)
            have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top μ _)) h1
            rwa [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h2
          have hAxm' : Ax.mass.toReal ≤ (μ (closedBall x (rr x))).toReal := by
            rw [hAxm]; exact ENNReal.toReal_mono (measure_ne_top μ _) hμbc
          have hSxω : Sx ω ≤ 2⁻¹ * (μ (closedBall x (rr x))).toReal := by
            have h := habs Sx ω 1 hSxfin hω1
            rw [mul_one] at h
            exact (le_abs_self _).trans (h.trans hSxm')
          have hK : Sx.mass.toReal + Ax.mass.toReal ≤ 3 / 2 * (μ (closedBall x (rr x))).toReal := by
            linarith
          have hZω : -Zx ω ≤ cl * (μ (closedBall x (rr x))).toReal := by
            have h1 := neg_le_abs (Zx ω)
            have h2 : (Sx.mass.toReal + Ax.mass.toReal) * L * (3 * rr x) ≤
                3 / 2 * (μ (closedBall x (rr x))).toReal * L * (3 * (1 / ((l : ℝ) + 1))) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hK hL0) (by linarith)
                (by linarith) (mul_nonneg (by positivity) hL0)
            have h3 : 3 / 2 * (μ (closedBall x (rr x))).toReal * L * (3 * (1 / ((l : ℝ) + 1))) =
                cl * (μ (closedBall x (rr x))).toReal := by rw [hcl]; ring
            linarith
          have hAx : Ax ω = Sx ω - Zx ω := by rw [hZxapp]; ring
          rw [hcb, hAx]
          have h4 : (2⁻¹ + cl) * (μ (closedBall x (rr x))).toReal =
              2⁻¹ * (μ (closedBall x (rr x))).toReal + cl * (μ (closedBall x (rr x))).toReal := by
            ring
          linarith
        have hsum2 : HasSum (fun i : t => (2⁻¹ + cl) * (μ (closedBall (i : EuclideanSpace ℝ (Fin P)) (rr i))).toReal)
            ((2⁻¹ + cl) * (μ U).toReal) := by
          apply HasSum.mul_left
          have h1 : μ U = ∑' i : t, μ (closedBall (i : EuclideanSpace ℝ (Fin P)) (rr i)) := measure_iUnion hBd hBm
          rw [h1, ENNReal.tsum_toReal_eq (fun i => measure_ne_top μ _)]
          exact (ENNReal.summable_toReal (h1 ▸ measure_ne_top μ U)).hasSum
        have hUle : ∫ y in U, v' y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ∂μ' ≤
            (2⁻¹ + cl) * (μ U).toReal := hasSum_le hball hsum hsum2
        have hμsplit : (μ Uᶜ).toReal + (μ U).toReal = (μ univ).toReal := by
          rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), add_comm,
            measure_add_measure_compl hUm]
        have haU' : a.toReal ≤ (μ U).toReal := ENNReal.toReal_mono (measure_ne_top μ _) hAU
        have hUuniv : (μ U).toReal ≤ (μ univ).toReal :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ _))
        have hprod : 0 ≤ cl * ((μ univ).toReal - (μ U).toReal) :=
          mul_nonneg hcl0 (sub_nonneg.2 hUuniv)
        rw [hTω]
        have h5 : 9 / 2 * L * (μ univ).toReal * (1 / ((l : ℝ) + 1)) = cl * (μ univ).toReal := by
          rw [hcl]; ring
        rw [h5]
        nlinarith [hcompl, hUle]
      have htend : Tendsto (fun l : ℕ => (μ univ).toReal - a.toReal / 2 +
          9 / 2 * L * (μ univ).toReal * (1 / ((l : ℝ) + 1))) atTop
          (𝓝 ((μ univ).toReal - a.toReal / 2)) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul
          (9 / 2 * L * (μ univ).toReal)
        have h' := h.const_add ((μ univ).toReal - a.toReal / 2)
        simpa using h'
      exact ge_of_tendsto' htend hl
    have hTm : T.mass ≤ ENNReal.ofReal ((μ univ).toReal - a.toReal / 2) := by
      apply sSup_le
      rintro _ ⟨ω, hω, rfl⟩
      exact ENNReal.ofReal_le_ofReal (hkey ω hω.2)
    have hlt : ENNReal.ofReal ((μ univ).toReal - a.toReal / 2) < μ univ := by
      rw [ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (measure_ne_top μ univ)]
      linarith
    exact absurd (hTm.trans_lt (hlt.trans_eq hμuniv)) (lt_irrefl _)
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hA₀
  have hx' : ¬ 0 < dimensionalUpperDensity μ.toOuterMeasure ((m + 1 : ℕ) : ℝ) (by positivity) univ x := hx
  rw [not_lt, nonpos_iff_eq_zero] at hx'
  change _ < ε₀
  rw [hx']
  exact hε₀pos

private theorem positive_density_aux : ∀ (P m : ℕ), m + 2 ≤ P → (∀ (Yj : ℕ → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)) (Y : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)), (∀ j, IsIntegerMultiplicity (Yj j).boundary) → (⨆ j, (Yj j).boundary.mass) < ∞ → WeaklyConvergesOn (fun j => (Yj j).boundary) Y.boundary → IsIntegerMultiplicity Y.boundary) → ∀ (Tj : ℕ → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)) (T : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)), (∀ j, IsIntegerMultiplicity (Tj j)) → (∀ j, (Tj j).boundary = 0) → (⨆ j, (Tj j).mass) < ∞ → WeaklyConvergesOn Tj T → ∃ μ : Measure (EuclideanSpace ℝ (Fin P)), IsMassMeasure T μ ∧ ∀ᵐ x ∂μ, 0 < dimensionalUpperDensity μ.toOuterMeasure ((m + 1 : ℕ) : ℝ) (by positivity) univ x := by
  have restriction_weak_limit_apply := DifferentialGeometry.Analysis.GeometricMeasure.Currents.restriction_weak_limit
  have smooth_pushforward_apply := DifferentialGeometry.Analysis.GeometricMeasure.Currents.smooth_pushforward
  have hSlice := slicing_theorem
  have hIso := Isoperimetric.isoperimetric_inequality
  intro P m hmP hBLI Tj T hTim hTbd hΛ hconv
  classical
  have hR1 := DifferentialGeometry.Analysis.GeometricMeasure.Currents.CurrentOn.IsRestriction.unique
  have hR2 := DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_isMassMeasure_and_isRestriction
  have intOn : ∀ {P k : ℕ} {U : Set (EuclideanSpace ℝ (Fin P))} (hU : IsOpen U)
      {X : CurrentOn U k} {μ : Measure (EuclideanSpace ℝ (Fin P))} {v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k}
      (hrep : IsMeasureRepresentation X μ v) {K : Set (EuclideanSpace ℝ (Fin P))} (hK : IsCompact K) (hKU : K ⊆ U)
      (α : Covector (EuclideanSpace ℝ (Fin P)) k), IntegrableOn (fun x => v x α) K μ := by
    intro P k U hU X μ v hrep K hK hKU α
    obtain ⟨W, hW, hcov⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_compactlyContainedOpen_exhaustion P U hU
    obtain ⟨i, hKi⟩ := hcov K hK hKU
    obtain ⟨hWo, hWc, hWU⟩ := hW i
    obtain ⟨χ, hχs, -, hχsupp, hχ1⟩ :=
      exists_contDiff_support_eq_eq_one_iff (n := ⊤) hWo hK.isClosed hKi
    let ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k := fun x => χ x • α
    have hωsmooth : IsSmoothForm ω := hχs.smul contDiff_const
    have hsuppω : Function.support ω ⊆ W i := by
      intro x hx
      rw [← hχsupp]
      intro h0
      apply hx
      simp [ω, h0]
    have htsupp : tsupport ω ⊆ closure (W i) := closure_mono hsuppω
    have hcpt : HasCompactSupport ω := hWc.of_isClosed_subset (isClosed_tsupport _) htsupp
    have hmem : ω ∈ TestFormOn U k := ⟨⟨hωsmooth, hcpt⟩, htsupp.trans hWU⟩
    have hint := (hrep ⟨ω, hmem⟩).1
    have hfun : (fun x => v x (((⟨ω, hmem⟩ : TestFormOn U k) : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) =
        fun x => χ x * v x α := by
      funext x
      change v x (χ x • α) = χ x * v x α
      rw [map_smul, smul_eq_mul]
    rw [hfun] at hint
    refine hint.integrableOn.congr_fun ?_ hK.measurableSet
    intro x hx
    simp [(hχ1 x).1 hx]
  have setInt : ∀ {P k : ℕ} {U : Set (EuclideanSpace ℝ (Fin P))} (hU : IsOpen U)
      {X : CurrentOn U k} {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin P))} {v₁ v₂ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k}
      (hrep₁ : IsMeasureRepresentation X μ₁ v₁) (hrep₂ : IsMeasureRepresentation X μ₂ v₂)
      {A : Set (EuclideanSpace ℝ (Fin P))} (hA : MeasurableSet A) (ω : TestFormOn U k),
      ∫ x in A, v₁ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ₁ =
        ∫ x in A, v₂ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ₂ := by
    intro P k U hU X μ₁ μ₂ v₁ v₂ hrep₁ hrep₂ A hA ω
    have hKc : IsCompact (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k)) := ω.2.1.2
    have hKU : tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ U := ω.2.2
    obtain ⟨W, hW, hcov⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_compactlyContainedOpen_exhaustion P U hU
    obtain ⟨i, hKi⟩ := hcov _ hKc hKU
    obtain ⟨hWo, hWc, hWU⟩ := hW i
    set O := W i with hO
    have hLm : MeasurableSet (closure O) := isClosed_closure.measurableSet
    let d : IncreasingMultiIndex k P → Covector (EuclideanSpace ℝ (Fin P)) k :=
      fun I => wedgeCovectors k (fun j => EuclideanSpace.proj (I j))
    let c : IncreasingMultiIndex k P → EuclideanSpace ℝ (Fin P) → ℝ :=
      fun I x => euclideanCovectorCoordinate ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) I
    have hcont_c : ∀ I, Continuous (c I) := by
      intro I
      have hω : Continuous (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) := ω.2.1.1.continuous
      exact (continuous_eval_const (fun j => EuclideanSpace.single (I j) (1 : ℝ))).comp hω
    have hc0 : ∀ I x, x ∉ O → c I x = 0 := by
      intro I x hx
      have h0 : (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (hKi h))
      simp [c, h0, euclideanCovectorCoordinate]
    have hbdd : ∀ I, ∃ B : ℝ, ∀ x, |A.indicator (c I) x| ≤ B := by
      intro I
      have hcs : HasCompactSupport (c I) := by
        apply HasCompactSupport.intro hKc
        intro x hx
        have h0 : (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [c, h0, euclideanCovectorCoordinate]
      obtain ⟨B, hB⟩ := (hcs.isCompact_range (hcont_c I)).isBounded.exists_norm_le
      refine ⟨max B 0, fun x => ?_⟩
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        exact (hB _ (mem_range_self x)).trans (le_max_left _ _)
      · rw [indicator_of_notMem hx]; simp
    have hcoord : ∀ I, ∫ x, A.indicator (c I) x * v₁ x (d I) ∂(μ₁.restrict (closure O)) =
        ∫ x, A.indicator (c I) x * v₂ x (d I) ∂(μ₂.restrict (closure O)) := by
      intro I
      have hg₁ : Integrable (fun x => v₁ x (d I)) (μ₁.restrict (closure O)) :=
        intOn hU hrep₁ hWc hWU (d I)
      have hg₂ : Integrable (fun x => v₂ x (d I)) (μ₂.restrict (closure O)) :=
        intOn hU hrep₂ hWc hWU (d I)
      have hsmooth : ∀ ψ : EuclideanSpace ℝ (Fin P) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ O → ∫ x, ψ x * v₁ x (d I) ∂(μ₁.restrict (closure O)) =
            ∫ x, ψ x * v₂ x (d I) ∂(μ₂.restrict (closure O)) := by
        intro ψ hψ hψc hψO
        let η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k := fun x => ψ x • d I
        have hηt : tsupport η ⊆ tsupport ψ := tsupport_smul_subset_left _ _
        have hmem : η ∈ TestFormOn U k :=
          ⟨⟨hψ.smul contDiff_const, hψc.smul_right⟩, hηt.trans (hψO.trans (subset_closure.trans hWU))⟩
        have e₁ := (hrep₁ ⟨η, hmem⟩).2
        have e₂ := (hrep₂ ⟨η, hmem⟩).2
        have hv : ∀ (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k) (x : EuclideanSpace ℝ (Fin P)),
            v x (((⟨η, hmem⟩ : TestFormOn U k) : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) = ψ x * v x (d I) := by
          intro v x
          change v x (ψ x • d I) = ψ x * v x (d I)
          rw [map_smul, smul_eq_mul]
        simp only [hv] at e₁ e₂
        have hoff : ∀ (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k) (μ : Measure (EuclideanSpace ℝ (Fin P))),
            ∫ x, ψ x * v x (d I) ∂(μ.restrict (closure O)) = ∫ x, ψ x * v x (d I) ∂μ := by
          intro v μ
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro x hx
          have : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (subset_closure (hψO h)))
          simp [this]
        rw [hoff v₁ μ₁, hoff v₂ μ₂, ← e₁, ← e₂]
      have hcont := DifferentialGeometry.Analysis.GeometricMeasure.Currents.integral_mul_eq_of_smooth_compactSupport_eq P (μ₁.restrict (closure O))
        (μ₂.restrict (closure O)) _ _ hg₁ hg₂ O hWo hsmooth
      refine DifferentialGeometry.Analysis.GeometricMeasure.Currents.integral_mul_eq_of_continuous_compactSupport_eq P (μ₁.restrict (closure O))
        (μ₂.restrict (closure O)) _ _ hg₁ hg₂ O hWo hcont (A.indicator (c I))
        (((hcont_c I).measurable).indicator hA) (hbdd I) ?_
      intro x hx
      by_cases hxA : x ∈ A
      · rw [indicator_of_mem hxA]; exact hc0 I x hx
      · rw [indicator_of_notMem hxA]
    have hexp : ∀ (μ : Measure (EuclideanSpace ℝ (Fin P))) (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k),
        IsMeasureRepresentation X μ v →
        ∫ x in A, v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ =
          ∑ I, ∫ x, A.indicator (c I) x * v x (d I) ∂(μ.restrict (closure O)) := by
      intro μ v hrep
      have hpt : ∀ x, A.indicator (fun x => v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) x =
          ∑ I, A.indicator (c I) x * v x (d I) := by
        intro x
        by_cases hxA : x ∈ A
        · rw [indicator_of_mem hxA]
          conv_lhs => rw [DifferentialGeometry.Analysis.GeometricMeasure.Currents.covector_eq_sum_euclideanCovectorCoordinate_smul_wedge P k
            ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x), map_sum]
          refine Finset.sum_congr rfl (fun I _ => ?_)
          rw [indicator_of_mem hxA, map_smul, smul_eq_mul]
        · rw [indicator_of_notMem hxA]
          simp [indicator_of_notMem hxA]
      have hterm : ∀ I, Integrable (fun x => A.indicator (c I) x * v x (d I)) (μ.restrict (closure O)) := by
        intro I
        obtain ⟨B, hB⟩ := hbdd I
        have hg : Integrable (fun x => v x (d I)) (μ.restrict (closure O)) :=
          intOn hU hrep hWc hWU (d I)
        refine hg.bdd_mul (c := B) ?_ ?_
        · exact (((hcont_c I).measurable).indicator hA).aestronglyMeasurable
        · exact Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hB x)
      rw [← integral_indicator hA]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closure O)]
      · simp_rw [hpt]
        exact integral_finsetSum _ (fun I _ => hterm I)
      · intro x hx
        have h0 : (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hx (subset_closure (hKi h)))
        simp [h0]
    rw [hexp μ₁ v₁ hrep₁, hexp μ₂ v₂ hrep₂]
    exact Finset.sum_congr rfl (fun I _ => hcoord I)
  have euclNormLe : ∀ {k : ℕ} (α : Covector (EuclideanSpace ℝ (Fin P)) k),
      euclideanCovectorNorm α ≤ Real.sqrt (Fintype.card (Fin k → Fin P)) * ‖α‖ := by
    intro k α
    unfold euclideanCovectorNorm
    rw [← Real.sqrt_sq (norm_nonneg α), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    calc ∑ I : Fin k → Fin P, (if StrictMono I then
          (α (fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i))) ^ 2 else 0)
        ≤ ∑ _I : Fin k → Fin P, ‖α‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro I _
          split_ifs
          · have h := α.le_opNorm (fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i))
            simp only [OrthonormalBasis.norm_eq_one, Finset.prod_const_one, mul_one] at h
            have h' : |α (fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i))| ≤ ‖α‖ := by
              simpa [Real.norm_eq_abs] using h
            have := sq_le_sq' (neg_le_of_abs_le h') (le_of_abs_le h')
            simpa using this
          · positivity
      _ = (Fintype.card (Fin k → Fin P) : ℝ) * ‖α‖ ^ 2 := by simp
  have hsmul : ∀ {k : ℕ} (t : ℝ) (α : Covector (EuclideanSpace ℝ (Fin P)) k),
      euclideanCovectorNorm (t • α) = |t| * euclideanCovectorNorm α := by
    intro k t α
    unfold euclideanCovectorNorm
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg t), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs
    · simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_pow]
    · simp
  have hbdd : ∀ {k : ℕ} (θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) k), ∃ C : ℝ,
      ∀ y, euclideanCovectorNorm ((θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) y) ≤ C := by
    intro k θ
    obtain ⟨C, hC⟩ := θ.property.1.1.continuous.bounded_above_of_compact_support θ.property.1.2
    exact ⟨Real.sqrt (Fintype.card (Fin k → Fin P)) * C, fun y =>
      (euclNormLe _).trans (mul_le_mul_of_nonneg_left (hC y) (Real.sqrt_nonneg _))⟩
  have habs : ∀ {k : ℕ} (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) k)
      (θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) k) (C : ℝ), X.mass ≠ ∞ →
      (∀ y, euclideanCovectorNorm ((θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) y) ≤ C) →
      |X θ| ≤ X.mass.toReal * C := by
    intro k X θ C hX hC
    refine DifferentialGeometry.Analysis.GeometricMeasure.Currents.abs_apply_le_of_massOn_le P k univ univ X θ X.mass.toReal C
      ENNReal.toReal_nonneg ?_ (subset_univ _) hC
    rw [ENNReal.ofReal_toReal hX]
    exact le_rfl
  have hzero_of_mass : ∀ {k : ℕ} (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) k),
      X.mass = 0 → X = 0 := by
    intro k X hX
    apply CurrentOn.ext
    intro θ
    obtain ⟨C, hC⟩ := hbdd θ
    have h := habs X θ C (by rw [hX]; exact ENNReal.zero_ne_top) hC
    rw [hX, ENNReal.toReal_zero, zero_mul] at h
    rw [CurrentOn.zero_apply]
    exact abs_nonpos_iff.1 h
  have hmass_zero : ∀ {k : ℕ} (W : Set (EuclideanSpace ℝ (Fin P))),
      (0 : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) k).massOn W = 0 := by
    intro k W
    apply le_antisymm ?_ bot_le
    apply sSup_le
    rintro _ ⟨θ, -, rfl⟩
    simp
  have hzeroRestr : ∀ {k : ℕ} (A : Set (EuclideanSpace ℝ (Fin P))) (B : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) k),
      IsRestriction (0 : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) k) A B → B = 0 := by
    intro k A B hB
    have h0 : IsRestriction (0 : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) k) A 0 :=
      ⟨hB.1, 0, 0, fun θ => ⟨integrable_zero_measure, by simp⟩, fun θ => by simp⟩
    exact hR1 P k univ isOpen_univ 0 A B 0 hB h0
  have hF2 : ∀ {k : ℕ} (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) k)
      (θ₁ θ₂ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) k) (N : Set (EuclideanSpace ℝ (Fin P))), IsOpen N →
      X.support ⊆ N → (∀ y ∈ N, (θ₁ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) y =
        (θ₂ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) y) → X θ₁ = X θ₂ := by
    intro k X θ₁ θ₂ N hN hsupp heq
    have hts : tsupport ((θ₁ - θ₂ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) k) :
        EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ Nᶜ := by
      refine closure_minimal (fun y hy hyN => hy ?_) hN.isClosed_compl
      change (θ₁ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) y - (θ₂ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) y = 0
      rw [heq y hyN, sub_self]
    have h := DifferentialGeometry.Analysis.GeometricMeasure.Currents.CurrentOn.apply_eq_zero_of_disjoint_support P k univ X (θ₁ - θ₂)
      (Disjoint.mono_left hts (disjoint_compl_left_iff_subset.2 hsupp))
    change X.toAlgebraicCurrent (θ₁ - θ₂) = 0 at h
    rw [map_sub X.toAlgebraicCurrent θ₁ θ₂] at h
    exact sub_eq_zero.1 h
  have pullSmooth : ∀ {k : ℕ} (Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)) (ω : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y => (ω (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) := by
    intro k Φ ω hΦ hω
    have hexp : (fun y => (ω (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) = fun y =>
        ∑ I : IncreasingMultiIndex k P, euclideanCovectorCoordinate
          ((ω (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) I •
            wedgeCovectors k (fun j => EuclideanSpace.proj (I j)) := by
      funext y
      exact DifferentialGeometry.Analysis.GeometricMeasure.Currents.covector_eq_sum_euclideanCovectorCoordinate_smul_wedge P k _
    rw [hexp]
    refine ContDiff.sum fun I _ => ?_
    suffices hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => euclideanCovectorCoordinate
        ((ω (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) I) from hc.smul contDiff_const
    have hD : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => fderiv ℝ Φ y) :=
      hΦ.fderiv_right (by simp)
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y =>
        ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
          (fun _ : Fin k => EuclideanSpace ℝ (Fin P)) (fun _ : Fin k => EuclideanSpace ℝ (Fin P)) ℝ (fun _ => fderiv ℝ Φ y)) :=
      (ContinuousMultilinearMap.contDiff _).comp (contDiff_pi.2 fun _ => hD)
    let L : Covector (EuclideanSpace ℝ (Fin P)) k →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin P)) ℝ :=
      ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => L (ω (Φ y))) :=
      L.contDiff.comp (hω.comp hΦ)
    have h3 := h1.clm_apply h2
    have h4 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin P)) ℝ
      (fun j => EuclideanSpace.single (I j) (1 : ℝ))).contDiff.comp h3
    convert h4 using 1
    funext y
    rfl
  have hcomp : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : EuclideanSpace ℝ (Fin P)) (r : ℝ), 0 < r →
      ∃ Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ ∧
        (∀ y ∈ ball x (2 * r), Φ =ᶠ[𝓝 y] id) ∧ (∀ y, Φ y ∈ ball x (3 * r)) ∧
        (∀ y, ‖fderiv ℝ Φ y‖ ≤ C) ∧ (∀ y, 3 * r < dist y x → Φ =ᶠ[𝓝 y] fun _ => x) := by
    let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin P)) := ⟨2, 3, by norm_num, by norm_num⟩
    let Φ₀ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) := fun z => b z • z
    have hΦ₀s : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ₀ := b.contDiff.smul contDiff_id
    have hΦ₀c : HasCompactSupport Φ₀ := b.hasCompactSupport.smul_right
    obtain ⟨C, hC⟩ := (hΦ₀s.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (HasCompactSupport.fderiv (𝕜 := ℝ) hΦ₀c)
    refine ⟨C, (norm_nonneg _).trans (hC 0), fun x r hr => ?_⟩
    let g : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) := fun y => r⁻¹ • (y - x)
    have hgc : Continuous g := (continuous_id.sub continuous_const).const_smul r⁻¹
    have hgs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
      (contDiff_id.sub contDiff_const).const_smul r⁻¹
    have hgn : ∀ y, ‖g y‖ = r⁻¹ * dist y x := by
      intro y
      simp only [g, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, dist_eq_norm]
    refine ⟨fun y => x + r • Φ₀ (g y), ?_, ?_, ?_, ?_, ?_⟩
    · exact contDiff_const.add ((hΦ₀s.comp hgs).const_smul r)
    · intro y hy
      have hgy : g y ∈ ball (0 : EuclideanSpace ℝ (Fin P)) 2 := by
        rw [mem_ball_zero_iff, hgn, inv_mul_lt_iff₀ hr]
        rw [mem_ball] at hy
        linarith
      filter_upwards [hgc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hgy)] with z hz
      have h1 : b (g z) = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hz)
      change x + r • (b (g z) • g z) = z
      rw [h1, one_smul]
      simp only [g, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      abel
    · intro y
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      have h3 : ‖Φ₀ (g y)‖ < 3 := by
        by_cases h0 : b (g y) = 0
        · simp [Φ₀, h0]
        · have hmem : g y ∈ ball (0 : EuclideanSpace ℝ (Fin P)) 3 := by
            have := b.support_eq
            rw [← this]
            exact h0
          simp only [Φ₀, norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
          calc b (g y) * ‖g y‖ ≤ 1 * ‖g y‖ :=
                mul_le_mul_of_nonneg_right b.le_one (norm_nonneg _)
            _ < 3 := by simpa using (mem_ball_zero_iff.1 hmem)
      nlinarith
    · intro y
      have h1 : HasFDerivAt g (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin P))) y :=
        ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).const_smul r⁻¹
      have h2 : HasFDerivAt (fun y => Φ₀ (g y))
          ((fderiv ℝ Φ₀ (g y)).comp (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin P)))) y :=
        ((hΦ₀s.differentiable (by simp)).differentiableAt (x := g y)).hasFDerivAt.comp y h1
      have h3 : HasFDerivAt (fun y => x + r • Φ₀ (g y))
          (r • (fderiv ℝ Φ₀ (g y)).comp (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin P)))) y :=
        (h2.const_smul r).const_add x
      have heq : r • (fderiv ℝ Φ₀ (g y)).comp (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin P))) =
          fderiv ℝ Φ₀ (g y) := by
        refine ContinuousLinearMap.ext fun v => ?_
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      rw [h3.fderiv, heq]
      exact hC _
    · intro y hy
      have hgy : g y ∈ {z : EuclideanSpace ℝ (Fin P) | 3 < ‖z‖} := by
        change 3 < ‖g y‖
        rw [hgn, lt_inv_mul_iff₀ hr]
        linarith
      filter_upwards [hgc.continuousAt.preimage_mem_nhds
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hgy)] with z hz
      have h0 : b (g z) = 0 := b.zero_of_le_dist (by
        rw [dist_zero_right]; exact le_of_lt hz)
      change x + r • (b (g z) • g z) = x
      rw [h0, zero_smul, smul_zero, add_zero]
  have hZD : ∀ Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) 0, IsIntegerMultiplicity Z →
      Z.mass < 1 → Z = 0 := by
    intro Z hZ hm
    classical
    obtain ⟨M, θ, ξ, htri, hθN, hZeq⟩ := hZ
    set ν : Measure (EuclideanSpace ℝ (Fin P)) := (μHE[0] : Measure (EuclideanSpace ℝ (Fin P))) with hν
    have hν0 : ν = μH[0] := MeasureTheory.Measure.euclideanHausdorffMeasure_zero
    have hsing : ∀ y : EuclideanSpace ℝ (Fin P), ν {y} = 1 := by
      intro y; rw [hν0]; exact Measure.hausdorffMeasure_zero_singleton y
    suffices hM : M = ∅ by
      apply CurrentOn.ext
      intro ω
      rw [hZeq ω]
      simp [rectifiableCurrentIntegral, hM]
    by_contra hne
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.2 hne
    have hθ1 : ∀ x ∈ M, 1 ≤ θ x := by
      intro x hx
      obtain ⟨k, hk⟩ := hθN x hx
      have hpos := htri.pos x hx
      rw [hk] at hpos ⊢
      have : k ≠ 0 := by rintro rfl; simp at hpos
      exact_mod_cast Nat.one_le_iff_ne_zero.2 this
    have hinfm : ∀ s : Set (EuclideanSpace ℝ (Fin P)), s.Infinite → ν s = ∞ := by
      intro s hs
      refine ENNReal.eq_top_of_forall_nnreal_le fun c => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge (c : ℝ)
      obtain ⟨F, hFs, hFc⟩ := hs.exists_subset_card_eq n
      calc (c : ℝ≥0∞) ≤ n := by exact_mod_cast hn
        _ = ∑ y ∈ F, ν {y} := by simp [hsing, hFc]
        _ = ν (⋃ y ∈ F, {y}) := (measure_biUnion_finset (fun a _ b _ hab => by
              simpa using hab) (fun y _ => measurableSet_singleton y)).symm
        _ ≤ ν s := measure_mono (Set.iUnion₂_subset fun y hy => Set.singleton_subset_iff.2 (hFs hy))
    have hfin : (M ∩ closedBall x₀ 1).Finite := by
      by_contra hinf
      have hint := htri.integrableOn (closedBall x₀ 1) (isCompact_closedBall _ _) (subset_univ _)
      have hnm : NullMeasurableSet (M ∩ closedBall x₀ 1) ν :=
        htri.nullMeasurableSet.inter measurableSet_closedBall.nullMeasurableSet
      have hle : ν (M ∩ closedBall x₀ 1) ≤ ∫⁻ x in M ∩ closedBall x₀ 1, ENNReal.ofReal (θ x) ∂ν := by
        rw [← setLIntegral_one]
        apply lintegral_mono_ae
        rw [ae_restrict_iff'₀ hnm]
        refine Eventually.of_forall fun x hx => ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hθ1 x hx.1)
      have hlt : ∫⁻ x in M ∩ closedBall x₀ 1, ENNReal.ofReal (θ x) ∂ν < ∞ := hint.lintegral_lt_top
      rw [hinfm _ hinf] at hle
      exact absurd (hle.trans_lt hlt) (lt_irrefl _)
    have hF : ((M ∩ closedBall x₀ 1) \ {x₀}).Finite := hfin.sdiff
    obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.1 hF.isClosed.isOpen_compl x₀ (by simp)
    set ρ := min ρ₀ 1 with hρ
    have hρpos : 0 < ρ := lt_min hρ₀ one_pos
    have hiso : ∀ y ∈ M, y ∈ ball x₀ ρ → y = x₀ := by
      intro y hyM hyb
      by_contra hne'
      have h1 : y ∈ ball x₀ ρ₀ := ball_subset_ball (min_le_left _ _) hyb
      have h2 : y ∈ closedBall x₀ 1 := ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hyb)
      exact hball h1 ⟨⟨hyM, h2⟩, hne'⟩
    let one0 : Covector (EuclideanSpace ℝ (Fin P)) 0 := ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin P)) (Fin 0) (1 : ℝ)
    have hor : ∃ τ : Fin 0 → EuclideanSpace ℝ (Fin P), Orthonormal ℝ τ ∧
        HasWeightedApproximateTangentSpaceAt 0 M θ x₀ (Submodule.span ℝ (range τ)) ∧
        (ξ x₀ = simpleNVector τ ∨ ξ x₀ = -simpleNVector τ) := by
      by_contra hcon
      have h := htri.orients
      rw [ae_iff] at h
      have hsub : ({x₀} : Set (EuclideanSpace ℝ (Fin P))) ⊆ {x | ¬∃ τ : Fin 0 → EuclideanSpace ℝ (Fin P), Orthonormal ℝ τ ∧
          HasWeightedApproximateTangentSpaceAt 0 M θ x (Submodule.span ℝ (range τ)) ∧
          (ξ x = simpleNVector τ ∨ ξ x = -simpleNVector τ)} := by
        intro z hz; rw [mem_singleton_iff] at hz; subst hz; exact hcon
      have h0 := measure_mono_null hsub h
      rw [Measure.restrict_apply (measurableSet_singleton x₀),
        (Set.singleton_subset_iff.2 hx₀ : ({x₀} : Set (EuclideanSpace ℝ (Fin P))) ⊆ M) |> Set.inter_eq_left.2,
        hsing] at h0
      exact one_ne_zero h0
    obtain ⟨τ, -, -, hτ⟩ := hor
    set s : ℝ := ξ x₀ one0 with hs
    have hs2 : s * s = 1 := by
      have h1 : simpleNVector τ one0 = 1 := by
        simp [one0, simpleNVector_apply]
      rcases hτ with h | h
      · rw [hs, h, h1]; norm_num
      · rw [hs, h]
        change -(simpleNVector τ one0) * -(simpleNVector τ one0) = 1
        rw [h1]; norm_num
    let φ : ContDiffBump x₀ := ⟨ρ / 2, ρ, by positivity, by linarith⟩
    let ωf : EuclideanForm (EuclideanSpace ℝ (Fin P)) 0 := fun y => (s * φ y) • one0
    have hωs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ωf :=
      (contDiff_const.mul φ.contDiff).smul contDiff_const
    have hωc : HasCompactSupport ωf := by
      have : HasCompactSupport (fun y => s * φ y) := φ.hasCompactSupport.mul_left
      exact this.smul_right
    let ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) 0 := ⟨ωf, ⟨hωs, hωc⟩, subset_univ _⟩
    have hval : Z ω = θ x₀ := by
      rw [hZeq ω]
      unfold rectifiableCurrentIntegral
      have hzero : ∀ y ∈ M \ {x₀}, θ y * ξ y (ωf y) = 0 := by
        intro y hy
        have hyb : y ∉ ball x₀ ρ := fun hb => hy.2 (hiso y hy.1 hb)
        have h0 : φ y = 0 := by
          by_contra h
          have : y ∈ Function.support φ := h
          rw [φ.support_eq] at this
          exact hyb this
        simp [ωf, h0]
      change ∫ x in M, θ x * ξ x (ωf x) ∂ν = θ x₀
      rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero htri.nullMeasurableSet
        (Set.singleton_subset_iff.2 hx₀) (Eventually.of_forall hzero), integral_singleton]
      have hφ1 : φ x₀ = 1 := φ.one_of_mem_closedBall (mem_closedBall_self (by positivity))
      have hsing' : (μHE[0] : Measure (EuclideanSpace ℝ (Fin P))) {x₀} = 1 := hsing x₀
      simp only [measureReal_def, hsing', ENNReal.toReal_one, ωf, hφ1, mul_one, map_smul,
        smul_eq_mul, one_mul]
      rw [← hs, hs2, mul_one]
    have hnorm1 : euclideanCovectorNorm one0 = 1 := by
      unfold euclideanCovectorNorm
      have hsm : ∀ I : Fin 0 → Fin P, StrictMono I := fun I a => a.elim0
      simp [hsm, one0]
    have hsmul : ∀ (t : ℝ) (α : Covector (EuclideanSpace ℝ (Fin P)) 0),
        euclideanCovectorNorm (t • α) = |t| * euclideanCovectorNorm α := by
      intro t α
      unfold euclideanCovectorNorm
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg t), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun I _ => ?_
      split_ifs
      · simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_pow]
      · simp
    have hadm : ω ∈ massAdmissibleOn (univ : Set (EuclideanSpace ℝ (Fin P))) 0 univ := by
      refine ⟨subset_univ _, fun y => ?_⟩
      change euclideanCovectorNorm ((s * φ y) • one0) ≤ 1
      rw [hsmul, hnorm1, mul_one, abs_mul]
      have habs : |s| = 1 := by
        have := hs2
        nlinarith [abs_mul_abs_self s, abs_nonneg s]
      rw [habs, one_mul, abs_of_nonneg φ.nonneg]
      exact φ.le_one
    have hle := Z.le_massOn hadm
    rw [hval] at hle
    have : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (θ x₀) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hθ1 x₀ hx₀)
    exact absurd (this.trans hle) (not_le.2 hm)
  set Λ : ℝ≥0∞ := ⨆ j, (Tj j).mass with hΛdef
  have hTb : T.boundary = 0 := by
    apply CurrentOn.ext
    intro θ
    have h1 := hconv.boundary θ
    have h2 : (fun j => (Tj j).boundary θ) = fun _ => (0 : ℝ) := by
      funext j; rw [hTbd j]; rfl
    rw [h2] at h1
    rw [CurrentOn.zero_apply]
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hTmass : T.mass ≤ Λ :=
    (hconv.massOn_le_liminf univ).trans (le_trans liminf_le_limsup limsup_le_iSup)
  have hTfinW : ∀ W, IsCompactlyContainedOpen W (univ : Set (EuclideanSpace ℝ (Fin P))) → T.massOn W < ∞ :=
    fun W _ => (T.massOn_mono (subset_univ W)).trans_lt (hTmass.trans_lt hΛ)
  obtain ⟨μ, hμ, hμres, hμmass⟩ := hR2 P (m + 1) univ isOpen_univ T hTfinW
  refine ⟨μ, hμ, ?_⟩
  obtain ⟨S₀, hS₀⟩ := hμres univ MeasurableSet.univ
  obtain ⟨μ', v', hrep, -⟩ := hS₀.2
  have hresval : ∀ (A : Set (EuclideanSpace ℝ (Fin P))) (R : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)),
      IsRestriction T A R → ∀ θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
        R θ = ∫ y in A, v' y ((θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ∂μ' := by
    intro A R hR θ
    obtain ⟨hA, μ₁, v₁, hrep₁, hR₁⟩ := hR
    rw [hR₁ θ]
    exact setInt isOpen_univ hrep₁ hrep hA θ
  have hS₀T : S₀ = T := by
    apply CurrentOn.ext
    intro θ
    rw [hresval univ S₀ hS₀ θ, Measure.restrict_univ]
    exact ((hrep θ).2).symm
  have hμuniv : μ univ = T.mass := by
    have h := hμmass univ S₀ hS₀ univ isOpen_univ (subset_univ _)
    rw [hS₀T, inter_univ] at h
    exact h.symm
  have hμfin : μ univ < ∞ := hμuniv ▸ (hTmass.trans_lt hΛ)
  have : IsFiniteMeasure μ := ⟨hμfin⟩
  have hresmass : ∀ (A : Set (EuclideanSpace ℝ (Fin P))) (R : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)),
      IsRestriction T A R → R.mass = μ A := by
    intro A R hR
    have h := hμmass A R hR univ isOpen_univ (subset_univ _)
    rw [univ_inter] at h
    exact h
  have hballSet : ∀ (x : EuclideanSpace ℝ (Fin P)) (r : ℝ),
      {y | y ∈ (univ : Set (EuclideanSpace ℝ (Fin P))) ∧ dist y x < r} = ball x r := by
    intro x r; ext y; simp [mem_ball]
  choose AB hAB using fun (x : EuclideanSpace ℝ (Fin P)) (r : ℝ) =>
    hμres {y | y ∈ (univ : Set (EuclideanSpace ℝ (Fin P))) ∧ dist y x < r} (by rw [hballSet]; exact measurableSet_ball)
  have hd1 : ∀ x : EuclideanSpace ℝ (Fin P), LipschitzOnWith 1 (fun y => dist y x) (univ : Set (EuclideanSpace ℝ (Fin P))) :=
    fun x => (LipschitzWith.dist_left x).lipschitzOnWith
  have hdder : ∀ x : EuclideanSpace ℝ (Fin P), ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin P))), y ∈ (univ : Set (EuclideanSpace ℝ (Fin P))) →
      ‖fderiv ℝ (fun y => dist y x) y‖₊ ≤ (1 : ℝ≥0) := by
    intro x
    refine Eventually.of_forall fun y _ => ?_
    have h := norm_fderiv_le_of_lipschitz ℝ (LipschitzWith.dist_left x) (x₀ := y)
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact_mod_cast h
  have hTfin2 : ∀ W, IsCompactlyContainedOpen W (univ : Set (EuclideanSpace ℝ (Fin P))) →
      T.massOn W < ∞ ∧ T.boundary.massOn W < ∞ :=
    fun W hW => ⟨hTfinW W hW, by rw [hTb, hmass_zero]; exact ENNReal.zero_lt_top⟩
  choose S hSsl hSsupp hSim hSint using fun x : EuclideanSpace ℝ (Fin P) =>
    hSlice P m univ isOpen_univ T hTfin2 (fun y => dist y x) 1 (hd1 x)
  have hSeq : ∀ (x : EuclideanSpace ℝ (Fin P)) (r : ℝ), S x r = (AB x r).boundary := by
    intro x r
    obtain ⟨A, B, hA, hB, hSAB⟩ := hSsl x r
    have hB' : IsRestriction (0 : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) m)
        {y | y ∈ (univ : Set (EuclideanSpace ℝ (Fin P))) ∧ dist y x < r} B := by rw [← hTb]; exact hB
    have hB0 : B = 0 := hzeroRestr _ B hB'
    have hAA : A = AB x r := hR1 P (m + 1) univ isOpen_univ T _ A (AB x r) hA (hAB x r)
    apply CurrentOn.ext
    intro θ
    rw [hSAB θ, hB0, hAA, CurrentOn.zero_apply, sub_zero]
  have hsph : ∀ x : EuclideanSpace ℝ (Fin P), ∀ᵐ r ∂(volume : Measure ℝ), μ (sphere x r) = 0 := by
    intro x
    have hc : {r : ℝ | 0 < μ (sphere x r)}.Countable :=
      Measure.countable_meas_pos_of_disjoint_iUnion (fun r => isClosed_sphere.measurableSet)
        (fun r₁ r₂ h => Set.disjoint_left.2 fun y h1 h2 => h (by
          rw [mem_sphere] at h1 h2; rw [← h1, ← h2]))
    filter_upwards [hc.ae_notMem volume] with r hr
    simpa [pos_iff_ne_zero] using hr
  have hdm : ∀ x : EuclideanSpace ℝ (Fin P), Measurable (fun y : EuclideanSpace ℝ (Fin P) => dist y x) :=
    fun x => (continuous_id.dist continuous_const).measurable
  have hB3 : ∀ x : EuclideanSpace ℝ (Fin P), ∀ᵐ r ∂(volume : Measure ℝ), 0 < r → IsIntegerMultiplicity (S x r) := by
    intro x
    have hTjmass : ∀ j, (Tj j).mass ≤ Λ := fun j => le_iSup (fun j => (Tj j).mass) j
    have hTjfin : ∀ j W, IsCompactlyContainedOpen W (univ : Set (EuclideanSpace ℝ (Fin P))) →
        (Tj j).massOn W < ∞ ∧ (Tj j).boundary.massOn W < ∞ := fun j W _ =>
      ⟨((Tj j).massOn_mono (subset_univ W)).trans_lt ((hTjmass j).trans_lt hΛ),
        by rw [hTbd j, hmass_zero]; exact ENNReal.zero_lt_top⟩
    choose Sj hSjsl hSjsupp hSjim hSjint using fun j =>
      hSlice P m univ isOpen_univ (Tj j) (hTjfin j) (fun y => dist y x) 1 (hd1 x)
    have hTjres : ∀ j (A : Set (EuclideanSpace ℝ (Fin P))), MeasurableSet A →
        ∃ R : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1), IsRestriction (Tj j) A R ∧
          R.mass ≤ Λ := by
      intro j A hA
      obtain ⟨μj, -, hμjres, hμjmass⟩ :=
        hR2 P (m + 1) univ isOpen_univ (Tj j) (fun W hW => (hTjfin j W hW).1)
      obtain ⟨R, hR⟩ := hμjres A hA
      obtain ⟨S₁, hS₁⟩ := hμjres univ MeasurableSet.univ
      have hS₁T : S₁ = Tj j := by
        apply CurrentOn.ext
        intro θ
        obtain ⟨μ₁, v₁, hrep₁, hS₁v⟩ := hS₁.2
        rw [hS₁v θ, Measure.restrict_univ]
        exact ((hrep₁ θ).2).symm
      refine ⟨R, hR, ?_⟩
      have h1 := hμjmass A R hR univ isOpen_univ (subset_univ _)
      have h2 := hμjmass univ S₁ hS₁ univ isOpen_univ (subset_univ _)
      rw [hS₁T] at h2
      calc R.mass = μj (univ ∩ A) := h1
        _ ≤ μj (univ ∩ univ) := measure_mono (inter_subset_inter_right _ (subset_univ _))
        _ = (Tj j).mass := h2.symm
        _ ≤ Λ := hTjmass j
    have hSjeq : ∀ j t, ∃ A : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
        IsRestriction (Tj j) {y | y ∈ (univ : Set (EuclideanSpace ℝ (Fin P))) ∧ dist y x < t} A ∧
          Sj j t = A.boundary := by
      intro j t
      obtain ⟨A, B, hA, hB, hSAB⟩ := hSjsl j t
      have hB' : IsRestriction (0 : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) m)
          {y | y ∈ (univ : Set (EuclideanSpace ℝ (Fin P))) ∧ dist y x < t} B := by rw [← hTbd j]; exact hB
      have hB0 := hzeroRestr _ B hB'
      refine ⟨A, hA, ?_⟩
      apply CurrentOn.ext
      intro θ
      rw [hSAB θ, hB0, CurrentOn.zero_apply, sub_zero]
    choose Aj hAj hSjA using hSjeq
    have key : ∀ Nn : ℕ, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo (0 : ℝ) ((Nn : ℝ) + 1) →
        IsIntegerMultiplicity (S x t) := by
      intro Nn
      have hWfin : (⨆ j, (Tj j).massOn (ball x ((Nn : ℝ) + 2))) < ∞ :=
        (iSup_mono fun j => (Tj j).massOn_mono (subset_univ _)).trans_lt hΛ
      obtain ⟨ψ, Ex, hψ, hEx, hlim⟩ := restriction_weak_limit_apply P (m + 1) univ isOpen_univ Tj T
        (ball x ((Nn : ℝ) + 2)) (fun y => dist y x) hconv isOpen_ball (subset_univ _) hWfin
        (continuous_id.dist continuous_const).continuousOn
      have hgj : ∀ j, ∃ g : ℝ → ℝ≥0∞, Measurable g ∧
          (∀ t ∈ Ioo (0 : ℝ) ((Nn : ℝ) + 1), (Sj j t).mass ≤ g t) ∧
          ∫⁻ t in Ioo (0 : ℝ) ((Nn : ℝ) + 1), g t ≤ Λ := by
        intro j
        obtain ⟨R, hR, hRm⟩ := hTjres j
          {y | y ∈ (univ : Set (EuclideanSpace ℝ (Fin P))) ∧ 0 < dist y x ∧ dist y x < (Nn : ℝ) + 1}
          (MeasurableSet.univ.inter ((measurableSet_lt measurable_const (hdm x)).inter
            (measurableSet_lt (hdm x) measurable_const)))
        obtain ⟨g, hg, hgle, hgint⟩ := hSjint j univ isOpen_univ (subset_refl _) 1 (hdder x) 0
          ((Nn : ℝ) + 1) (by positivity) R hR
        refine ⟨g, hg, hgle, hgint.trans ?_⟩
        rw [ENNReal.coe_one, one_mul]
        exact hRm
      choose g hgm hgle hgint using hgj
      set h : ℝ → ℝ≥0∞ := fun t => liminf (fun j => g (ψ j) t) atTop with hh
      have hhm : Measurable h := Measurable.liminf fun j => hgm (ψ j)
      have hhint : ∫⁻ t in Ioo (0 : ℝ) ((Nn : ℝ) + 1), h t ≤ Λ :=
        (lintegral_liminf_le fun j => hgm (ψ j)).trans
          (liminf_le_of_frequently_le' (Frequently.of_forall fun j => hgint (ψ j)))
      have hhfin : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) ((Nn : ℝ) + 1))), h t < ∞ :=
        ae_lt_top hhm (ne_top_of_le_ne_top hΛ.ne hhint)
      rw [ae_restrict_iff' measurableSet_Ioo] at hhfin
      have him : ∀ᵐ t ∂(volume : Measure ℝ), ∀ j, IsIntegerMultiplicity (Sj (ψ j) t) :=
        ae_all_iff.2 fun j => hSjim (ψ j) (hTim (ψ j))
      filter_upwards [hhfin, him, hEx.ae_notMem volume] with t ht1 ht2 ht3 htI
      have hht := ht1 htI
      obtain ⟨-, hK⟩ := hlim t ht3 (fun j => Aj (ψ j) t) (AB x t) (fun j => hAj (ψ j) t) (hAB x t)
      have hconvA : WeaklyConvergesOn (fun j => Aj (ψ j) t) (AB x t) :=
        hK (closedBall x t) (isCompact_closedBall x t)
          (closedBall_subset_ball (by linarith [htI.2])) (fun y hy => by
            simpa [mem_closedBall] using hy.2)
      have hfreq : ∃ᶠ j in atTop, g (ψ j) t < h t + 1 :=
        frequently_lt_of_liminf_lt (by isBoundedDefault)
          (ENNReal.lt_add_right hht.ne one_ne_zero)
      obtain ⟨σ, hσ, hσg⟩ := extraction_of_frequently_atTop hfreq
      have hmassσ : (⨆ j, (Aj (ψ (σ j)) t).boundary.mass) < ∞ := by
        refine lt_of_le_of_lt (iSup_le fun j => ?_) (ENNReal.add_lt_top.2 ⟨hht, ENNReal.one_lt_top⟩)
        rw [← hSjA]
        exact (hgle (ψ (σ j)) t htI).trans (hσg j).le
      have hconvσ : WeaklyConvergesOn (fun j => (Aj (ψ (σ j)) t).boundary) (AB x t).boundary :=
        fun θ => (hconvA.boundary θ).comp hσ.tendsto_atTop
      have him' := hBLI (fun j => Aj (ψ (σ j)) t) (AB x t)
        (fun j => by rw [← hSjA]; exact ht2 (σ j)) hmassσ hconvσ
      rw [hSeq]
      exact him'
    have hall := ae_all_iff.2 key
    filter_upwards [hall] with t ht htpos
    obtain ⟨Nn, hNn⟩ := exists_nat_gt t
    exact ht Nn ⟨htpos, by linarith⟩
  set F : EuclideanSpace ℝ (Fin P) → ℝ → ℝ := fun x r => (μ (ball x r)).toReal ^ (((m + 1 : ℕ) : ℝ)⁻¹) with hFdef
  have hC : ∀ (x : EuclideanSpace ℝ (Fin P)) (κ δ : ℝ), 0 < κ → 0 < δ →
      (μ (ball x δ)).toReal < (κ * δ / (4 * 2 ^ m * ((m : ℝ) + 1))) ^ (m + 1) →
      ∃ r ∈ Ioo 0 δ, IsIntegerMultiplicity (S x r) ∧ μ (sphere x r) = 0 ∧
        (S x r).mass ≤ ENNReal.ofReal (κ * F x r ^ m) := by
    intro x κ δ hκ hδ hsmall
    by_contra hcon
    push Not at hcon
    have hgood : ∀ᵐ t ∂(volume : Measure ℝ), 0 < t →
        IsIntegerMultiplicity (S x t) ∧ μ (sphere x t) = 0 := by
      filter_upwards [hB3 x, hsph x] with t h1 h2 ht using ⟨h1 ht, h2⟩
    set f : ℝ → ℝ := fun r => (μ (ball x r)).toReal with hf
    have hfnn : ∀ r, 0 ≤ f r := fun r => ENNReal.toReal_nonneg
    have hfmono : Monotone f := fun r₁ r₂ h =>
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (ball_subset_ball h))
    have hFmono : Monotone (F x) := fun r₁ r₂ h =>
      Real.rpow_le_rpow (hfnn r₁) (hfmono h) (by positivity)
    have hFnn : ∀ r, 0 ≤ F x r := fun r => Real.rpow_nonneg (hfnn r) _
    have hFpow : ∀ r, F x r ^ (m + 1) = f r := fun r =>
      Real.rpow_inv_natCast_pow (hfnn r) (Nat.succ_ne_zero m)
    have hFpos : ∀ t ∈ Ioo 0 δ, 0 < F x t := by
      intro t₀ ht₀
      by_contra hle
      have hF0 : F x t₀ = 0 := le_antisymm (not_lt.1 hle) (hFnn t₀)
      have hex : ∃ t ∈ Ioo 0 t₀, IsIntegerMultiplicity (S x t) ∧ μ (sphere x t) = 0 := by
        by_contra hno
        push Not at hno
        have h1 : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Ioo 0 t₀ := by
          filter_upwards [hgood] with t ht htI
          obtain ⟨h1, h2⟩ := ht htI.1
          exact hno t htI h1 h2
        have h2 := measure_eq_zero_iff_ae_notMem.2 h1
        rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at h2
        linarith [ht₀.1]
      obtain ⟨t, ht, him, hsp⟩ := hex
      have hft : f t = 0 := by
        have h1 : f t ≤ f t₀ := hfmono ht.2.le
        have h0 : f t₀ = 0 := by rw [← hFpow t₀, hF0]; simp
        linarith [hfnn t]
      have hμt : μ (ball x t) = 0 := by
        rcases (ENNReal.toReal_eq_zero_iff _).1 hft with h | h
        · exact h
        · exact absurd h (measure_ne_top μ _)
      have hA0 : AB x t = 0 := by
        apply hzero_of_mass
        rw [hresmass _ _ (hAB x t), hballSet]
        exact hμt
      have hS0 : S x t = 0 := by
        rw [hSeq, hA0]
        apply CurrentOn.ext
        intro θ
        rfl
      have h1 := hcon t ⟨ht.1, ht.2.trans ht₀.2⟩ him hsp
      have h2 : (S x t).mass = 0 := by rw [hS0]; exact hmass_zero univ
      rw [h2] at h1
      exact absurd h1 (not_lt.2 bot_le)
    have hC2 : ∀ a b, 0 < a → a < b → b < δ → κ * (b - a) * F x a ^ m ≤ f b - f a := by
      intro a b ha hab hbδ
      have hmeasab : MeasurableSet
          {y | y ∈ (univ : Set (EuclideanSpace ℝ (Fin P))) ∧ a < dist y x ∧ dist y x < b} :=
        MeasurableSet.univ.inter ((measurableSet_lt measurable_const (hdm x)).inter
          (measurableSet_lt (hdm x) measurable_const))
      obtain ⟨R, hR⟩ := hμres _ hmeasab
      obtain ⟨g, hg, hgle, hgint⟩ := hSint x univ isOpen_univ (subset_refl _) 1 (hdder x) a b hab R hR
      have hRm : R.massOn univ ≤ μ (ball x b) - μ (ball x a) := by
        have h := hμmass _ R hR univ isOpen_univ (subset_univ _)
        rw [h, ← measure_sdiff (ball_subset_ball hab.le) measurableSet_ball.nullMeasurableSet
          (measure_ne_top μ _)]
        apply measure_mono
        rintro y ⟨-, -, hy1, hy2⟩
        exact ⟨mem_ball.2 hy2, fun h => (not_lt.2 hy1.le) (mem_ball.1 h)⟩
      have hlow : ENNReal.ofReal (κ * F x a ^ m) * volume (Ioo a b) ≤ ∫⁻ t in Ioo a b, g t := by
        rw [← setLIntegral_const]
        refine lintegral_mono_ae ?_
        rw [ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [hgood] with t ht htI
        obtain ⟨him, hsp⟩ := ht (ha.trans htI.1)
        have h1 := hcon t ⟨ha.trans htI.1, htI.2.trans hbδ⟩ him hsp
        have h2 : (S x t).mass ≤ g t := hgle t htI
        have h3 : ENNReal.ofReal (κ * F x a ^ m) ≤ ENNReal.ofReal (κ * F x t ^ m) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (hFnn a) (hFmono htI.1.le) m) hκ.le)
        exact h3.trans (h1.le.trans h2)
      have htot : ENNReal.ofReal (κ * F x a ^ m * (b - a)) ≤ μ (ball x b) - μ (ball x a) := by
        rw [ENNReal.ofReal_mul (by positivity), ← Real.volume_Ioo]
        refine hlow.trans (hgint.trans ?_)
        rw [ENNReal.coe_one, one_mul]
        exact hRm
      have hfin : μ (ball x b) - μ (ball x a) ≠ ∞ :=
        ne_top_of_le_ne_top (measure_ne_top μ (ball x b)) tsub_le_self
      have h := (ENNReal.ofReal_le_iff_le_toReal hfin).1 htot
      rw [ENNReal.toReal_sub_of_le (measure_mono (ball_subset_ball hab.le)) (measure_ne_top μ _)] at h
      calc κ * (b - a) * F x a ^ m = κ * F x a ^ m * (b - a) := by ring
        _ ≤ f b - f a := h
    set c : ℝ := κ / (2 ^ m * ((m : ℝ) + 1)) with hc
    have hcpos : 0 < c := by positivity
    have hstep : ∀ a s, 0 < a → 0 < s → a + s < δ → c * s ≤ F x a →
        F x a + c * s ≤ F x (a + s) := by
      intro a s ha hs hasδ hcs
      have hA := hFpos a ⟨ha, by linarith⟩
      have hAB : F x a ≤ F x (a + s) := hFmono (by linarith)
      by_cases h2 : F x (a + s) ≤ 2 * F x a
      · have h1 := hC2 a (a + s) ha (by linarith) hasδ
        rw [← hFpow, ← hFpow] at h1
        have hgeo : F x (a + s) ^ (m + 1) - F x a ^ (m + 1) ≤
            ((m : ℝ) + 1) * F x (a + s) ^ m * (F x (a + s) - F x a) := by
          rw [← geom_sum₂_mul]
          apply mul_le_mul_of_nonneg_right _ (sub_nonneg.2 hAB)
          calc ∑ i ∈ Finset.range (m + 1), F x (a + s) ^ i * F x a ^ (m + 1 - 1 - i)
              ≤ ∑ _i ∈ Finset.range (m + 1), F x (a + s) ^ m := by
                apply Finset.sum_le_sum
                intro i hi
                have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
                calc F x (a + s) ^ i * F x a ^ (m + 1 - 1 - i)
                    ≤ F x (a + s) ^ i * F x (a + s) ^ (m + 1 - 1 - i) :=
                      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le hAB _)
                        (pow_nonneg (hA.le.trans hAB) _)
                  _ = F x (a + s) ^ m := by rw [← pow_add]; congr 1; omega
            _ = ((m : ℝ) + 1) * F x (a + s) ^ m := by simp
        have hBm : F x (a + s) ^ m ≤ 2 ^ m * F x a ^ m := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (hA.le.trans hAB) h2 m
        have hApos : 0 < F x a ^ m := pow_pos hA m
        have hkey : κ * s * F x a ^ m ≤
            (((m : ℝ) + 1) * 2 ^ m * (F x (a + s) - F x a)) * F x a ^ m := by
          calc κ * s * F x a ^ m = κ * (a + s - a) * F x a ^ m := by ring
            _ ≤ F x (a + s) ^ (m + 1) - F x a ^ (m + 1) := h1
            _ ≤ ((m : ℝ) + 1) * F x (a + s) ^ m * (F x (a + s) - F x a) := hgeo
            _ ≤ ((m : ℝ) + 1) * (2 ^ m * F x a ^ m) * (F x (a + s) - F x a) := by
                apply mul_le_mul_of_nonneg_right _ (sub_nonneg.2 hAB)
                exact mul_le_mul_of_nonneg_left hBm (by positivity)
            _ = (((m : ℝ) + 1) * 2 ^ m * (F x (a + s) - F x a)) * F x a ^ m := by ring
        have hks : κ * s ≤ ((m : ℝ) + 1) * 2 ^ m * (F x (a + s) - F x a) :=
          le_of_mul_le_mul_right hkey hApos
        have : c * s ≤ F x (a + s) - F x a := by
          rw [hc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          linarith
        linarith
      · push Not at h2
        linarith
    have hiter : ∀ (a₀ σ : ℝ), 0 < a₀ → 0 < σ → c * σ ≤ F x a₀ → ∀ k : ℕ,
        a₀ + k * σ < δ → F x a₀ + c * (k * σ) ≤ F x (a₀ + k * σ) := by
      intro a₀ σ ha₀ hσ hcσ k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        push_cast at hk
        have hk' : a₀ + k * σ < δ := by nlinarith
        have ih' := ih hk'
        have hstep' := hstep (a₀ + k * σ) σ (by positivity) hσ (by linarith)
          (hcσ.trans (hFmono (by nlinarith)))
        push_cast
        calc F x a₀ + c * ((k + 1) * σ) = (F x a₀ + c * (k * σ)) + c * σ := by ring
          _ ≤ F x (a₀ + k * σ) + c * σ := by linarith
          _ ≤ F x (a₀ + k * σ + σ) := hstep'
          _ = F x (a₀ + (k + 1) * σ) := by ring_nf
    have hF34 : c * δ / 4 ≤ F x (3 * δ / 4) := by
      have ha₀ : (0 : ℝ) < δ / 4 := by positivity
      have hFa₀ := hFpos (δ / 4) ⟨ha₀, by linarith⟩
      by_cases hbig : c * δ / 4 ≤ F x (δ / 4)
      · exact hbig.trans (hFmono (by linarith))
      · push Not at hbig
        set σ := F x (δ / 4) / c with hσdef
        have hσpos : 0 < σ := div_pos hFa₀ hcpos
        have hσlt : σ < δ / 4 := by
          rw [hσdef, div_lt_iff₀ hcpos]; linarith
        have hcσ : c * σ ≤ F x (δ / 4) := by
          rw [hσdef, mul_div_cancel₀ _ hcpos.ne']
        set k := ⌊(δ / 2) / σ⌋₊ with hkdef
        have hk1 : (k : ℝ) * σ ≤ δ / 2 := by
          have := Nat.floor_le (div_nonneg (by positivity : (0 : ℝ) ≤ δ / 2) hσpos.le)
          rw [← hkdef, le_div_iff₀ hσpos] at this
          exact this
        have hk2 : δ / 2 < ((k : ℝ) + 1) * σ := by
          have := Nat.lt_floor_add_one ((δ / 2) / σ)
          rw [← hkdef, div_lt_iff₀ hσpos] at this
          exact this
        have h := hiter (δ / 4) σ ha₀ hσpos hcσ k (by linarith)
        calc c * δ / 4 ≤ c * (k * σ) := by nlinarith
          _ ≤ F x (δ / 4) + c * (k * σ) := by linarith [hFnn (δ / 4)]
          _ ≤ F x (δ / 4 + k * σ) := h
          _ ≤ F x (3 * δ / 4) := hFmono (by linarith)
    have hfδ : (c * δ / 4) ^ (m + 1) ≤ f δ := by
      calc (c * δ / 4) ^ (m + 1) ≤ F x (3 * δ / 4) ^ (m + 1) :=
            pow_le_pow_left₀ (by positivity) hF34 _
        _ = f (3 * δ / 4) := hFpow _
        _ ≤ f δ := hfmono (by linarith)
    have hceq : c * δ / 4 = κ * δ / (4 * 2 ^ m * ((m : ℝ) + 1)) := by
      rw [hc, div_mul_eq_mul_div, div_div]
      congr 1
      ring
    rw [hceq] at hfδ
    exact absurd hsmall (not_lt.2 hfδ)
  have hIsoP : ∀ m' : ℕ, m = m' + 1 → ∃ c₁ : ℝ≥0,
      ∀ Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m' + 1),
      IsIntegerMultiplicity Z → IsCompact Z.support → Z.boundary = 0 →
      ∃ R : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m' + 2), IsIntegerMultiplicity R ∧
        IsCompact R.support ∧ R.boundary = Z ∧
        R.mass ^ (((m' + 1 : ℕ) : ℝ) / ((m' + 2 : ℕ) : ℝ)) ≤ c₁ * Z.mass := by
    intro m' hm'
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, P = m' + 2 + ℓ := ⟨P - (m' + 2), by omega⟩
    subst hℓ
    exact hIso m' ℓ (by omega)
  have hD := positive_density_filling P m μ S AB F (fun x r => by rw [hFdef]) (fun x r y hy => (hSsupp x r hy).2) hSeq hIsoP hcomp hF2 hZD hmass_zero
  obtain ⟨κ, hκ, hDκ⟩ := hD
  exact positive_density_final P m μ T S AB F κ hκ hDκ euclNormLe hμuniv hμres hAB μ' v' hresval hresmass hsmul habs hC hrep hballSet

theorem isIntegerMultiplicity_of_weaklyConvergesOn_isIntegral :
  ∀ (P m : ℕ) (U : Set (Eucl P)), IsOpen U →
    ∀ (Tj : ℕ → CurrentOn U (m + 1)) (T : CurrentOn U (m + 1)),
      (∀ j, CurrentOn.IsIntegral (Tj j)) →
      (∀ W, IsCompactlyContainedOpen W U →
        (⨆ j, ((Tj j).massOn W + (Tj j).boundary.massOn W)) < ∞) →
      WeaklyConvergesOn Tj T → CurrentOn.IsIntegerMultiplicity T := by
  have hIM_of_eq_zero : ∀ {P k : ℕ} {U : Set (Eucl P)} (X : CurrentOn U k),
      (∀ ω, X ω = 0) → CurrentOn.IsIntegerMultiplicity X := by
    intro P k U X hX
    refine ⟨∅, fun _ => 1, fun _ => 0,
      { subset := empty_subset U
        nullMeasurableSet := nullMeasurableSet_empty
        countablyRectifiable :=
          countablyRectifiable_of_measure_zero measure_empty
        pos := fun x hx => absurd hx (notMem_empty x)
        integrableOn := fun K _ _ => by simp
        aestronglyMeasurable := aestronglyMeasurable_const
        orients := by simp }, fun x hx => absurd hx (notMem_empty x), fun ω => ?_⟩
    simp [rectifiableCurrentIntegral, hX ω]
  have hmassOn_zero : ∀ {P k : ℕ} {U : Set (Eucl P)} (W : Set (Eucl P)),
      (0 : CurrentOn U k).massOn W = 0 := by
    intro P k U W
    refine le_antisymm (sSup_le ?_) bot_le
    rintro r ⟨ω, -, rfl⟩
    simp
  intro P
  have step : ∀ m : ℕ,
      (∀ (Yj : ℕ → CurrentOn (univ : Set (Eucl P)) (m + 1))
        (Y : CurrentOn (univ : Set (Eucl P)) (m + 1)),
        (∀ j, CurrentOn.IsIntegerMultiplicity (Yj j).boundary) → (⨆ j, (Yj j).boundary.mass) < ∞ →
        WeaklyConvergesOn (fun j => (Yj j).boundary) Y.boundary →
        CurrentOn.IsIntegerMultiplicity Y.boundary) →
      ∀ (U : Set (Eucl P)), IsOpen U →
        ∀ (Tj : ℕ → CurrentOn U (m + 1)) (T : CurrentOn U (m + 1)),
          (∀ j, CurrentOn.IsIntegral (Tj j)) →
          (∀ W, IsCompactlyContainedOpen W U →
            (⨆ j, ((Tj j).massOn W + (Tj j).boundary.massOn W)) < ∞) →
          WeaklyConvergesOn Tj T → CurrentOn.IsIntegerMultiplicity T := by
    intro m hBLI U hU Tj T hTj hmass hconv
    rcases lt_trichotomy P (m + 1) with hP | rfl | hP
    · have hcov : ∀ c : Covector (Eucl P) (m + 1), c = 0 := by
        intro c
        ext v
        refine c.toAlternatingMap.map_linearDependent v fun hv => ?_
        have h := hv.fintype_card_le_finrank
        rw [Fintype.card_fin, finrank_euclideanSpace_fin] at h
        omega
      refine hIM_of_eq_zero T fun ω => ?_
      rw [show ω = 0 from Subtype.ext (funext fun x => hcov _)]
      exact T.toAlgebraicCurrent.map_zero
    · exact Integrality.top_dimensional_integrality m U hU Tj T (fun j => (hTj j).1) hmass hconv
    · have hP2 : m + 2 ≤ P := by omega
      refine localization P m ?_ U hU Tj T hTj hmass hconv
      refine Integrality.cycle_reduction P m hBLI ?_
      intro K _ Tj T hIM hbd _ hM hconv
      have hTbd : T.boundary = 0 := by
        ext ω
        refine tendsto_nhds_unique (hconv.boundary ω) ?_
        simp [hbd]
      have hTmass : ∀ W, IsCompactlyContainedOpen W univ →
          T.massOn W + T.boundary.massOn W < ∞ := by
        intro W _
        rw [hTbd, hmassOn_zero, add_zero]
        calc T.massOn W ≤ liminf (fun j => (Tj j).massOn W) atTop := hconv.massOn_le_liminf W
          _ ≤ ⨆ j, (Tj j).massOn W := le_trans liminf_le_limsup limsup_le_iSup
          _ ≤ ⨆ j, (Tj j).mass := iSup_mono fun j => (Tj j).massOn_mono (subset_univ W)
          _ < ∞ := hM
      have hrect : CurrentOn.IsRectifiable T :=
        isRectifiable_of_positive_upperDensity P m univ isOpen_univ T hTmass
          (positive_density_aux P m hP2 hBLI Tj T hIM hbd hM hconv)
      exact Integrality.integer_density P m Tj T hIM hbd hM hconv hrect
  intro m
  induction m with
  | zero =>
    refine step 0 fun Yj Y hIM hM hconv => ?_
    exact isIntegerMultiplicity_zero_dim_of_weaklyConvergesOn P univ isOpen_univ (fun j => (Yj j).boundary)
      Y.boundary hIM
      (fun W _ => (iSup_mono fun j => (Yj j).boundary.massOn_mono (subset_univ W)).trans_lt hM)
      hconv
  | succ m ih =>
    refine step (m + 1) fun Yj Y hIM hM hconv => ?_
    refine ih univ isOpen_univ (fun j => (Yj j).boundary) Y.boundary
      (fun j => ⟨hIM j, ?_⟩) (fun W _ => ?_) hconv
    · rw [CurrentOn.boundary_boundary]
      exact hIM_of_eq_zero _ fun _ => rfl
    · simp only [CurrentOn.boundary_boundary, hmassOn_zero, add_zero]
      exact (iSup_mono fun j => (Yj j).boundary.massOn_mono (subset_univ W)).trans_lt hM

private theorem boundary_limit_integrality : ∀ (P m : ℕ) (Yj : ℕ → CurrentOn (univ : Set (Eucl P)) (m + 1)) (Y : CurrentOn (univ : Set (Eucl P)) (m + 1)), (∀ j, CurrentOn.IsIntegerMultiplicity (Yj j).boundary) → (⨆ j, (Yj j).boundary.mass) < ∞ → WeaklyConvergesOn (fun j => (Yj j).boundary) Y.boundary → CurrentOn.IsIntegerMultiplicity Y.boundary := by
  intro P m Yj Y hIM hM hconv
  have hbd : ∀ W, (⨆ j, (Yj j).boundary.massOn W) < ∞ := fun W =>
    (iSup_mono fun j => (Yj j).boundary.massOn_mono (subset_univ W)).trans_lt hM
  cases m with
  | zero =>
    exact isIntegerMultiplicity_zero_dim_of_weaklyConvergesOn P univ isOpen_univ
      (fun j => (Yj j).boundary) Y.boundary hIM (fun W _ => hbd W) hconv
  | succ m =>
    have hzero : ∀ j, (Yj j).boundary.boundary = 0 := fun j => CurrentOn.boundary_boundary _
    refine isIntegerMultiplicity_of_weaklyConvergesOn_isIntegral P m univ isOpen_univ
      (fun j => (Yj j).boundary) Y.boundary (fun j => ⟨hIM j, ?_⟩) (fun W _ => ?_) hconv
    · rw [hzero j]
      exact ⟨∅, fun _ => 1, fun _ => 0,
        { subset := empty_subset _
          nullMeasurableSet := nullMeasurableSet_empty
          countablyRectifiable := countablyRectifiable_of_measure_zero measure_empty
          pos := fun x hx => absurd hx (notMem_empty x)
          integrableOn := fun K _ _ => by simp
          aestronglyMeasurable := aestronglyMeasurable_const
          orients := by simp }, fun x hx => absurd hx (notMem_empty x), fun ω => by
        simp [rectifiableCurrentIntegral]⟩
    · have h0 : ∀ j, (Yj j).boundary.boundary.massOn W = 0 := fun j => by
        rw [hzero j]
        refine le_antisymm (sSup_le ?_) bot_le
        rintro r ⟨ω, -, rfl⟩
        simp
      simp only [h0, add_zero]
      exact hbd W

theorem exists_isMassMeasure_upperDensity_pos_of_weaklyConvergesOn : ∀ (P m : ℕ), m + 2 ≤ P → ∀ (Tj : ℕ → CurrentOn (univ : Set (Eucl P)) (m + 1)) (T : CurrentOn (univ : Set (Eucl P)) (m + 1)), (∀ j, CurrentOn.IsIntegerMultiplicity (Tj j)) → (∀ j, (Tj j).boundary = 0) → (⨆ j, (Tj j).mass) < ∞ → WeaklyConvergesOn Tj T → ∃ μ : Measure (Eucl P), CurrentOn.IsMassMeasure T μ ∧ ∀ᵐ x ∂μ, 0 < dimensionalUpperDensity μ.toOuterMeasure ((m + 1 : ℕ) : ℝ) (by positivity) univ x := by
  intro P m hmP
  exact positive_density_aux P m hmP (boundary_limit_integrality P m)

end DifferentialGeometry.Analysis.GeometricMeasure.Integrality
