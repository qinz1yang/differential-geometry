/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Basic
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.FormsDuality
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Mass
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.CoareaPieces
public import Mathlib.Geometry.Manifold.PartitionOfUnity

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Currents

open Currents
open CurrentOn
open AreaFormula Rectifiable

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

theorem euclideanCovectorNorm_le_opNorm :
    ∀ (P n : ℕ) (α : Covector (EuclideanSpace ℝ (Fin P)) n),
      euclideanCovectorNorm α ≤ Real.sqrt ((P : ℝ) ^ n) * ‖α‖ := by
  intro P n α
  have hcoef : ∀ I : Fin n → Fin P,
      |α (fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i))| ≤ ‖α‖ := by
    intro I
    have h := ContinuousAlternatingMap.le_opNorm α
      (fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i))
    simp only [OrthonormalBasis.norm_eq_one, Finset.prod_const_one, mul_one,
      Real.norm_eq_abs] at h
    exact h
  rw [euclideanCovectorNorm]
  calc Real.sqrt _ ≤ Real.sqrt ((P : ℝ) ^ n * ‖α‖ ^ 2) := by
        apply Real.sqrt_le_sqrt
        calc _ ≤ ∑ _I : Fin n → Fin P, ‖α‖ ^ 2 := by
              apply Finset.sum_le_sum
              intro I _
              split_ifs
              · rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hcoef I) 2
              · positivity
          _ = (P : ℝ) ^ n * ‖α‖ ^ 2 := by simp [Finset.card_univ]
    _ = Real.sqrt ((P : ℝ) ^ n) * ‖α‖ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

private theorem exists_covectorEuclideanNorm_le : ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (ω : TestFormOn U n), ∃ C : ℝ, 0 < C ∧ ∀ x, euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) ≤ C := by
  intro P n U ω
  have hω : Continuous (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) := ω.property.1.1.continuous
  obtain ⟨B, hB⟩ := ω.property.1.2.exists_bound_of_continuous hω
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hD0 : 0 ≤ Real.sqrt ((P : ℝ) ^ n) := Real.sqrt_nonneg _
  refine ⟨Real.sqrt ((P : ℝ) ^ n) * B + 1, by positivity, fun x => ?_⟩
  calc euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x)
      ≤ Real.sqrt ((P : ℝ) ^ n) * ‖(ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x‖ :=
        euclideanCovectorNorm_le_opNorm P n _
    _ ≤ Real.sqrt ((P : ℝ) ^ n) * B := mul_le_mul_of_nonneg_left (hB x) hD0
    _ ≤ Real.sqrt ((P : ℝ) ^ n) * B + 1 := by linarith

theorem tendsto_zero_testForm_iff : ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (ω : ℕ → TestFormOn U n), TestFormOnConverges ω 0 → ∃ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K ∧ K ⊆ U ∧ (∀ q, tsupport ((ω q : EuclideanForm (EuclideanSpace ℝ (Fin P)) n)) ⊆ K) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop, ∀ x, euclideanCovectorNorm ((ω q : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) ≤ ε := by
  intro P n U ω hω
  obtain ⟨K, hK, hKU, hsupp, -, hconv⟩ := hω
  refine ⟨K, hK, hKU, hsupp, fun ε hε => ?_⟩
  set D := Real.sqrt ((P : ℝ) ^ n)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hδ : 0 < ε / (D + 1) := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hconv 0) _ hδ] with q hq x
  have hx : ‖(ω q : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x‖ ≤ ε / (D + 1) := by
    by_cases hxK : x ∈ K
    · have h := hq x hxK
      rw [Submodule.coe_zero, iteratedFDeriv_zero, Pi.zero_apply, dist_zero_left,
        norm_iteratedFDeriv_zero] at h
      exact h.le
    · rw [image_eq_zero_of_notMem_tsupport fun h => hxK (hsupp q h), norm_zero]
      exact hδ.le
  calc euclideanCovectorNorm ((ω q : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x)
      ≤ D * ‖(ω q : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x‖ :=
        euclideanCovectorNorm_le_opNorm P n _
    _ ≤ D * (ε / (D + 1)) := mul_le_mul_of_nonneg_left hx hD
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

theorem continuous_of_bound_testForm : ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (L : TestFormOn U n → ℝ), (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → ∃ A : ℝ, ∀ (ω : TestFormOn U n) (C : ℝ), 0 < C → tsupport ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n)) ⊆ K → (∀ x, euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) ≤ C) → |L ω| ≤ A * C) → ∀ ωs : ℕ → TestFormOn U n, TestFormOnConverges ωs 0 → Tendsto (fun q => L (ωs q)) atTop (𝓝 0) := by
  intro P n U L hL ωs hωs
  obtain ⟨K, hK, hKU, hsupp, hsmall⟩ :=
    tendsto_zero_testForm_iff P n U ωs hωs
  obtain ⟨A, hA⟩ := hL K hK hKU
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hA1 : 0 < |A| + 1 := by positivity
  have hδ : 0 < ε / (|A| + 1) := div_pos hε hA1
  filter_upwards [hsmall _ hδ] with q hq
  rw [Real.dist_eq, sub_zero]
  calc |L (ωs q)| ≤ A * (ε / (|A| + 1)) := hA (ωs q) _ hδ (hsupp q) hq
    _ ≤ |A| * (ε / (|A| + 1)) := mul_le_mul_of_nonneg_right (le_abs_self A) hδ.le
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ hA1]
      nlinarith [abs_nonneg A]

private theorem summable_of_le_mul_tsum : ∀ (a : ℕ → ℝ) (c : ℕ → ℤ) (m : ℕ → ℝ≥0∞) (C : ℝ), (∀ r, ENNReal.ofReal |a r| ≤ m r * ENNReal.ofReal C) → (∑' r, ((c r).natAbs : ℝ≥0∞) * m r) < ∞ → Summable (fun r => (c r : ℝ) * a r) ∧ ENNReal.ofReal |∑' r, (c r : ℝ) * a r| ≤ ENNReal.ofReal C * ∑' r, ((c r).natAbs : ℝ≥0∞) * m r := by
  intro a c m C ha hsum
  have hc : ∀ r, ENNReal.ofReal |(c r : ℝ)| = ((c r).natAbs : ℝ≥0∞) := fun r => by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, ENNReal.ofReal_natCast]
  have hterm : ∀ r, ENNReal.ofReal |(c r : ℝ) * a r| ≤
      ENNReal.ofReal C * (((c r).natAbs : ℝ≥0∞) * m r) := fun r => by
    rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg _), hc]
    calc ((c r).natAbs : ℝ≥0∞) * ENNReal.ofReal |a r|
        ≤ ((c r).natAbs : ℝ≥0∞) * (m r * ENNReal.ofReal C) := by gcongr; exact ha r
      _ = ENNReal.ofReal C * (((c r).natAbs : ℝ≥0∞) * m r) := by ring
  have hle : ∑' r, ENNReal.ofReal |(c r : ℝ) * a r| ≤
      ENNReal.ofReal C * ∑' r, ((c r).natAbs : ℝ≥0∞) * m r := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum hterm
  have hfin : ∑' r, ENNReal.ofReal |(c r : ℝ) * a r| ≠ ∞ :=
    (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsum)).ne
  have habs : Summable fun r => |(c r : ℝ) * a r| :=
    (ENNReal.summable_toReal hfin).congr fun r => ENNReal.toReal_ofReal (abs_nonneg _)
  refine ⟨habs.of_abs, ?_⟩
  have hnorm : Summable fun r => ‖(c r : ℝ) * a r‖ := by simpa only [Real.norm_eq_abs] using habs
  have htri : |∑' r, (c r : ℝ) * a r| ≤ ∑' r, |(c r : ℝ) * a r| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
  calc ENNReal.ofReal |∑' r, (c r : ℝ) * a r|
      ≤ ENNReal.ofReal (∑' r, |(c r : ℝ) * a r|) := ENNReal.ofReal_le_ofReal htri
    _ = ∑' r, ENNReal.ofReal |(c r : ℝ) * a r| :=
        ENNReal.ofReal_tsum_of_nonneg (fun r => abs_nonneg _) habs
    _ ≤ ENNReal.ofReal C * ∑' r, ((c r).natAbs : ℝ≥0∞) * m r := hle

private theorem mass_le_tsum :
    ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (X : CurrentOn U k) (V : Set (EuclideanSpace ℝ (Fin P)))
      (η : TestFormOn U k) (C : ℝ), 0 < C → tsupport (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ V →
      (∀ x, euclideanCovectorNorm ((η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ C) →
      ENNReal.ofReal |X η| ≤ X.massOn V * ENNReal.ofReal C := by
  intro P k U X V η C hC hV hη
  have hsmul : ∀ (t : ℝ) (α : Covector (EuclideanSpace ℝ (Fin P)) k),
      euclideanCovectorNorm (t • α) = |t| * euclideanCovectorNorm α := by
    intro t α
    unfold euclideanCovectorNorm
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg t), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs
    · simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_pow]
    · simp
  obtain ⟨s, hs, hsX⟩ : ∃ s : ℝ, |s| = C⁻¹ ∧ s * X η = C⁻¹ * |X η| := by
    rcases le_or_gt 0 (X η) with h | h
    · exact ⟨C⁻¹, abs_of_pos (inv_pos.mpr hC), by rw [abs_of_nonneg h]⟩
    · exact ⟨-C⁻¹, by rw [abs_neg, abs_of_pos (inv_pos.mpr hC)], by rw [abs_of_neg h]; ring⟩
  have hadm : s • η ∈ massAdmissibleOn U k V := by
    refine ⟨(tsupport_smul_subset_right (fun _ => s) _).trans hV, fun x => ?_⟩
    change euclideanCovectorNorm (s • (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ 1
    rw [hsmul, hs, inv_mul_le_iff₀ hC, mul_one]
    exact hη x
  have hle := X.le_massOn hadm
  rw [map_smul, smul_eq_mul, hsX] at hle
  calc ENNReal.ofReal |X η| = ENNReal.ofReal (C⁻¹ * |X η| * C) := by
        rw [mul_comm C⁻¹, mul_assoc, inv_mul_cancel₀ hC.ne', mul_one]
    _ = ENNReal.ofReal (C⁻¹ * |X η|) * ENNReal.ofReal C :=
        ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hC.le) (abs_nonneg _))
    _ ≤ X.massOn V * ENNReal.ofReal C := by gcongr

theorem exists_series_current :
    ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (T : ℕ → CurrentOn U n) (c : ℕ → ℤ),
      (∀ W, IsCompactlyContainedOpen W U →
        (∑' r, ((c r).natAbs : ℝ≥0∞) * (T r).massOn W) < ∞) →
      ∃ S : CurrentOn U n, (∀ ω, HasSum (fun r => (c r : ℝ) * T r ω) (S ω)) ∧
        ∀ W, S.massOn W ≤ ∑' r, ((c r).natAbs : ℝ≥0∞) * (T r).massOn W := by
  intro P n U hU T c hT
  have hW : ∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U →
      ∃ W, IsCompactlyContainedOpen W U ∧ K ⊆ W := by
    intro K hK hKU
    obtain ⟨W, hWo, hKW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
    exact ⟨W, ⟨hWo, hWc, hWU⟩, hKW⟩
  have hcore : ∀ (V : Set (EuclideanSpace ℝ (Fin P))) (ω : TestFormOn U n) (C : ℝ), 0 < C →
      tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) ⊆ V →
      (∀ x, euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) ≤ C) →
      (∑' r, ((c r).natAbs : ℝ≥0∞) * (T r).massOn V) < ∞ →
      Summable (fun r => (c r : ℝ) * T r ω) ∧
        ENNReal.ofReal |∑' r, (c r : ℝ) * T r ω| ≤
          ENNReal.ofReal C * ∑' r, ((c r).natAbs : ℝ≥0∞) * (T r).massOn V :=
    fun V ω C hC hV hω hfin =>
      summable_of_le_mul_tsum (fun r => T r ω) c (fun r => (T r).massOn V) C
        (fun r => mass_le_tsum P n U (T r) V ω C hC hV hω) hfin
  have hsum : ∀ ω : TestFormOn U n, Summable (fun r => (c r : ℝ) * T r ω) := by
    intro ω
    obtain ⟨C, hC, hω⟩ := exists_covectorEuclideanNorm_le P n U ω
    obtain ⟨W, hWU, hKW⟩ := hW (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n))
      ω.property.1.2 ω.property.2
    exact (hcore W ω C hC hKW hω (hT W hWU)).1
  let S₀ : TestFormOn U n →ₗ[ℝ] ℝ :=
    { toFun := fun ω => ∑' r, (c r : ℝ) * T r ω
      map_add' := fun ω η => by
        simp only [map_add, mul_add]
        exact (hsum ω).tsum_add (hsum η)
      map_smul' := fun a ω => by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        rw [← tsum_mul_left]
        exact tsum_congr fun r => mul_left_comm _ _ _ }
  have hcont : ∀ ωs : ℕ → TestFormOn U n, TestFormOnConverges ωs 0 →
      Tendsto (fun q => S₀ (ωs q)) atTop (𝓝 0) := by
    refine continuous_of_bound_testForm P n U S₀ fun K hK hKU => ?_
    obtain ⟨W, hWU, hKW⟩ := hW K hK hKU
    have hA := hT W hWU
    refine ⟨(∑' r, ((c r).natAbs : ℝ≥0∞) * (T r).massOn W).toReal,
      fun ω C hC hω hωC => ?_⟩
    have h : ENNReal.ofReal |S₀ ω| ≤
        ENNReal.ofReal (C * (∑' r, ((c r).natAbs : ℝ≥0∞) * (T r).massOn W).toReal) := by
      rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_toReal hA.ne]
      exact (hcore W ω C hC (hω.trans hKW) hωC hA).2
    rw [mul_comm]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le ENNReal.toReal_nonneg)).1 h
  refine ⟨⟨S₀, hcont⟩, fun ω => (hsum ω).hasSum, fun W => ?_⟩
  rcases eq_top_or_lt_top (∑' r, ((c r).natAbs : ℝ≥0∞) * (T r).massOn W) with hA | hA
  · rw [hA]
    exact le_top
  refine sSup_le ?_
  rintro _ ⟨ω, hω, rfl⟩
  calc ENNReal.ofReal (S₀ ω) ≤ ENNReal.ofReal |S₀ ω| := ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ ENNReal.ofReal 1 * ∑' r, ((c r).natAbs : ℝ≥0∞) * (T r).massOn W :=
      (hcore W ω 1 one_pos hω.1 hω.2 hA).2
    _ = ∑' r, ((c r).natAbs : ℝ≥0∞) * (T r).massOn W := by
      rw [ENNReal.ofReal_one, one_mul]

private theorem blowup_setIntegral :
    ∀ (P n : ℕ) (x : EuclideanSpace ℝ (Fin P)) (r : ℝ) (S : Set (EuclideanSpace ℝ (Fin P))) (g : EuclideanSpace ℝ (Fin P) → ℝ), 0 < r → ∫ y in DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.blowUp x r '' S, g y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) = (r ^ n)⁻¹ * ∫ z in S, g (DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.blowUp x r z) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := by
  intro P n x r S g hr
  set η : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) := DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.blowUp x r
  have hηapp : ∀ z, η z = r⁻¹ • (z - x) := fun _ => rfl
  let e : EuclideanSpace ℝ (Fin P) ≃ₜ EuclideanSpace ℝ (Fin P) :=
    { toFun := η
      invFun := fun w => x + r • w
      left_inv := fun z => by simp [hηapp, smul_smul, hr.ne']
      right_inv := fun w => by simp [hηapp, smul_smul, hr.ne']
      continuous_toFun := by
        change Continuous fun z : EuclideanSpace ℝ (Fin P) => r⁻¹ • (z - x)
        fun_prop
      continuous_invFun := by fun_prop }
  have hemb : MeasurableEmbedding η := e.measurableEmbedding
  have hinj : Function.Injective η := e.injective
  have hpre : ∀ F : Set (EuclideanSpace ℝ (Fin P)), (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (η ⁻¹' F) =
      ‖r‖₊ ^ n • (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) F := by
    intro F
    have hF : η ⁻¹' F = (fun z => z + -x) ⁻¹' ((fun w => r⁻¹ • w) ⁻¹' F) := by
      ext z
      simp only [mem_preimage, hηapp, sub_eq_add_neg]
    rw [hF, measure_preimage_add_right, preimage_smul_inv₀ hr.ne',
      Measure.euclideanHausdorffMeasure_smul₀ n hr.ne']
  have hmap : Measure.map η (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) =
      (‖r‖₊ ^ n) • (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := by
    ext F hF
    rw [Measure.map_apply hemb.measurable hF, smul_apply, hpre]
  have h := hemb.setIntegral_map (μ := (μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) g (η '' S)
  rw [hmap, Measure.restrict_smul, integral_smul_nnreal_measure, preimage_image_eq S hinj,
    NNReal.smul_def, smul_eq_mul] at h
  have hc : ((‖r‖₊ ^ n : ℝ≥0) : ℝ) = r ^ n := by
    rw [NNReal.coe_pow, coe_nnNorm, Real.norm_of_nonneg hr.le]
  rw [hc] at h
  rw [← h, inv_mul_cancel_left₀ (pow_ne_zero n hr.ne')]

theorem mass_rectifiableCurrentIntegral : ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (T : CurrentOn U n) (M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n), IsRectifiableTriple U n M θ ξ → (∀ ω : TestFormOn U n, T ω = rectifiableCurrentIntegral n M θ ξ ω) → ∀ W : Set (EuclideanSpace ℝ (Fin P)), IsOpen W → T.massOn W = ∫⁻ x in M ∩ W, ENNReal.ofReal (θ x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := by
  intro P n U hU T M θ ξ hR hT W hW
  classical
  have hdense : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure (EuclideanSpace ℝ (Fin P)))
      [IsFiniteMeasure μ] (f : EuclideanSpace ℝ (Fin P) → E), MemLp f 1 μ → ∀ {ε : ℝ≥0∞}, ε ≠ 0 →
      ∃ g : EuclideanSpace ℝ (Fin P) → E, HasCompactSupport g ∧ eLpNorm (f - g) 1 μ ≤ ε ∧
        Continuous g ∧ MemLp g 1 μ := by
    intro E _ _ μ _ f hf ε hε
    have hury : ∀ {s u : Set (EuclideanSpace ℝ (Fin P))}, IsClosed s → IsOpen u → s ⊆ u → μ s ≠ ∞ →
        ∀ (c : E) {ε : ℝ≥0∞}, ε ≠ 0 → ∃ f : EuclideanSpace ℝ (Fin P) → E,
          Continuous f ∧ eLpNorm (fun x => f x - s.indicator (fun _y => c) x) 1 μ ≤ ε ∧
            (∀ x, ‖f x‖ ≤ ‖c‖) ∧ Function.support f ⊆ u ∧ MemLp f 1 μ := by
      intro s u s_closed u_open hsu hs c ε hε
      obtain ⟨η, η_pos, hη⟩ :
          ∃ η : ℝ≥0, 0 < η ∧ ∀ s : Set (EuclideanSpace ℝ (Fin P)), μ s ≤ η → NullMeasurableSet s μ →
              eLpNorm (s.indicator fun _x => c) 1 μ ≤ ε :=
        exists_eLpNorm_indicator_le ENNReal.one_ne_top c hε
      have ηpos : (0 : ℝ≥0∞) < η := ENNReal.coe_lt_coe.2 η_pos
      obtain ⟨V, sV, V_open, h'V, hV⟩ :
          ∃ (V : Set (EuclideanSpace ℝ (Fin P))), V ⊇ s ∧ IsOpen V ∧ μ V < ∞ ∧ μ (V \ s) < η :=
        s_closed.measurableSet.exists_isOpen_sdiff_lt hs ηpos.ne'
      let v := u ∩ V
      have hsv : s ⊆ v := subset_inter hsu sV
      have hμv : μ v < ∞ := (measure_mono inter_subset_right).trans_lt h'V
      obtain ⟨g, hgv, hgs, hg_range⟩ :=
        exists_continuous_zero_one_of_isClosed (u_open.inter V_open).isClosed_compl s_closed
          (disjoint_compl_left_iff.2 hsv)
      have g_norm : ∀ x, ‖g x‖ = g x := fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_range x).1]
      have gc_bd0 : ∀ x, ‖g x • c‖ ≤ ‖c‖ := by
        intro x
        simp only [norm_smul, g_norm x]
        apply mul_le_of_le_one_left (norm_nonneg _)
        exact (hg_range x).2
      have gc_bd :
          ∀ x, ‖g x • c - s.indicator (fun _x => c) x‖ ≤ ‖(v \ s).indicator (fun _x => c) x‖ := by
        intro x
        by_cases hv : x ∈ v
        · rw [← Set.sdiff_union_of_subset hsv] at hv
          rcases hv with hsv | hs
          · simpa only [hsv.2, Set.indicator_of_notMem, not_false_iff, sub_zero, hsv,
              Set.indicator_of_mem] using gc_bd0 x
          · simp [hgs hs, hs]
        · simp [hgv hv, show x ∉ s from fun h => hv (hsv h)]
      have gc_support : (Function.support fun x : EuclideanSpace ℝ (Fin P) => g x • c) ⊆ v := by
        refine Function.support_subset_iff'.2 fun x hx => ?_
        simp only [hgv hx, Pi.zero_apply, zero_smul]
      have gc_mem : MemLp (fun x => g x • c) 1 μ := by
        refine MemLp.smul ?_ (memLp_top_const (μ := μ) c) (p := 1) (q := ∞) (r := 1)
        have hv : MeasurableSet v := u_open.measurableSet.inter V_open.measurableSet
        have : eLpNorm (v.indicator fun _x => (1 : ℝ)) 1 μ < ∞ :=
          (eLpNorm_indicator_const_le _ _ hv.nullMeasurableSet).trans_lt <| by
            simp [lt_top_iff_ne_top, hμv.ne]
        refine (eLpNorm_mono g.continuous.aestronglyMeasurable fun x => ?_).trans_lt this
        by_cases hx : x ∈ v
        · simp only [hx, abs_of_nonneg (hg_range x).1, (hg_range x).2, Real.norm_eq_abs,
            indicator_of_mem, CStarRing.norm_one]
        · simp only [hgv hx, Pi.zero_apply, Real.norm_eq_abs, abs_zero, abs_nonneg]
      refine ⟨fun x ↦ g x • c, by fun_prop,
        (eLpNorm_mono (gc_mem.aestronglyMeasurable.sub
          (aestronglyMeasurable_const.indicator s_closed.measurableSet)) gc_bd).trans ?_, gc_bd0,
          gc_support.trans inter_subset_left, gc_mem⟩
      exact hη _ ((measure_mono (sdiff_subset_sdiff inter_subset_right Subset.rfl)).trans hV.le)
        ((u_open.measurableSet.inter V_open.measurableSet).diff
          s_closed.measurableSet).nullMeasurableSet
    suffices hex : ∃ g : EuclideanSpace ℝ (Fin P) → E,
        eLpNorm (f - g) 1 μ ≤ ε ∧ Continuous g ∧ MemLp g 1 μ ∧ HasCompactSupport g by
      rcases hex with ⟨g, hg, g_cont, g_mem, g_support⟩
      exact ⟨g, g_support, hg, g_cont, g_mem⟩
    apply hf.induction_dense ENNReal.one_ne_top _ _ _ hε
    rotate_left
    · rintro f g ⟨f_cont, f_mem, hf⟩ ⟨g_cont, g_mem, hg⟩
      exact ⟨f_cont.add g_cont, f_mem.add g_mem, hf.add hg⟩
    intro c t ht htμ ε hε
    rcases exists_Lp_half E μ 1 hε with ⟨δ, δpos, hδ⟩
    obtain ⟨η, ηpos, hη⟩ :
        ∃ η : ℝ≥0, 0 < η ∧ ∀ s : Set (EuclideanSpace ℝ (Fin P)), μ s ≤ η → NullMeasurableSet s μ →
            eLpNorm (s.indicator fun _x => c) 1 μ ≤ δ :=
      exists_eLpNorm_indicator_le ENNReal.one_ne_top c δpos.ne'
    have hη_pos' : (0 : ℝ≥0∞) < η := ENNReal.coe_pos.2 ηpos
    obtain ⟨s, st, s_compact, s_closed, μs⟩ :
        ∃ s, s ⊆ t ∧ IsCompact s ∧ IsClosed s ∧ μ (t \ s) < η :=
      ht.exists_isCompact_isClosed_sdiff_lt htμ.ne hη_pos'.ne'
    have hsμ : μ s < ∞ := (measure_mono st).trans_lt htμ
    have I1 : eLpNorm ((s.indicator fun _y => c) - t.indicator fun _y => c) 1 μ ≤ δ := by
      rw [← eLpNorm_neg, neg_sub, ← indicator_sdiff st]
      exact hη _ μs.le (ht.diff s_closed.measurableSet).nullMeasurableSet
    obtain ⟨k, k_compact, sk⟩ : ∃ k : Set (EuclideanSpace ℝ (Fin P)), IsCompact k ∧ s ⊆ interior k :=
      exists_compact_superset s_compact
    rcases hury s_closed isOpen_interior sk hsμ.ne c δpos.ne'
      with ⟨f, f_cont, I2, _f_bound, f_support, f_mem⟩
    have I3 : eLpNorm (f - t.indicator fun _y => c) 1 μ ≤ ε := by
      convert (hδ _ _ I2 I1).le using 2
      ext x
      simp
    refine ⟨f, I3, f_cont, f_mem, HasCompactSupport.intro k_compact fun x hx => ?_⟩
    rw [← Function.notMem_support]
    contrapose hx
    exact interior_subset (f_support hx)
  have hmoll : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (O : Set (EuclideanSpace ℝ (Fin P))) (u : EuclideanSpace ℝ (Fin P) → E), IsOpen O → Continuous u → HasCompactSupport u →
      tsupport u ⊆ O → ∀ ε : ℝ, 0 < ε → ∃ v : EuclideanSpace ℝ (Fin P) → E,
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v ∧ tsupport v ⊆ O ∧ HasCompactSupport v ∧
          ∀ x, ‖u x - v x‖ ≤ ε := by
    intro E _ _ _ O u hO hu huc huO ε hε
    obtain ⟨O', hO'o, hKO', hO'O, hO'c⟩ :=
      exists_open_between_and_isCompact_closure huc.isCompact hO huO
    obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ :=
      exists_contDiff_support_eq_eq_one_iff (n := ⊤) hO'o (isClosed_tsupport u) hKO'
    obtain ⟨δ, hδ, huδ⟩ :=
      Metric.uniformContinuous_iff.mp (huc.uniformContinuous_of_continuous hu) ε hε
    obtain ⟨φ, hφs, hφc, hφd, hφr, hφ0⟩ :=
      exists_contDiff_tsupport_subset (n := ⊤) (ball_mem_nhds (0 : EuclideanSpace ℝ (Fin P)) hδ)
    have hφnn : ∀ y, 0 ≤ φ y := fun y => (hφr (mem_range_self y)).1
    have hφint : 0 < ∫ y, φ y :=
      hφd.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hφc (fun y => hφnn y)
        (hφ0.symm ▸ one_ne_zero : φ 0 ≠ 0)
    set ψ : EuclideanSpace ℝ (Fin P) → ℝ := fun y => (∫ z, φ z)⁻¹ * φ y with hψ_def
    have hψd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := contDiff_const.mul hφd
    have hψc : HasCompactSupport ψ := hφc.mul_left
    have hψnn : ∀ y, 0 ≤ ψ y := fun y => mul_nonneg (inv_nonneg.mpr hφint.le) (hφnn y)
    have hψs : Function.support ψ ⊆ ball 0 δ :=
      (Function.support_mul_subset_right _ _).trans ((subset_tsupport φ).trans hφs)
    have hψ1 : ∫ y, ψ y = 1 := by
      rw [hψ_def, integral_const_mul, inv_mul_cancel₀ hφint.ne']
    obtain ⟨g, hg, hgd⟩ : ∃ g : EuclideanSpace ℝ (Fin P) → E,
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧ ∀ x, dist (g x) (u x) ≤ ε :=
      ⟨convolution ψ u (ContinuousLinearMap.lsmul ℝ ℝ) volume,
        hψc.contDiff_convolution_left _ hψd hu.locallyIntegrable,
        fun x => dist_convolution_le hε.le hψs hψnn hψ1 hu.aestronglyMeasurable
          fun y hy => (huδ (mem_ball.mp hy)).le⟩
    have hv_supp : tsupport (fun x => χ x • g x) ⊆ closure O' := by
      refine (tsupport_smul_subset_left χ g).trans ?_
      rw [tsupport, hχs]
    refine ⟨fun x => χ x • g x, hχ.smul hg, hv_supp.trans hO'O,
      hO'c.of_isClosed_subset (isClosed_tsupport _) hv_supp, fun x => ?_⟩
    beta_reduce
    by_cases hx : x ∈ tsupport u
    · rw [(hχ1 x).1 hx, one_smul, ← dist_eq_norm, dist_comm]
      exact hgd x
    · have h0 : u x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hχx := hχr (mem_range_self x)
      have hgx : ‖g x‖ ≤ ε := by simpa [h0, dist_eq_norm] using hgd x
      rw [h0, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hχx.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hχx.2).trans hgx
  have hretr : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E), ‖b‖ ≤ 1 →
      ‖(max 1 ‖a‖)⁻¹ • a‖ ≤ 1 ∧ ‖(max 1 ‖a‖)⁻¹ • a - b‖ ≤ 2 * ‖a - b‖ := by
    intro E _ _ a b hb
    have hm : 0 < max 1 ‖a‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hm, inv_mul_le_iff₀ hm, mul_one]
      exact le_max_right _ _
    · rcases le_total ‖a‖ 1 with ha | ha
      · rw [max_eq_left ha, inv_one, one_smul]
        linarith [norm_nonneg (a - b)]
      · rw [max_eq_right ha]
        have ha0 : 0 < ‖a‖ := lt_of_lt_of_le one_pos ha
        have h1 : ‖‖a‖⁻¹ • a - a‖ = ‖a‖ - 1 := by
          have : ‖a‖⁻¹ • a - a = (‖a‖⁻¹ - 1) • a := by rw [sub_smul, one_smul]
          rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonpos, neg_sub, sub_mul,
            inv_mul_cancel₀ ha0.ne', one_mul]
          rw [sub_nonpos]
          exact inv_le_one_of_one_le₀ ha
        have h2 := norm_le_norm_sub_add a b
        calc ‖‖a‖⁻¹ • a - b‖ ≤ ‖‖a‖⁻¹ • a - a‖ + ‖a - b‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ 2 * ‖a - b‖ := by rw [h1]; linarith
  set dx : IncreasingMultiIndex n P → Covector (EuclideanSpace ℝ (Fin P)) n :=
    fun I => wedgeCovectors n (fun j => EuclideanSpace.proj (I j)) with hdx
  set e : (Fin n → Fin P) → Fin n → EuclideanSpace ℝ (Fin P) := fun v j => EuclideanSpace.single (v j) 1 with he
  have hK : ∀ β γ : IncreasingMultiIndex n P, dx β (e γ) = if β = γ then 1 else 0 := by
    intro β γ
    simp only [hdx]
    rw [wedgeCovectors_apply_det]
    split_ifs with hβγ
    · subst hβγ
      convert Matrix.det_one (n := Fin n) (R := ℝ)
      ext i j
      simp [e, Matrix.one_apply, PiLp.single_apply, β.injective.eq_iff]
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
      exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [e, PiLp.single_apply, hi j]
  have hexp : ∀ α : Covector (EuclideanSpace ℝ (Fin P)) n,
      α = ∑ β : IncreasingMultiIndex n P, euclideanCovectorCoordinate α β • dx β := by
    intro α
    set R : Covector (EuclideanSpace ℝ (Fin P)) n := ∑ β : IncreasingMultiIndex n P,
      euclideanCovectorCoordinate α β • dx β with hR
    have h1 : ∀ γ : IncreasingMultiIndex n P, R (e γ) = α (e γ) := by
      intro γ
      rw [hR, ContinuousAlternatingMap.sum_apply]
      simp only [ContinuousAlternatingMap.smul_apply, hK, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rfl
    have h2 : ∀ v : Fin n → Fin P, Function.Injective v → R (e v) = α (e v) := by
      intro v hv
      have hsm : StrictMono (v ∘ Tuple.sort v) :=
        (Tuple.monotone_sort v).strictMono_of_injective (hv.comp (Tuple.sort v).injective)
      have hγ := h1 (OrderEmbedding.ofStrictMono _ hsm)
      have heq : e (OrderEmbedding.ofStrictMono _ hsm) = e v ∘ Tuple.sort v := rfl
      rw [heq, ← ContinuousAlternatingMap.coe_toAlternatingMap R,
        ← ContinuousAlternatingMap.coe_toAlternatingMap α, AlternatingMap.map_perm,
        AlternatingMap.map_perm] at hγ
      exact smul_left_cancel _ hγ
    symm
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    refine Module.Basis.ext_alternating (EuclideanSpace.basisFun (Fin P) ℝ).toBasis fun v hv => ?_
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      ContinuousAlternatingMap.coe_toAlternatingMap]
    exact h2 v hv
  have hnorm : ∀ α : Covector (EuclideanSpace ℝ (Fin P)) n, euclideanCovectorNorm α =
      Real.sqrt (∑ β : IncreasingMultiIndex n P, (euclideanCovectorCoordinate α β) ^ 2) := by
    intro α
    unfold euclideanCovectorNorm
    congr 1
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_nbij (fun β : IncreasingMultiIndex n P => (β : Fin n → Fin P))
    · intro β _
      simpa using β.strictMono
    · intro β _ γ _ h
      exact DFunLike.coe_injective h
    · intro I hI
      have hI' : StrictMono I := (Finset.mem_filter.mp hI).2
      exact ⟨OrderEmbedding.ofStrictMono I hI', Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    · intro β _
      simp [euclideanCovectorCoordinate, EuclideanSpace.basisFun_apply]
  have hALG : ∀ τ : Fin n → EuclideanSpace ℝ (Fin P), Orthonormal ℝ τ → ∀ ζ : NVector (EuclideanSpace ℝ (Fin P)) n,
      (ζ = simpleNVector τ ∨ ζ = -simpleNVector τ) →
      (∀ α : Covector (EuclideanSpace ℝ (Fin P)) n, |ζ α| ≤ euclideanCovectorNorm α) ∧
        ∑ β : IncreasingMultiIndex n P, (ζ (dx β)) ^ 2 = 1 := by
    intro τ hτ ζ hζ
    set α₀ : Covector (EuclideanSpace ℝ (Fin P)) n := wedgeCovectors n (fun i => innerSL ℝ (τ i)) with hα₀
    have hα₀τ : α₀ τ = 1 := by
      rw [hα₀, wedgeCovectors_apply_det]
      have h1 : (Matrix.of fun i j => innerSL ℝ (τ i) (τ j)) =
          (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext i j
        simp [innerSL_apply_apply, orthonormal_iff_ite.mp hτ, Matrix.one_apply]
      rw [h1, Matrix.det_one]
    have hα₀e : ∀ β : IncreasingMultiIndex n P, euclideanCovectorCoordinate α₀ β = dx β τ := by
      intro β
      simp only [euclideanCovectorCoordinate, hα₀, hdx, wedgeCovectors_apply_det]
      rw [← Matrix.det_transpose]
      congr 1
      ext i j
      simp [innerSL_apply_apply, EuclideanSpace.inner_single_right]
    have heval : ∀ α : Covector (EuclideanSpace ℝ (Fin P)) n,
        α τ = ∑ β : IncreasingMultiIndex n P, euclideanCovectorCoordinate α β * dx β τ := by
      intro α
      conv_lhs => rw [hexp α]
      rw [ContinuousAlternatingMap.sum_apply]
      simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hsum1 : ∑ β : IncreasingMultiIndex n P, (dx β τ) ^ 2 = 1 := by
      rw [← hα₀τ, heval α₀]
      simp only [hα₀e, sq]
    obtain ⟨s, hs, hζs⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        ∀ α : Covector (EuclideanSpace ℝ (Fin P)) n, ζ α = s * α τ := by
      rcases hζ with rfl | rfl
      · exact ⟨1, Or.inl rfl, fun α => by simp⟩
      · exact ⟨-1, Or.inr rfl, fun α => by simp⟩
    have habs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    refine ⟨fun α => ?_, ?_⟩
    · rw [hζs, abs_mul, habs, one_mul, hnorm, heval]
      apply Real.abs_le_sqrt
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun β => euclideanCovectorCoordinate α β) (fun β => dx β τ)
      rwa [hsum1, mul_one] at this
    · simp only [hζs, mul_pow, hs2, one_mul, hsum1]
  set H : Measure (EuclideanSpace ℝ (Fin P)) := (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) with hH
  set L : EuclideanSpace ℝ (IncreasingMultiIndex n P) →L[ℝ] Covector (EuclideanSpace ℝ (Fin P)) n :=
    ∑ β : IncreasingMultiIndex n P, (EuclideanSpace.proj β).smulRight (dx β) with hL
  have hLapp : ∀ y : EuclideanSpace ℝ (IncreasingMultiIndex n P),
      L y = ∑ β : IncreasingMultiIndex n P, y.ofLp β • dx β := by
    intro y
    rw [hL, sum_apply]
    rfl
  have hLnorm : ∀ y : EuclideanSpace ℝ (IncreasingMultiIndex n P),
      euclideanCovectorNorm (L y) = ‖y‖ := by
    intro y
    rw [hnorm, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun γ _ => ?_
    have hc : euclideanCovectorCoordinate (L y) γ = y.ofLp γ := by
      change (L y) (e γ) = y.ofLp γ
      rw [hLapp, ContinuousAlternatingMap.sum_apply]
      simp only [ContinuousAlternatingMap.smul_apply, hK, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hc, Real.norm_eq_abs, sq_abs]
  have hLζ : ∀ (ζ : NVector (EuclideanSpace ℝ (Fin P)) n) (y : EuclideanSpace ℝ (IncreasingMultiIndex n P)),
      ζ (L y) = ∑ β : IncreasingMultiIndex n P, y.ofLp β * ζ (dx β) := by
    intro ζ y
    rw [hLapp, map_sum]
    simp only [map_smul, smul_eq_mul]
  set Bv : NVector (EuclideanSpace ℝ (Fin P)) n → EuclideanSpace ℝ (IncreasingMultiIndex n P) :=
    fun ζ => WithLp.toLp 2 (fun β => ζ (dx β)) with hBv
  have hBvc : Continuous Bv :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun β => continuous_id.clm_apply continuous_const)
  have hpt : ∀ᵐ x ∂(H.restrict M),
      (∀ α : Covector (EuclideanSpace ℝ (Fin P)) n, |ξ x α| ≤ euclideanCovectorNorm α) ∧ ‖Bv (ξ x)‖ = 1 ∧
        ξ x (L (Bv (ξ x))) = 1 := by
    filter_upwards [hR.orients] with x hx
    obtain ⟨τ, hτ, -, hξτ⟩ := hx
    obtain ⟨h1, h2⟩ := hALG τ hτ (ξ x) hξτ
    refine ⟨h1, ?_, ?_⟩
    · rw [EuclideanSpace.norm_eq]
      simp only [hBv, Real.norm_eq_abs, sq_abs, h2, Real.sqrt_one]
    · rw [hLζ, ← h2]
      simp only [hBv, sq]
  have hle : T.massOn W ≤ ∫⁻ x in M ∩ W, ENNReal.ofReal (θ x) ∂H := by
    apply sSup_le
    rintro _ ⟨ω, ⟨hωW, hω1⟩, rfl⟩
    change ENNReal.ofReal (T ω) ≤ _
    rw [hT ω]
    calc ENNReal.ofReal (rectifiableCurrentIntegral n M θ ξ ω)
        ≤ ENNReal.ofReal ‖∫ x in M, θ x * ξ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) ∂H‖ :=
          ENNReal.ofReal_le_ofReal (Real.le_norm_self _)
      _ ≤ ENNReal.ofReal (∫⁻ x in M,
            ENNReal.ofReal ‖θ x * ξ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x)‖ ∂H).toReal :=
          ENNReal.ofReal_le_ofReal (norm_integral_le_lintegral_norm _)
      _ ≤ ∫⁻ x in M, ENNReal.ofReal ‖θ x * ξ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x)‖ ∂H :=
          ENNReal.ofReal_toReal_le
      _ ≤ ∫⁻ x in M, W.indicator (fun x => ENNReal.ofReal (θ x)) x ∂H := by
          apply lintegral_mono_ae
          filter_upwards [hpt, ae_restrict_mem₀ hR.nullMeasurableSet] with x hx hxM
          by_cases hxW : x ∈ W
          · rw [indicator_of_mem hxW]
            apply ENNReal.ofReal_le_ofReal
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hR.pos x hxM)]
            exact mul_le_of_le_one_right (hR.pos x hxM).le ((hx.1 _).trans (hω1 x))
          · have h0 : (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x = 0 :=
              image_eq_zero_of_notMem_tsupport fun h => hxW (hωW h)
            rw [h0, map_zero, mul_zero, norm_zero, ENNReal.ofReal_zero]
            exact bot_le
      _ = ∫⁻ x in M ∩ W, ENNReal.ofReal (θ x) ∂H := by
          rw [lintegral_indicator hW.measurableSet, Measure.restrict_restrict hW.measurableSet,
            inter_comm]
  have hmain : ∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ W ∩ U →
      ∫⁻ x in K ∩ M, ENNReal.ofReal (θ x) ∂H ≤ T.massOn W := by
    intro K hK hKV
    have hKm : MeasurableSet K := hK.isClosed.measurableSet
    have hθK : IntegrableOn θ (K ∩ M) H := by
      rw [inter_comm]
      exact hR.integrableOn K hK (hKV.trans inter_subset_right)
    have hKMn : NullMeasurableSet (K ∩ M) H := hKm.nullMeasurableSet.inter hR.nullMeasurableSet
    rw [← ofReal_integral_eq_lintegral_ofReal hθK
      ((ae_restrict_mem₀ hKMn).mono fun x hx => (hR.pos x hx.2).le)]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε0 : (0 : ℝ) < ε := hε
    obtain ⟨ω, hωad, hωT⟩ : ∃ ω ∈ massAdmissibleOn U n W,
        (∫ x in K ∩ M, θ x ∂H) - ε ≤ T ω := by
      obtain ⟨O₂, hO₂o, hKO₂, hO₂V, hO₂c⟩ :=
        exists_open_between_and_isCompact_closure hK (hW.inter hU) hKV
      obtain ⟨O₁, hO₁o, hKO₁, hO₁O₂, hO₁c⟩ :=
        exists_open_between_and_isCompact_closure hK hO₂o hKO₂
      set K' := closure O₂ with hK'
      have hK'm : MeasurableSet K' := isClosed_closure.measurableSet
      have hK'U : K' ⊆ U := hO₂V.trans inter_subset_right
      have hKK' : K ⊆ K' := hKO₂.trans subset_closure
      have hθK' : IntegrableOn θ (K' ∩ M) H := by
        rw [inter_comm]
        exact hR.integrableOn K' hO₂c hK'U
      set ν : Measure (EuclideanSpace ℝ (Fin P)) :=
        (H.restrict (K' ∩ M)).withDensity (fun x => ENNReal.ofReal (θ x)) with hν
      have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hθK'.hasFiniteIntegral
      have hνac : ν ≪ H.restrict M :=
        (withDensity_absolutelyContinuous _ _).trans
          (Measure.absolutelyContinuous_of_le (Measure.restrict_mono inter_subset_right le_rfl))
      set f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (IncreasingMultiIndex n P) :=
        K.indicator (fun x => Bv (ξ x)) with hf
      have hfM : AEStronglyMeasurable f (H.restrict M) :=
        (hBvc.comp_aestronglyMeasurable hR.aestronglyMeasurable).indicator hKm
      have hf1 : ∀ᵐ x ∂(H.restrict M), ‖f x‖ ≤ 1 := by
        filter_upwards [hpt] with x hx
        by_cases hxK : x ∈ K
        · rw [hf, indicator_of_mem hxK, hx.2.1]
        · rw [hf, indicator_of_notMem hxK, norm_zero]
          exact zero_le_one
      have hfmem : MemLp f 1 ν := MemLp.of_bound (hfM.mono_ac hνac) 1 (hνac.ae_le hf1)
      set C : ℝ := (ν univ).toReal with hC
      have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
      set ε₁ : ℝ := (ε : ℝ) / 4 with hε₁
      set ε₂ : ℝ := (ε : ℝ) / (4 * (C + 1)) with hε₂
      have hε₁0 : 0 < ε₁ := by positivity
      have hε₂0 : 0 < ε₂ := by positivity
      obtain ⟨γ₀, -, hγ₀ε, hγ₀c, -⟩ :=
        hdense (EuclideanSpace ℝ (IncreasingMultiIndex n P)) ν f hfmem
          (ε := ENNReal.ofReal ε₁) (ENNReal.ofReal_pos.mpr hε₁0).ne'
      obtain ⟨χ, hχ0, hχ1, hχr⟩ := exists_continuous_zero_one_of_isClosed hO₁o.isClosed_compl
        hK.isClosed (disjoint_compl_left_iff_subset.mpr hKO₁)
      set γ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (IncreasingMultiIndex n P) :=
        fun x => (max 1 ‖χ x • γ₀ x‖)⁻¹ • (χ x • γ₀ x) with hγ
      have hγc : Continuous γ := by
        have h1 : Continuous fun x => χ x • γ₀ x := χ.continuous.smul hγ₀c
        exact ((continuous_const.max h1.norm).inv₀ fun x =>
          (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').smul h1
      have hγs : Function.support γ ⊆ O₁ := by
        intro x hx
        by_contra hxO
        apply hx
        have h0 : χ x = 0 := hχ0 hxO
        simp only [hγ, h0, zero_smul, smul_zero]
      have hγts : tsupport γ ⊆ O₂ := (closure_mono hγs).trans hO₁O₂
      have hγcs : HasCompactSupport γ :=
        hO₁c.of_isClosed_subset (isClosed_tsupport _) (closure_mono hγs)
      have hγ1 : ∀ x, ‖γ x‖ ≤ 1 := fun x => (hretr _ (χ x • γ₀ x) 0 (by simp)).1
      have hγf : ∀ x, ‖f x‖ ≤ 1 → ‖γ x - f x‖ ≤ 2 * ‖γ₀ x - f x‖ := by
        intro x hx
        refine (hretr _ (χ x • γ₀ x) (f x) hx).2.trans ?_
        gcongr
        by_cases hxK : x ∈ K
        · rw [show χ x = 1 from hχ1 hxK, one_smul]
        · rw [hf, indicator_of_notMem hxK, sub_zero, sub_zero, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (hχr x).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hχr x).2
      obtain ⟨φ, hφd, hφO₂, hφc, hφε⟩ :=
        hmoll (EuclideanSpace ℝ (IncreasingMultiIndex n P)) O₂ γ hO₂o hγc hγcs hγts ε₂ hε₂0
      have hφ1 : ∀ x, ‖φ x‖ ≤ 1 + ε₂ := fun x => by
        have h1 := norm_le_norm_sub_add (φ x) (γ x)
        rw [norm_sub_rev] at h1
        linarith [hφε x, hγ1 x]
      set ψ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (IncreasingMultiIndex n P) :=
        fun x => (1 + ε₂)⁻¹ • φ x with hψ
      have hε₂1 : (0 : ℝ) < 1 + ε₂ := by linarith
      have hψ1 : ∀ x, ‖ψ x‖ ≤ 1 := fun x => by
        rw [hψ, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε₂1, inv_mul_le_iff₀ hε₂1,
          mul_one]
        exact hφ1 x
      have hψγ : ∀ x, ‖ψ x - γ x‖ ≤ 2 * ε₂ := fun x => by
        have h1 : ‖ψ x - φ x‖ ≤ ε₂ := by
          have h2 : ψ x - φ x = ((1 + ε₂)⁻¹ - 1) • φ x := by rw [hψ, sub_smul, one_smul]
          have h3 : |(1 + ε₂)⁻¹ - 1| * (1 + ε₂) = ε₂ := by
            rw [abs_of_nonpos (by rw [sub_nonpos]; exact inv_le_one_of_one_le₀ (by linarith)),
              neg_sub, sub_mul, inv_mul_cancel₀ hε₂1.ne', one_mul]
            ring
          rw [h2, norm_smul, Real.norm_eq_abs]
          calc |(1 + ε₂)⁻¹ - 1| * ‖φ x‖ ≤ |(1 + ε₂)⁻¹ - 1| * (1 + ε₂) :=
                mul_le_mul_of_nonneg_left (hφ1 x) (abs_nonneg _)
            _ = ε₂ := h3
        calc ‖ψ x - γ x‖ ≤ ‖ψ x - φ x‖ + ‖φ x - γ x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ε₂ + ε₂ := add_le_add h1 (by rw [norm_sub_rev]; exact hφε x)
          _ = 2 * ε₂ := by ring
      have hψc : Continuous ψ := by
        have hφcont : Continuous φ := hφd.continuous
        rw [hψ]
        fun_prop
      have hψts : tsupport ψ ⊆ O₂ :=
        (tsupport_comp_subset (g := fun y => (1 + ε₂)⁻¹ • y) (smul_zero _) φ).trans hφO₂
      have hψcs : HasCompactSupport ψ :=
        hφc.comp_left (g := fun y => (1 + ε₂)⁻¹ • y) (smul_zero _)
      set ω' : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) n := fun x => L (ψ x) with hω'
      have hω'd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω' :=
        L.contDiff.comp (hφd.const_smul ((1 + ε₂)⁻¹))
      have hω'ts : tsupport ω' ⊆ O₂ :=
        (tsupport_comp_subset (g := fun y => L y) (map_zero L) ψ).trans hψts
      have hω'c : HasCompactSupport ω' := hψcs.comp_left (g := fun y => L y) (map_zero L)
      have hω'cont : Continuous ω' := L.continuous.comp hψc
      have hO₂W : O₂ ⊆ W ∩ U := subset_closure.trans hO₂V
      refine ⟨⟨ω', ⟨hω'd, hω'c⟩, hω'ts.trans (hO₂W.trans inter_subset_right)⟩,
        ⟨hω'ts.trans (hO₂W.trans inter_subset_left), fun x => ?_⟩, ?_⟩
      · change euclideanCovectorNorm (L (ψ x)) ≤ 1
        rw [hLnorm]
        exact hψ1 x
      · rw [hT]
        change (∫ x in K ∩ M, θ x ∂H) - ε ≤ ∫ x in M, θ x * ξ x (ω' x) ∂H
        have hg₁ : Integrable (K.indicator θ) (H.restrict M) := by
          rw [integrable_indicator_iff hKm, IntegrableOn, Measure.restrict_restrict hKm]
          exact hθK
        have hξω : AEStronglyMeasurable (fun x => ξ x (ω' x)) (H.restrict M) :=
          (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
            (hR.aestronglyMeasurable.prodMk hω'cont.aestronglyMeasurable)
        have hξω1 : ∀ᵐ x ∂(H.restrict M), ‖ξ x (ω' x)‖ ≤ 1 := by
          filter_upwards [hpt] with x hx
          rw [Real.norm_eq_abs]
          exact (hx.1 _).trans ((hLnorm _).trans_le (hψ1 x))
        have hω'0 : ∀ x, x ∉ K' → ω' x = 0 := fun x hx =>
          image_eq_zero_of_notMem_tsupport fun h => hx (subset_closure (hω'ts h))
        have hg₂ : Integrable (fun x => θ x * ξ x (ω' x)) (H.restrict M) := by
          have h1 : Integrable (K'.indicator θ) (H.restrict M) := by
            rw [integrable_indicator_iff hK'm, IntegrableOn, Measure.restrict_restrict hK'm]
            exact hθK'
          refine (h1.mul_bdd hξω hξω1).congr (Eventually.of_forall fun x => ?_)
          by_cases hx : x ∈ K'
          · simp only [indicator_of_mem hx]
          · simp only [indicator_of_notMem hx, hω'0 x hx, map_zero, mul_zero]
        have hint : (∫ x in K ∩ M, θ x ∂H) = ∫ x in M, K.indicator θ x ∂H := by
          rw [integral_indicator hKm, Measure.restrict_restrict hKm]
        have hkey : ∫⁻ x in M, ENNReal.ofReal ‖K.indicator θ x - θ x * ξ x (ω' x)‖ ∂H ≤
            ENNReal.ofReal ε := by
          have hθm : AEMeasurable (fun x => ENNReal.ofReal (θ x)) (H.restrict (K' ∩ M)) :=
            hθK'.aestronglyMeasurable.aemeasurable.ennreal_ofReal
          have hfK' : AEStronglyMeasurable f (H.restrict (K' ∩ M)) :=
            hfM.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
          have hgm : AEMeasurable (fun x => ENNReal.ofReal ‖f x - ψ x‖) (H.restrict (K' ∩ M)) :=
            (hfK'.sub hψc.aestronglyMeasurable).norm.aemeasurable.ennreal_ofReal
          have hfγ₀ : AEStronglyMeasurable (f - γ₀) ν :=
            (hfM.mono_ac hνac).sub hγ₀c.aestronglyMeasurable
          have hγ₀ε' : ∫⁻ x, ‖f x - γ₀ x‖ₑ ∂ν ≤ ENNReal.ofReal ε₁ := by
            rw [eLpNorm_one_eq_lintegral_eNorm hfγ₀] at hγ₀ε
            exact hγ₀ε
          calc ∫⁻ x in M, ENNReal.ofReal ‖K.indicator θ x - θ x * ξ x (ω' x)‖ ∂H
              ≤ ∫⁻ x in M, K'.indicator
                  (fun x => ENNReal.ofReal (θ x) * ENNReal.ofReal ‖f x - ψ x‖) x ∂H := by
                apply lintegral_mono_ae
                filter_upwards [hpt, ae_restrict_mem₀ hR.nullMeasurableSet] with x hx hxM
                have hθx := hR.pos x hxM
                have hid : K.indicator θ x - θ x * ξ x (ω' x) = θ x * ξ x (L (f x - ψ x)) := by
                  rw [map_sub L, map_sub (ξ x)]
                  by_cases hxK : x ∈ K
                  · rw [indicator_of_mem hxK, hf, indicator_of_mem hxK, hx.2.2]
                    ring
                  · rw [indicator_of_notMem hxK, hf, indicator_of_notMem hxK, map_zero, map_zero]
                    ring
                rw [hid]
                by_cases hxK' : x ∈ K'
                · rw [indicator_of_mem hxK', ← ENNReal.ofReal_mul hθx.le]
                  apply ENNReal.ofReal_le_ofReal
                  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hθx]
                  exact mul_le_mul_of_nonneg_left ((hx.1 _).trans (hLnorm _).le) hθx.le
                · have hf0 : f x = 0 := indicator_of_notMem (fun h => hxK' (hKK' h)) _
                  have hψ0 : ψ x = 0 :=
                    image_eq_zero_of_notMem_tsupport fun h => hxK' (subset_closure (hψts h))
                  rw [indicator_of_notMem hxK', hf0, hψ0, sub_zero, map_zero, map_zero, mul_zero,
                    norm_zero, ENNReal.ofReal_zero]
            _ = ∫⁻ x, ENNReal.ofReal ‖f x - ψ x‖ ∂ν := by
                rw [lintegral_indicator hK'm, Measure.restrict_restrict hK'm]
                exact (lintegral_withDensity_eq_lintegral_mul₀ hθm hgm).symm
            _ ≤ ∫⁻ x, (2 * ‖f x - γ₀ x‖ₑ + ENNReal.ofReal (2 * ε₂)) ∂ν := by
                apply lintegral_mono_ae
                filter_upwards [hνac.ae_le hf1] with x hx
                have h1 : ‖f x - ψ x‖ ≤ 2 * ‖f x - γ₀ x‖ + 2 * ε₂ :=
                  calc ‖f x - ψ x‖ ≤ ‖f x - γ x‖ + ‖γ x - ψ x‖ :=
                        norm_sub_le_norm_sub_add_norm_sub _ _ _
                    _ ≤ 2 * ‖f x - γ₀ x‖ + 2 * ε₂ := by
                        rw [norm_sub_rev (f x) (γ x), norm_sub_rev (f x) (γ₀ x),
                          norm_sub_rev (γ x) (ψ x)]
                        exact add_le_add (hγf x hx) (hψγ x)
                calc ENNReal.ofReal ‖f x - ψ x‖ ≤ ENNReal.ofReal (2 * ‖f x - γ₀ x‖ + 2 * ε₂) :=
                      ENNReal.ofReal_le_ofReal h1
                  _ = 2 * ‖f x - γ₀ x‖ₑ + ENNReal.ofReal (2 * ε₂) := by
                      rw [ENNReal.ofReal_add (by positivity) (by positivity),
                        ENNReal.ofReal_mul (by norm_num), ofReal_norm, ENNReal.ofReal_ofNat]
            _ = 2 * ∫⁻ x, ‖f x - γ₀ x‖ₑ ∂ν + ENNReal.ofReal (2 * ε₂) * ν univ := by
                rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by norm_num),
                  lintegral_const]
            _ ≤ 2 * ENNReal.ofReal ε₁ + ENNReal.ofReal (2 * ε₂) * ENNReal.ofReal C := by
                rw [hC, ENNReal.ofReal_toReal (measure_ne_top ν univ)]
                gcongr
            _ = ENNReal.ofReal (2 * ε₁ + 2 * ε₂ * C) := by
                rw [ENNReal.ofReal_add (by positivity) (by positivity),
                  ENNReal.ofReal_mul (p := 2 * ε₂) (q := C) (by positivity),
                  ENNReal.ofReal_mul (p := 2) (q := ε₁) (by norm_num), ENNReal.ofReal_ofNat]
            _ ≤ ENNReal.ofReal ε := by
                apply ENNReal.ofReal_le_ofReal
                have h1 : ε₂ * C + ε₂ = (ε : ℝ) / 4 := by
                  rw [hε₂]
                  field_simp
                rw [hε₁]
                linarith
        have h1 := norm_integral_le_lintegral_norm (μ := H.restrict M)
          (fun x => K.indicator θ x - θ x * ξ x (ω' x))
        rw [integral_sub hg₁ hg₂] at h1
        have h2 := (Real.le_norm_self _).trans
          (h1.trans (ENNReal.toReal_le_of_le_ofReal hε0.le hkey))
        rw [hint]
        linarith
    calc ENNReal.ofReal (∫ x in K ∩ M, θ x ∂H) ≤ ENNReal.ofReal (T ω + ε) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (T ω) + ENNReal.ofReal ε := ENNReal.ofReal_add_le
      _ = ENNReal.ofReal (T ω) + ε := by rw [ENNReal.ofReal_coe_nnreal]
      _ ≤ T.massOn W + ε := add_le_add_left (T.le_massOn hωad) _
  have hge : ∫⁻ x in M ∩ W, ENNReal.ofReal (θ x) ∂H ≤ T.massOn W := by
    have hVo : IsOpen (W ∩ U) := hW.inter hU
    obtain ⟨F, hFc, hFV, hFU, hFm⟩ := hVo.exists_iUnion_isClosed
    set Kk : ℕ → Set (EuclideanSpace ℝ (Fin P)) := fun k => F k ∩ closedBall 0 k with hKk
    have hKkc : ∀ k, IsCompact (Kk k) := fun k =>
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin P)) (k : ℝ)).inter_left (hFc k)
    have hKkV : ∀ k, Kk k ⊆ W ∩ U := fun k => inter_subset_left.trans (hFV k)
    have hKkm : Monotone Kk := fun k l hkl =>
      inter_subset_inter (hFm hkl) (Metric.closedBall_subset_closedBall (by exact_mod_cast hkl))
    have hKkU : ⋃ k, Kk k = W ∩ U := by
      refine Subset.antisymm (iUnion_subset hKkV) fun x hx => ?_
      rw [← hFU] at hx
      obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp hx
      obtain ⟨k₁, hk₁⟩ := exists_nat_ge ‖x‖
      refine mem_iUnion.mpr ⟨max k₀ k₁, hFm (le_max_left _ _) hk₀, ?_⟩
      rw [mem_closedBall, dist_zero_right]
      exact hk₁.trans (by exact_mod_cast le_max_right _ _)
    set ν₀ : Measure (EuclideanSpace ℝ (Fin P)) := (H.restrict M).withDensity (fun x => ENNReal.ofReal (θ x))
      with hν₀
    have hν₀A : ∀ A : Set (EuclideanSpace ℝ (Fin P)), MeasurableSet A →
        ν₀ A = ∫⁻ x in A ∩ M, ENNReal.ofReal (θ x) ∂H := by
      intro A hA
      rw [hν₀, withDensity_apply _ hA, Measure.restrict_restrict hA]
    have hMW : M ∩ W = (W ∩ U) ∩ M := by
      ext x
      constructor
      · rintro ⟨hxM, hxW⟩
        exact ⟨⟨hxW, hR.subset hxM⟩, hxM⟩
      · rintro ⟨⟨hxW, -⟩, hxM⟩
        exact ⟨hxM, hxW⟩
    rw [hMW, ← hν₀A _ hVo.measurableSet, ← hKkU, hKkm.measure_iUnion]
    refine iSup_le fun k => ?_
    rw [hν₀A _ (hKkc k).isClosed.measurableSet]
    exact hmain (Kk k) (hKkc k) (hKkV k)
  exact le_antisymm hle hge

theorem simpleNVector_orthonormal_basis_eq_abs :
    ∀ (P n : ℕ) (τ τ' : Fin n → EuclideanSpace ℝ (Fin P)), Orthonormal ℝ τ → Orthonormal ℝ τ' →
      Submodule.span ℝ (range τ) = Submodule.span ℝ (range τ') →
      simpleNVector τ' = simpleNVector τ ∨ simpleNVector τ' = -simpleNVector τ := by
  intro P n τ τ' hτ hτ' hspan
  set Q : Submodule ℝ (EuclideanSpace ℝ (Fin P)) := Submodule.span ℝ (range τ)
  let b : Module.Basis (Fin n) ℝ Q := Module.Basis.span hτ.linearIndependent
  let b' : Module.Basis (Fin n) ℝ Q :=
    (Module.Basis.span hτ'.linearIndependent).map (LinearEquiv.ofEq _ _ hspan.symm)
  have hb : Q.subtype ∘ b = τ :=
    funext fun i => Module.Basis.coe_span_apply hτ.linearIndependent i
  have hb' : Q.subtype ∘ b' = τ' := by
    funext i
    simp [b']
  have hbo : Orthonormal ℝ b := by
    rw [← Q.subtypeₗᵢ.orthonormal_comp_iff, Submodule.coe_subtypeₗᵢ, hb]
    exact hτ
  have hbo' : Orthonormal ℝ b' := by
    rw [← Q.subtypeₗᵢ.orthonormal_comp_iff, Submodule.coe_subtypeₗᵢ, hb']
    exact hτ'
  have key : ∀ ω : Covector (EuclideanSpace ℝ (Fin P)) n, ω τ' = b.det b' * ω τ := by
    intro ω
    have h := DFunLike.congr_fun
      ((ω.toAlternatingMap.compLinearMap Q.subtype).eq_smul_basis_det b) ⇑b'
    rw [smul_apply, smul_eq_mul] at h
    change ω (Q.subtype ∘ b') = ω (Q.subtype ∘ b) * b.det b' at h
    rw [hb, hb'] at h
    rw [h, mul_comm]
  have hd : b.det b' = 1 ∨ b.det b' = -1 := by
    simpa using (b.toOrthonormalBasis hbo).det_to_matrix_orthonormalBasis_real
      (b'.toOrthonormalBasis hbo')
  rcases hd with hd | hd
  · left
    refine ContinuousLinearMap.ext fun ω => ?_
    rw [simpleNVector_apply, simpleNVector_apply, key ω, hd, one_mul]
  · right
    refine ContinuousLinearMap.ext fun ω => ?_
    rw [_root_.neg_apply, simpleNVector_apply, simpleNVector_apply, key ω, hd, neg_one_mul]

theorem orientation_eq_or_eq_neg :
    ∀ (P n : ℕ) (U M₁ M₂ : Set (EuclideanSpace ℝ (Fin P))) (θ₁ θ₂ : EuclideanSpace ℝ (Fin P) → ℝ)
      (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n),
      IsRectifiableTriple U n M₁ θ₁ ξ₁ → IsRectifiableTriple U n M₂ θ₂ ξ₂ →
      (∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M₁ ∩ M₂)), ∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin P)),
        HasWeightedApproximateTangentSpaceAt n M₁ θ₁ x Q →
          HasWeightedApproximateTangentSpaceAt n M₂ θ₂ x Q) →
      ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M₁ ∩ M₂)), ξ₁ x = ξ₂ x ∨ ξ₁ x = -ξ₂ x := by
  intro P n U M₁ M₂ θ₁ θ₂ ξ₁ ξ₂ h₁ h₂ htan
  have hmem : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M₁ ∩ M₂)), x ∈ M₁ ∩ M₂ :=
    ae_restrict_mem₀ (h₁.nullMeasurableSet.inter h₂.nullMeasurableSet)
  have ho₁ := ae_restrict_of_ae_restrict_of_subset (inter_subset_left : M₁ ∩ M₂ ⊆ M₁) h₁.orients
  have ho₂ := ae_restrict_of_ae_restrict_of_subset (inter_subset_right : M₁ ∩ M₂ ⊆ M₂) h₂.orients
  filter_upwards [hmem, ho₁, ho₂, htan] with x hx hx₁ hx₂ hQ
  obtain ⟨τ, hτ, hT, hξ₁⟩ := hx₁
  obtain ⟨τ', hτ', hT', hξ₂⟩ := hx₂
  have hspan : Submodule.span ℝ (range τ) = Submodule.span ℝ (range τ') :=
    (hQ _ hT).unique (h₂.pos x hx.2).ne' hT'
  have hnn : ∀ v : NVector (EuclideanSpace ℝ (Fin P)) n, - -v = v := fun v => neg_neg v
  rcases simpleNVector_orthonormal_basis_eq_abs P n τ τ' hτ hτ' hspan with hs | hs <;>
    rcases hξ₁ with hξ₁ | hξ₁ <;> rcases hξ₂ with hξ₂ | hξ₂ <;> rw [hξ₁, hξ₂, hs] <;>
    first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | exact Or.inl (hnn _).symm
    | exact Or.inr (hnn _).symm

private theorem overlap_finite :
    ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U →
      ∀ (M : ℕ → Set (EuclideanSpace ℝ (Fin P))) (θ : ℕ → EuclideanSpace ℝ (Fin P) → ℝ) (c : ℕ → ℤ), (∀ r, M r ⊆ U) →
        (∀ r, NullMeasurableSet (M r) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) →
        (∀ r, ∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U →
          IntegrableOn (θ r) (M r ∩ K) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) →
        (∀ r, ∀ x ∈ M r, 1 ≤ θ r x) →
        (∀ W, IsCompactlyContainedOpen W U →
          (∑' r, ((c r).natAbs : ℝ≥0∞) *
            ∫⁻ x in M r ∩ W, ENNReal.ofReal (θ r x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) < ∞) →
        (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U →
          (∫⁻ x in K, ∑' r, ((c r).natAbs : ℝ≥0∞) *
            (M r).indicator (fun y => ENNReal.ofReal (θ r y)) x
              ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) < ∞) ∧
        ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))), {r | c r ≠ 0 ∧ x ∈ M r}.Finite := by
  intro P n U hU M θ c hMU hMnull hint hθ1 hsum
  set H : Measure (EuclideanSpace ℝ (Fin P)) := (μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))
  set g : ℕ → EuclideanSpace ℝ (Fin P) → ℝ≥0∞ := fun r x =>
    ((c r).natAbs : ℝ≥0∞) * (M r).indicator (fun y => ENNReal.ofReal (θ r y)) x with hg
  set Θ : EuclideanSpace ℝ (Fin P) → ℝ≥0∞ := fun x => ∑' r, g r x with hΘ
  have hW : ∀ W, IsCompactlyContainedOpen W U →
      AEMeasurable Θ (H.restrict W) ∧ ∫⁻ x in W, Θ x ∂H < ∞ := by
    intro W hWcc
    obtain ⟨hWo, hWc, hWU⟩ := hWcc
    have hnull : ∀ r, NullMeasurableSet (M r) (H.restrict W) := fun r =>
      (hMnull r).mono Measure.restrict_le_self
    have hterm : ∀ r, AEMeasurable (g r) (H.restrict W) := by
      intro r
      have hi : IntegrableOn (θ r) (M r ∩ W) H :=
        (hint r _ hWc hWU).mono_set (inter_subset_inter_right _ subset_closure)
      have hmeas : AEMeasurable (fun y => ENNReal.ofReal (θ r y))
          ((H.restrict W).restrict (M r)) := by
        rw [Measure.restrict_restrict' hWo.measurableSet]
        exact hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      exact ((aemeasurable_indicator_iff₀ (hnull r)).2 hmeas).const_mul _
    refine ⟨AEMeasurable.tsum hterm, ?_⟩
    have hEq : ∫⁻ x in W, Θ x ∂H =
        ∑' r, ((c r).natAbs : ℝ≥0∞) * ∫⁻ x in M r ∩ W, ENNReal.ofReal (θ r x) ∂H := by
      rw [hΘ, lintegral_tsum hterm]
      refine tsum_congr fun r => ?_
      rw [hg, lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), lintegral_indicator₀ (hnull r),
        Measure.restrict_restrict' hWo.measurableSet]
    rw [hEq]
    exact hsum W ⟨hWo, hWc, hWU⟩
  have hcover : ∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U →
      ∃ W, IsCompactlyContainedOpen W U ∧ K ⊆ W := by
    intro K hK hKU
    obtain ⟨W, hWo, hKW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
    exact ⟨W, ⟨hWo, hWc, hWU⟩, hKW⟩
  refine ⟨fun K hK hKU => ?_, ?_⟩
  · obtain ⟨W, hWcc, hKW⟩ := hcover K hK hKU
    exact (lintegral_mono_set hKW).trans_lt (hW W hWcc).2
  set N : Set (EuclideanSpace ℝ (Fin P)) := {x | x ∈ U ∧ Θ x = ∞}
  have hN0 : H N = 0 := by
    refine measure_null_of_locally_null N fun x hx => ?_
    obtain ⟨W, hWcc, hxW⟩ := hcover {x} isCompact_singleton (singleton_subset_iff.2 hx.1)
    obtain ⟨hmeas, hfin⟩ := hW W hWcc
    have hae : ∀ᵐ y ∂H, y ∈ W → Θ y < ∞ :=
      (ae_restrict_iff' hWcc.1.measurableSet).1 (ae_lt_top' hmeas hfin.ne)
    refine ⟨N ∩ W, inter_mem_nhdsWithin N (hWcc.1.mem_nhds (hxW rfl)), ?_⟩
    refine measure_mono_null (fun y hy => ?_) (ae_iff.1 hae)
    simp only [mem_ofPred_eq, not_imp, not_lt, top_le_iff]
    exact ⟨hy.2, hy.1.2⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hxN
  by_cases hxU : x ∈ U
  · have hΘx : Θ x ≠ ∞ := fun h => hxN ⟨hxU, h⟩
    refine (ENNReal.finite_const_le_of_tsum_ne_top hΘx one_ne_zero).subset ?_
    rintro r ⟨hc, hxM⟩
    have h1 : (1 : ℝ≥0∞) ≤ ((c r).natAbs : ℝ≥0∞) := by
      exact_mod_cast Int.natAbs_pos.2 hc
    have h2 : (1 : ℝ≥0∞) ≤ (M r).indicator (fun y => ENNReal.ofReal (θ r y)) x := by
      rw [indicator_of_mem hxM]
      simpa using ENNReal.ofReal_le_ofReal (hθ1 r x hxM)
    simpa [hg] using mul_le_mul' h1 h2
  · exact finite_empty.subset fun r hr => hxU (hMU r hr.2)

private theorem term_bound :
    ∀ (P n : ℕ) (U W M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n)
      (ω : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) n) (B : ℝ), IsRectifiableTriple U n M θ ξ →
      IsCompactlyContainedOpen W U → Continuous ω → tsupport ω ⊆ W → (∀ x, ‖ω x‖ ≤ B) →
      AEStronglyMeasurable (M.indicator fun x => θ x * ξ x (ω x)) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) ∧
      ∫⁻ x, ‖M.indicator (fun y => θ y * ξ y (ω y)) x‖ₑ ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) ≤
        ENNReal.ofReal B * ∫⁻ x in M ∩ W, ENNReal.ofReal (θ x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := by
  intro P n U W M θ ξ ω B htri hW hω hωW hB
  obtain ⟨hWo, hLc, hLU⟩ := hW
  set g : EuclideanSpace ℝ (Fin P) → ℝ := fun x => θ x * ξ x (ω x)
  have hg0 : ∀ x, x ∉ W → g x = 0 := by
    intro x hx
    have hωx : ω x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hωW h)
    change θ x * ξ x (ω x) = 0
    rw [hωx, map_zero, mul_zero]
  have hML : NullMeasurableSet (M ∩ closure W) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) :=
    htri.nullMeasurableSet.inter isClosed_closure.measurableSet.nullMeasurableSet
  have hMW : NullMeasurableSet (M ∩ W) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) :=
    htri.nullMeasurableSet.inter hWo.measurableSet.nullMeasurableSet
  have hG : M.indicator g = (M ∩ closure W).indicator g := by
    funext x
    by_cases hxL : x ∈ closure W
    · by_cases hxM : x ∈ M <;> simp [Set.indicator, hxL, hxM]
    · simp [Set.indicator, hxL, hg0 x fun hxW => hxL (subset_closure hxW)]
  refine ⟨?_, ?_⟩
  · have hθ : AEStronglyMeasurable θ ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M ∩ closure W)) :=
      (htri.integrableOn (closure W) hLc hLU).aestronglyMeasurable
    have hξ : AEStronglyMeasurable ξ ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M ∩ closure W)) :=
      htri.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
    have hev : Continuous fun p : NVector (EuclideanSpace ℝ (Fin P)) n × Covector (EuclideanSpace ℝ (Fin P)) n => p.1 p.2 :=
      isBoundedBilinearMap_apply.continuous
    rw [hG, aestronglyMeasurable_indicator_iff₀ hML]
    exact hθ.mul (hev.comp_aestronglyMeasurable (hξ.prodMk hω.aestronglyMeasurable))
  · have hae : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))), ‖M.indicator g x‖ₑ ≤
        (M ∩ W).indicator (fun y => ENNReal.ofReal B * ENNReal.ofReal (θ y)) x := by
      filter_upwards [(ae_restrict_iff'₀ htri.nullMeasurableSet).1 htri.orients] with x hx
      by_cases hxM : x ∈ M
      · by_cases hxW : x ∈ W
        · obtain ⟨τ, hτ, -, hξx⟩ := hx hxM
          have hθx : 0 < θ x := htri.pos x hxM
          have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x)
          have hsimple : |ξ x (ω x)| ≤ ‖ω x‖ := by
            have h1 : |simpleNVector τ (ω x)| ≤ ‖ω x‖ := by
              rw [simpleNVector_apply, ← Real.norm_eq_abs]
              calc ‖(ω x) τ‖ ≤ ‖ω x‖ * ∏ i, ‖τ i‖ := (ω x).le_opNorm τ
                _ = ‖ω x‖ := by simp [hτ.1]
            rcases hξx with h | h
            · rw [h]
              exact h1
            · rw [h]
              simpa [abs_neg] using h1
          have hub : |ξ x (ω x)| ≤ B := hsimple.trans (hB x)
          rw [Set.indicator_of_mem hxM, Set.indicator_of_mem (show x ∈ M ∩ W from ⟨hxM, hxW⟩)]
          change ‖θ x * ξ x (ω x)‖ₑ ≤ ENNReal.ofReal B * ENNReal.ofReal (θ x)
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hB0, abs_mul, abs_of_pos hθx,
            mul_comm B]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hub hθx.le)
        · simp [Set.indicator_of_mem hxM, hg0 x hxW]
      · simp [Set.indicator_of_notMem hxM]
    calc ∫⁻ x, ‖M.indicator g x‖ₑ ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))
        ≤ ∫⁻ x, (M ∩ W).indicator (fun y => ENNReal.ofReal B * ENNReal.ofReal (θ y)) x
            ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := lintegral_mono_ae hae
      _ = ∫⁻ x in M ∩ W, ENNReal.ofReal B * ENNReal.ofReal (θ x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) :=
          lintegral_indicator₀ hMW _
      _ = ENNReal.ofReal B * ∫⁻ x in M ∩ W, ENNReal.ofReal (θ x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private theorem tsum_rectifiableCurrentIntegral :
    ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (M : ℕ → Set (EuclideanSpace ℝ (Fin P))) (θ : ℕ → EuclideanSpace ℝ (Fin P) → ℝ)
      (ξ : ℕ → EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n) (c : ℕ → ℤ),
      (∀ r, IsRectifiableTriple U n (M r) (θ r) (ξ r)) →
      (∀ W, IsCompactlyContainedOpen W U → (∑' r, ((c r).natAbs : ℝ≥0∞) *
        ∫⁻ x in M r ∩ W, ENNReal.ofReal (θ r x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) < ∞) →
      ∀ ω : TestFormOn U n, HasSum (fun r => (c r : ℝ) * rectifiableCurrentIntegral n (M r) (θ r) (ξ r) ω)
        (∫ x, ∑' r, (M r).indicator (fun y => (c r : ℝ) * (θ r y * ξ r y
          ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) y))) x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) := by
  intro P n U hU M θ ξ c htri hsum ω
  have hωc : Continuous (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) := ω.2.1.1.continuous
  have hωK : HasCompactSupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) := ω.2.1.2
  obtain ⟨W, hWo, hKW, hLU, hLc⟩ :=
    exists_open_between_and_isCompact_closure hωK.isCompact hU ω.2.2
  have hW : IsCompactlyContainedOpen W U := ⟨hWo, hLc, hLU⟩
  obtain ⟨B, hB⟩ := hωc.bounded_above_of_compact_support hωK
  let G : ℕ → EuclideanSpace ℝ (Fin P) → ℝ := fun r =>
    (M r).indicator fun y => θ r y * ξ r y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) y)
  let F : ℕ → EuclideanSpace ℝ (Fin P) → ℝ := fun r =>
    (M r).indicator fun y => (c r : ℝ) * (θ r y * ξ r y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) y))
  have hFG : ∀ r x, F r x = (c r : ℝ) * G r x := by
    intro r x
    by_cases hx : x ∈ M r <;> simp [F, G, hx]
  have hG : ∀ r, AEStronglyMeasurable (G r) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) ∧
      ∫⁻ x, ‖G r x‖ₑ ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) ≤ ENNReal.ofReal B *
        ∫⁻ x in M r ∩ W, ENNReal.ofReal (θ r x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := fun r =>
    term_bound P n U W (M r) (θ r) (ξ r) (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n)
      B (htri r) hW hωc hKW hB
  have hc : ∀ r, ‖(c r : ℝ)‖ₑ = ((c r).natAbs : ℝ≥0∞) := fun r => by
    rw [Real.eNorm_eq_ofReal_abs, ← Int.cast_abs, ← Nat.cast_natAbs, ENNReal.ofReal_natCast]
  have hFm : ∀ r, AEStronglyMeasurable (F r) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := fun r => by
    have : F r = fun x => (c r : ℝ) * G r x := funext (hFG r)
    rw [this]
    exact (hG r).1.const_mul _
  have hFle : ∀ r, ∫⁻ x, ‖F r x‖ₑ ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) ≤ ENNReal.ofReal B *
      (((c r).natAbs : ℝ≥0∞) *
        ∫⁻ x in M r ∩ W, ENNReal.ofReal (θ r x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) := fun r =>
    calc ∫⁻ x, ‖F r x‖ₑ ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))
        = ∫⁻ x, ((c r).natAbs : ℝ≥0∞) * ‖G r x‖ₑ ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := by
          simp_rw [hFG r, eNorm_mul, hc]
      _ = ((c r).natAbs : ℝ≥0∞) * ∫⁻ x, ‖G r x‖ₑ ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) :=
          lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)
      _ ≤ ((c r).natAbs : ℝ≥0∞) * (ENNReal.ofReal B *
            ∫⁻ x in M r ∩ W, ENNReal.ofReal (θ r x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) := by
          gcongr
          exact (hG r).2
      _ = _ := mul_left_comm _ _ _
  have hFsum : ∑' r, ∫⁻ x, ‖F r x‖ₑ ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := B))
      (hsum W hW).ne) ?_
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum hFle
  have hFi : ∀ r, Integrable (F r) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := fun r =>
    ⟨hFm r, (le_tsum (fun r => ∫⁻ x, ‖F r x‖ₑ ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) r).trans_lt
      (lt_top_iff_ne_top.2 hFsum)⟩
  have hFs : Summable fun r => ∫ x, ‖F r x‖ ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) :=
    (ENNReal.summable_toReal hFsum).congr fun r => (integral_norm_eq_lintegral_eNorm (hFm r)).symm
  have hint : ∀ r, ∫ x, F r x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) =
      (c r : ℝ) * rectifiableCurrentIntegral n (M r) (θ r) (ξ r) ω := fun r => by
    simp only [F]
    rw [integral_indicator₀ (htri r).nullMeasurableSet, integral_const_mul]
    rfl
  have hS := hasSum_integral_of_summable_integral_norm hFi hFs
  simp only [hint] at hS
  exact hS

theorem combine_integer_multiplicity : ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → (∀ (M₁ M₂ : Set (EuclideanSpace ℝ (Fin P))) (θ₁ θ₂ : EuclideanSpace ℝ (Fin P) → ℝ), M₁ ⊆ U → M₂ ⊆ U → NullMeasurableSet M₁ (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) → NullMeasurableSet M₂ (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) → (∀ x ∈ M₁, 0 < θ₁ x) → (∀ x ∈ M₂, 0 < θ₂ x) → (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → IntegrableOn θ₁ (M₁ ∩ K) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) → (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → IntegrableOn θ₂ (M₂ ∩ K) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) → ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M₁ ∩ M₂)), ∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin P)), HasWeightedApproximateTangentSpaceAt n M₁ θ₁ x Q → HasWeightedApproximateTangentSpaceAt n M₂ θ₂ x Q) → ∀ (M : ℕ → Set (EuclideanSpace ℝ (Fin P))) (θ : ℕ → EuclideanSpace ℝ (Fin P) → ℝ) (ξ : ℕ → EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n) (c : ℕ → ℤ), (∀ r, IsRectifiableTriple U n (M r) (θ r) (ξ r)) → (∀ r, ∀ x ∈ M r, ∃ k : ℕ, θ r x = k) → (∀ W, IsCompactlyContainedOpen W U → (∑' r, ((c r).natAbs : ℝ≥0∞) * ∫⁻ x in M r ∩ W, ENNReal.ofReal (θ r x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) < ∞) → ∃ (M' : Set (EuclideanSpace ℝ (Fin P))) (θ' : EuclideanSpace ℝ (Fin P) → ℝ) (ξ' : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n), IsRectifiableTriple U n M' θ' ξ' ∧ (∀ x ∈ M', ∃ k : ℕ, θ' x = k) ∧ ∀ ω : TestFormOn U n, HasSum (fun r => (c r : ℝ) * rectifiableCurrentIntegral n (M r) (θ r) (ξ r) ω) (rectifiableCurrentIntegral n M' θ' ξ' ω) := by
  intro P n U hU hTL M θ ξ c hT hθN hsum
  classical
  have : TopologicalSpace.PseudoMetrizableSpace (NVector (EuclideanSpace ℝ (Fin P)) n) := by
    let u : UniformSpace (NVector (EuclideanSpace ℝ (Fin P)) n) := PseudoMetricSpace.toUniformSpace
    have : (uniformity (NVector (EuclideanSpace ℝ (Fin P)) n)).IsCountablyGenerated :=
      @EMetric.instIsCountablyGeneratedUniformity _ PseudoMetricSpace.toPseudoEMetricSpace
    exact @UniformSpace.pseudoMetrizableSpace _ u this
  have hθ1 : ∀ r, ∀ x ∈ M r, 1 ≤ θ r x := by
    intro r x hx
    obtain ⟨k, hk⟩ := hθN r x hx
    have hpos := (hT r).pos x hx
    rw [hk] at hpos ⊢
    have hk0 : 0 < k := by exact_mod_cast hpos
    exact_mod_cast hk0
  obtain ⟨hΘ, hfin⟩ := overlap_finite P n U hU M θ c
    (fun r => (hT r).subset) (fun r => (hT r).nullMeasurableSet) (fun r => (hT r).integrableOn)
    hθ1 hsum
  have horient : ∀ r, ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))), x ∈ M r →
      ∃ τ : Fin n → EuclideanSpace ℝ (Fin P), Orthonormal ℝ τ ∧
        HasWeightedApproximateTangentSpaceAt n (M r) (θ r) x (Submodule.span ℝ (range τ)) ∧
        (ξ r x = simpleNVector τ ∨ ξ r x = -simpleNVector τ) := fun r =>
    (ae_restrict_iff'₀ (hT r).nullMeasurableSet).1 (hT r).orients
  have hsign : ∀ r r', ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))), x ∈ M r → x ∈ M r' →
      (ξ r x = ξ r' x ∨ ξ r x = -ξ r' x) := by
    intro r r'
    have h := orientation_eq_or_eq_neg P n U (M r) (M r') (θ r) (θ r') (ξ r) (ξ r')
      (hT r) (hT r') (hTL (M r) (M r') (θ r) (θ r') (hT r).subset (hT r').subset
        (hT r).nullMeasurableSet (hT r').nullMeasurableSet (hT r).pos (hT r').pos
        (hT r).integrableOn (hT r').integrableOn)
    rw [ae_restrict_iff'₀ ((hT r).nullMeasurableSet.inter (hT r').nullMeasurableSet)] at h
    filter_upwards [h] with x hx h1 h2 using hx ⟨h1, h2⟩
  set G : Set (EuclideanSpace ℝ (Fin P)) := {x | {r | c r ≠ 0 ∧ x ∈ M r}.Finite ∧
    (∀ r, x ∈ M r → ∃ τ : Fin n → EuclideanSpace ℝ (Fin P), Orthonormal ℝ τ ∧
        HasWeightedApproximateTangentSpaceAt n (M r) (θ r) x (Submodule.span ℝ (range τ)) ∧
        (ξ r x = simpleNVector τ ∨ ξ r x = -simpleNVector τ)) ∧
    ∀ r r', x ∈ M r → x ∈ M r' → (ξ r x = ξ r' x ∨ ξ r x = -ξ r' x)}
  have hGae : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))), x ∈ G := by
    have h3 : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))), ∀ r r', x ∈ M r → x ∈ M r' →
        (ξ r x = ξ r' x ∨ ξ r x = -ξ r' x) :=
      ae_all_iff.2 fun r => ae_all_iff.2 (hsign r)
    filter_upwards [hfin, ae_all_iff.2 horient, h3] with x h1 h2 h3 using ⟨h1, h2, h3⟩
  have hGnm : NullMeasurableSet G (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) :=
    (NullMeasurableSet.of_null (ae_iff.1 hGae)).of_compl
  let rf : EuclideanSpace ℝ (Fin P) → ℕ := fun x => if h : ∃ r, x ∈ M r then Nat.find h else 0
  have hrf : ∀ r, ∀ x ∈ M r, x ∈ M (rf x) := by
    intro r x hx
    have h : ∃ r, x ∈ M r := ⟨r, hx⟩
    simp only [rf, dite_eq_left h]
    exact Nat.find_spec h
  have hrfA : ∀ r x, x ∈ M r → (∀ r' < r, x ∉ M r') → rf x = r := by
    intro r x hx hlt
    have h : ∃ r, x ∈ M r := ⟨r, hx⟩
    simp only [rf, dite_eq_left h]
    exact (Nat.find_eq_iff h).2 ⟨hx, hlt⟩
  have hMA : (⋃ r, M r) = ⋃ r, M r ∩ ⋂ r' ∈ {r' | r' < r}, (M r')ᶜ := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨r, hr⟩
      have h : ∃ r, x ∈ M r := ⟨r, hr⟩
      exact ⟨Nat.find h, Nat.find_spec h, fun r' hr' => Nat.find_min h hr'⟩
    · rintro ⟨r, hr, -⟩
      exact ⟨r, hr⟩
  let ξh : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n := fun x => ξ (rf x) x
  have hξh : AEStronglyMeasurable ξh
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict (⋃ r, M r)) := by
    rw [hMA, aestronglyMeasurable_iUnion_iff]
    intro r
    have hAnm : NullMeasurableSet (M r ∩ ⋂ r' ∈ {r' | r' < r}, (M r')ᶜ)
        (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) :=
      (hT r).nullMeasurableSet.inter
        (NullMeasurableSet.iInter fun r' => NullMeasurableSet.iInter fun _ =>
          (hT r').nullMeasurableSet.compl)
    refine ((hT r).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl)).congr ?_
    filter_upwards [ae_restrict_mem₀ hAnm] with x hx
    simp only [mem_inter_iff, mem_iInter, mem_compl_iff] at hx
    simp only [ξh, hrfA r x hx.1 hx.2]
  let σ : ℕ → EuclideanSpace ℝ (Fin P) → ℝ := fun r x => if ξ r x = ξh x then 1 else -1
  have hσ : ∀ r, AEStronglyMeasurable (σ r) ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M r)) := by
    intro r
    have hE : NullMeasurableSet {x | ξ r x = ξh x}
        ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M r)) :=
      (hT r).aestronglyMeasurable.nullMeasurableSet_eq_fun
        (hξh.mono_measure (Measure.restrict_mono (subset_iUnion M r) le_rfl))
    rcases hE with ⟨t, ht, hst⟩
    have h := AEStronglyMeasurable.piecewise
      (μ := (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M r))
      (s := t) (f := fun _ => (1 : ℝ)) (g := fun _ => (-1 : ℝ))
      ht.nullMeasurableSet aestronglyMeasurable_const aestronglyMeasurable_const
    refine h.congr ?_
    filter_upwards [hst] with x hx
    simp only [σ, Set.piecewise]
    rw [hx]
  have hθm : ∀ r, AEStronglyMeasurable (θ r) ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M r)) := by
    intro r
    apply LocallyIntegrableOn.aestronglyMeasurable
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x ((hT r).subset hx)
    refine ⟨M r ∩ closedBall x (ε / 2),
      inter_mem_nhdsWithin _ (closedBall_mem_nhds x (half_pos hε)), ?_⟩
    exact (hT r).integrableOn _ (isCompact_closedBall x (ε / 2))
      ((closedBall_subset_ball (half_lt_self hε)).trans hball)
  let t : ℕ → EuclideanSpace ℝ (Fin P) → ℝ := fun r => (M r).indicator fun y => (c r : ℝ) * (σ r y * θ r y)
  have ht : ∀ r, AEStronglyMeasurable (t r) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := fun r =>
    (aestronglyMeasurable_indicator_iff₀ (hT r).nullMeasurableSet).2
      (((hσ r).mul (hθm r)).const_mul _)
  have ht0 : ∀ x r, ¬(c r ≠ 0 ∧ x ∈ M r) → t r x = 0 := by
    intro x r h
    by_cases hx : x ∈ M r
    · have hc : c r = 0 := by
        by_contra hc
        exact h ⟨hc, hx⟩
      simp [t, hx, hc]
    · simp [t, hx]
  let θh : EuclideanSpace ℝ (Fin P) → ℝ := fun x => ∑' r, t r x
  have hθh_sum : ∀ x (hx : x ∈ G), θh x = ∑ r ∈ hx.1.toFinset, t r x := by
    intro x hx
    refine tsum_eq_sum fun r hr => ht0 x r ?_
    rwa [Set.Finite.mem_toFinset] at hr
  have hθh_hasSum : ∀ x ∈ G, HasSum (fun r => t r x) (θh x) := by
    intro x hx
    refine (summable_of_ne_finset_zero (s := hx.1.toFinset) fun r hr => ht0 x r ?_).hasSum
    rwa [Set.Finite.mem_toFinset] at hr
  have hθh : AEStronglyMeasurable θh (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N x => ∑ r ∈ Finset.range N, t r x)
      (fun N => Finset.aestronglyMeasurable_fun_sum _ fun r _ => ht r) ?_
    filter_upwards [hGae] with x hx
    exact (hθh_hasSum x hx).tendsto_sum_nat
  have hterm : ∀ x r, ENNReal.ofReal |t r x| =
      ((c r).natAbs : ℝ≥0∞) * (M r).indicator (fun y => ENNReal.ofReal (θ r y)) x := by
    intro x r
    by_cases hxr : x ∈ M r
    · have hσabs : |σ r x| = 1 := by
        simp only [σ]
        split_ifs <;> simp
      have htx : t r x = (c r : ℝ) * (σ r x * θ r x) := indicator_of_mem hxr _
      rw [indicator_of_mem hxr, htx, abs_mul, abs_mul, hσabs, one_mul,
        abs_of_pos ((hT r).pos x hxr), ENNReal.ofReal_mul (abs_nonneg _), ← Int.cast_abs,
        ← Nat.cast_natAbs, ENNReal.ofReal_natCast]
    · simp [t, hxr]
  have hΘx : ∀ x ∈ G, ENNReal.ofReal |θh x| ≤
      ∑' r, ((c r).natAbs : ℝ≥0∞) * (M r).indicator (fun y => ENNReal.ofReal (θ r y)) x := by
    intro x hx
    rw [hθh_sum x hx]
    calc ENNReal.ofReal |∑ r ∈ hx.1.toFinset, t r x|
        ≤ ENNReal.ofReal (∑ r ∈ hx.1.toFinset, |t r x|) :=
          ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ r ∈ hx.1.toFinset, ENNReal.ofReal |t r x| :=
          ENNReal.ofReal_sum_of_nonneg fun r _ => abs_nonneg _
      _ = ∑ r ∈ hx.1.toFinset,
            ((c r).natAbs : ℝ≥0∞) * (M r).indicator (fun y => ENNReal.ofReal (θ r y)) x :=
          Finset.sum_congr rfl fun r _ => hterm x r
      _ ≤ _ := sum_le_tsum _
  set M' : Set (EuclideanSpace ℝ (Fin P)) := {x | x ∈ G ∧ θh x ≠ 0} with hM'
  set θ' : EuclideanSpace ℝ (Fin P) → ℝ := fun x => |θh x| with hθ'
  set ξ' : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n := fun x => (θh x / |θh x|) • ξh x
  have hM'sub : M' ⊆ ⋃ r, M r := by
    intro x hx
    by_contra hcon
    simp only [mem_iUnion, not_exists] at hcon
    apply hx.2
    have h0 : ∀ r, t r x = 0 := fun r => by simp [t, hcon r]
    simp only [θh, h0, tsum_zero]
  have hM'U : M' ⊆ U := hM'sub.trans (iUnion_subset fun r => (hT r).subset)
  have hM'nm : NullMeasurableSet M' (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := by
    have hM'eq : M' = G ∩ θh ⁻¹' {0}ᶜ := by
      ext x
      simp only [hM', mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff,
        mem_singleton_iff]
    rw [hM'eq]
    exact hGnm.inter (hθh.aemeasurable.nullMeasurable (measurableSet_singleton 0).compl)
  have hθ'pos : ∀ x ∈ M', 0 < θ' x := fun x hx => abs_pos.2 hx.2
  have hθ'N : ∀ x ∈ M', ∃ k : ℕ, θ' x = k := by
    intro x hx
    have hint : ∀ r, ∃ z : ℤ, t r x = z := by
      intro r
      by_cases hxr : x ∈ M r
      · obtain ⟨k, hk⟩ := hθN r x hxr
        have htx : t r x = (c r : ℝ) * (σ r x * θ r x) := indicator_of_mem hxr _
        refine ⟨c r * ((if ξ r x = ξh x then 1 else -1) * k), ?_⟩
        rw [htx, hk]
        simp only [σ]
        split_ifs <;> push_cast <;> ring
      · exact ⟨0, by simp [t, hxr]⟩
    obtain ⟨z, hz⟩ : ∃ z : ℤ, θh x = z := by
      rw [hθh_sum x hx.1]
      exact Finset.sum_induction (fun r => t r x) (fun a : ℝ => ∃ z : ℤ, a = z)
        (fun a b ⟨za, ha⟩ ⟨zb, hb⟩ => ⟨za + zb, by rw [ha, hb, Int.cast_add]⟩)
        ⟨0, by rw [Int.cast_zero]⟩ fun r _ => hint r
    refine ⟨z.natAbs, ?_⟩
    simp only [hθ', hz, Nat.cast_natAbs, Int.cast_abs]
  have hθ'int : ∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U →
      IntegrableOn θ' (M' ∩ K) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := by
    intro K hK hKU
    refine ⟨(continuous_abs.comp_aestronglyMeasurable hθh).restrict, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    calc ∫⁻ x in M' ∩ K, ‖θ' x‖ₑ ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))
        ≤ ∫⁻ x in M' ∩ K, ∑' r, ((c r).natAbs : ℝ≥0∞) *
            (M r).indicator (fun y => ENNReal.ofReal (θ r y)) x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem₀
            (hM'nm.inter hK.isClosed.measurableSet.nullMeasurableSet)] with x hx
          rw [Real.eNorm_eq_ofReal_abs, hθ', abs_abs]
          exact hΘx x hx.1.1
      _ ≤ ∫⁻ x in K, ∑' r, ((c r).natAbs : ℝ≥0∞) *
            (M r).indicator (fun y => ENNReal.ofReal (θ r y)) x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) :=
          lintegral_mono_set inter_subset_right
      _ < ∞ := hΘ K hK hKU
  have hξ'meas : AEStronglyMeasurable ξ' ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M') := by
    have h1 : AEStronglyMeasurable (fun x => θh x / |θh x|) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) :=
      (hθh.aemeasurable.div
        (continuous_abs.measurable.comp_aemeasurable hθh.aemeasurable)).aestronglyMeasurable
    exact h1.restrict.smul (hξh.mono_measure (Measure.restrict_mono hM'sub le_rfl))
  have hloc : ∀ r, ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))), x ∈ M r ∩ M' →
      ∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin P)), HasWeightedApproximateTangentSpaceAt n (M r) (θ r) x Q →
        HasWeightedApproximateTangentSpaceAt n M' θ' x Q := fun r =>
    (ae_restrict_iff'₀ ((hT r).nullMeasurableSet.inter hM'nm)).1
      (hTL (M r) M' (θ r) θ' (hT r).subset hM'U (hT r).nullMeasurableSet hM'nm (hT r).pos
        hθ'pos (hT r).integrableOn hθ'int)
  have horient' : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M'),
      ∃ τ : Fin n → EuclideanSpace ℝ (Fin P), Orthonormal ℝ τ ∧
        HasWeightedApproximateTangentSpaceAt n M' θ' x (Submodule.span ℝ (range τ)) ∧
        (ξ' x = simpleNVector τ ∨ ξ' x = -simpleNVector τ) := by
    rw [ae_restrict_iff'₀ hM'nm]
    filter_upwards [ae_all_iff.2 hloc] with x hlocx hxM'
    obtain ⟨r0, hr0⟩ := mem_iUnion.1 (hM'sub hxM')
    have hxr : x ∈ M (rf x) := hrf r0 x hr0
    obtain ⟨τ, hτ, hTx, hξτ⟩ := hxM'.1.2.1 (rf x) hxr
    refine ⟨τ, hτ, hlocx (rf x) ⟨hxr, hxM'⟩ _ hTx, ?_⟩
    have hsgn : θh x / |θh x| = 1 ∨ θh x / |θh x| = -1 := by
      rcases lt_or_gt_of_ne hxM'.2 with h | h
      · right
        rw [abs_of_neg h, div_neg, div_self hxM'.2]
      · left
        rw [abs_of_pos h, div_self hxM'.2]
    change (θh x / |θh x|) • ξ (rf x) x = simpleNVector τ ∨
      (θh x / |θh x|) • ξ (rf x) x = -simpleNVector τ
    rcases hsgn with h | h <;> rw [h] <;> rcases hξτ with h' | h' <;> rw [h']
    · exact Or.inl (one_smul ℝ _)
    · exact Or.inr (one_smul ℝ _)
    · exact Or.inr (ContinuousLinearMap.ext fun α => by
        simp only [smul_apply, neg_apply, smul_eq_mul, neg_one_mul])
    · exact Or.inl (ContinuousLinearMap.ext fun α => by
        simp only [smul_apply, neg_apply, smul_eq_mul, neg_one_mul, neg_neg])
  refine ⟨M', θ', ξ', ⟨hM'U, hM'nm,
    (DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.countablyRectifiable_iUnion M
      fun r => (hT r).countablyRectifiable).mono hM'sub,
    hθ'pos, hθ'int, hξ'meas, horient'⟩, hθ'N, ?_⟩
  intro ω
  have h := tsum_rectifiableCurrentIntegral P n U hU M θ ξ c hT hsum ω
  convert h using 1
  unfold rectifiableCurrentIntegral
  rw [← integral_indicator₀ hM'nm]
  refine integral_congr_ae ?_
  filter_upwards [hGae] with x hx
  have hterm' : ∀ r, (M r).indicator (fun y => (c r : ℝ) *
      (θ r y * ξ r y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) y))) x =
        t r x * ξh x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) := by
    intro r
    by_cases hxr : x ∈ M r
    · have htx : t r x = (c r : ℝ) * (σ r x * θ r x) := indicator_of_mem hxr _
      rw [indicator_of_mem hxr, htx]
      have hs := hx.2.2 r (rf x) hxr (hrf r x hxr)
      simp only [σ]
      split_ifs with heq
      · rw [heq]
        ring
      · rcases hs with hs | hs
        · exact absurd hs heq
        · change (c r : ℝ) * (θ r x * ξ r x _) = (c r : ℝ) * (-1 * θ r x) * ξ (rf x) x _
          rw [hs, neg_apply]
          ring
    · simp [t, hxr]
  rw [tsum_congr hterm', tsum_mul_right]
  change _ = θh x * ξh x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x)
  by_cases hxM' : x ∈ M'
  · rw [indicator_of_mem hxM']
    have hne : |θh x| ≠ 0 := abs_ne_zero.2 hxM'.2
    simp only [θ', ξ', smul_apply, smul_eq_mul]
    field_simp
  · rw [indicator_of_notMem hxM']
    have h0 : θh x = 0 := by
      by_contra hne
      exact hxM' ⟨hx, hne⟩
    change (0 : ℝ) = θh x * _
    rw [h0, zero_mul]

private theorem weighted_diff_bound :
    ∀ (P n : ℕ) (M₁ M₂ : Set (EuclideanSpace ℝ (Fin P))) (θ₁ θ₂ φ : EuclideanSpace ℝ (Fin P) → ℝ) (x : EuclideanSpace ℝ (Fin P)) (c ρ s K : ℝ),
      NullMeasurableSet M₁ (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) →
      NullMeasurableSet M₂ (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) →
      IntegrableOn θ₁ (M₁ ∩ closedBall x ρ) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) →
      IntegrableOn θ₂ (M₂ ∩ closedBall x ρ) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) →
      Continuous φ → (∀ z, ‖φ z‖ ≤ K) → (∀ z, z ∉ closedBall x s → φ z = 0) → s ≤ ρ →
      ‖(∫ z in M₂, φ z * θ₂ z ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) -
          c * ∫ z in M₁, φ z * θ₁ z ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))‖ₑ ≤
        ENNReal.ofReal K * ∫⁻ z in closedBall x s,
          ‖M₂.indicator θ₂ z - c * M₁.indicator θ₁ z‖ₑ ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := by
  intro P n M₁ M₂ θ₁ θ₂ φ x c ρ s K hM₁ hM₂ hθ₁ hθ₂ hφ hφK hφs hsρ
  set μ : Measure (EuclideanSpace ℝ (Fin P)) := μHE[n]
  have hφρ : ∀ z, z ∉ closedBall x ρ → φ z = 0 := fun z hz =>
    hφs z fun hzs => hz (closedBall_subset_closedBall hsρ hzs)
  have key : ∀ (M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ), NullMeasurableSet M μ →
      IntegrableOn θ (M ∩ closedBall x ρ) μ →
      (∫ z in M, φ z * θ z ∂μ) = ∫ z, φ z * M.indicator θ z ∂μ ∧
        Integrable (fun z => φ z * M.indicator θ z) μ := by
    intro M θ hM hθ
    refine ⟨?_, ?_⟩
    · rw [← integral_indicator₀ hM]
      congr 1
      funext z
      exact indicator_mul_right M φ θ
    · have hint : Integrable ((M ∩ closedBall x ρ).indicator θ) μ :=
        hθ.integrable_indicator₀ (hM.inter measurableSet_closedBall.nullMeasurableSet)
      refine (hint.bdd_mul hφ.aestronglyMeasurable (ae_of_all _ hφK)).congr
        (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ closedBall x ρ
      · by_cases hzM : z ∈ M
        · simp [indicator_of_mem hzM, indicator_of_mem (mem_inter hzM hz)]
        · simp [indicator_of_notMem hzM, indicator_of_notMem fun h : z ∈ M ∩ _ => hzM h.1]
      · simp [hφρ z hz]
  obtain ⟨h₁eq, h₁int⟩ := key M₁ θ₁ hM₁ hθ₁
  obtain ⟨h₂eq, h₂int⟩ := key M₂ θ₂ hM₂ hθ₂
  have hlin : (∫ z in M₂, φ z * θ₂ z ∂μ) - c * ∫ z in M₁, φ z * θ₁ z ∂μ =
      ∫ z, φ z * (M₂.indicator θ₂ z - c * M₁.indicator θ₁ z) ∂μ := by
    rw [h₁eq, h₂eq, ← integral_const_mul, ← integral_sub h₂int (h₁int.const_mul c)]
    congr 1
    funext z
    ring
  rw [hlin]
  calc ‖∫ z, φ z * (M₂.indicator θ₂ z - c * M₁.indicator θ₁ z) ∂μ‖ₑ
      ≤ ∫⁻ z, ‖φ z * (M₂.indicator θ₂ z - c * M₁.indicator θ₁ z)‖ₑ ∂μ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ z, (closedBall x s).indicator
          (fun z => ENNReal.ofReal K * ‖M₂.indicator θ₂ z - c * M₁.indicator θ₁ z‖ₑ) z ∂μ := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ closedBall x s
        · rw [indicator_of_mem hz, eNorm_mul]
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hφK z)
        · simp [hφs z hz]
    _ = ∫⁻ z in closedBall x s,
          ENNReal.ofReal K * ‖M₂.indicator θ₂ z - c * M₁.indicator θ₁ z‖ₑ ∂μ :=
        lintegral_indicator measurableSet_closedBall _
    _ = ENNReal.ofReal K *
          ∫⁻ z in closedBall x s, ‖M₂.indicator θ₂ z - c * M₁.indicator θ₁ z‖ₑ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private theorem scaling_limit :
    ∀ (n : ℕ) (D : ℝ → ℝ) (E G : ℝ → ℝ≥0∞) (R K C : ℝ), 0 < R →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] (0 : ℝ), E s ≤ ENNReal.ofReal ε * G s) →
      (∀ᶠ s in 𝓝[>] (0 : ℝ), G s ≤ ENNReal.ofReal (C * s ^ n)) →
      (∀ᶠ r in 𝓝[>] (0 : ℝ),
        ‖D r‖ₑ ≤ ENNReal.ofReal ((r ^ n)⁻¹) * ENNReal.ofReal K * E (R * r)) →
      Tendsto D (𝓝[>] 0) (𝓝 0) := by
  intro n D E G R K C hR hE hG hD
  have hscale : Tendsto (fun r : ℝ => R * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h0 : Tendsto (fun r : ℝ => R * r) (𝓝 0) (𝓝 (R * 0)) := tendsto_id.const_mul R
      rw [mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact mul_pos hR hr
  obtain ⟨K₁, hKK₁, hK₁⟩ : ∃ K₁ : ℝ, K ≤ K₁ ∧ 0 ≤ K₁ :=
    ⟨max K 0, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨C₁, hCC₁, hC₁⟩ : ∃ C₁ : ℝ, C ≤ C₁ ∧ 0 ≤ C₁ :=
    ⟨max C 0, le_max_left _ _, le_max_right _ _⟩
  have hA : 0 ≤ K₁ * C₁ * R ^ n := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨ε', hε'0, hε'⟩ : ∃ ε' : ℝ, 0 < ε' ∧ K₁ * C₁ * R ^ n * ε' < ε := by
    refine ⟨ε / (2 * (K₁ * C₁ * R ^ n + 1)), by positivity, ?_⟩
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  filter_upwards [self_mem_nhdsWithin, hD, hscale.eventually (hE ε' hε'0), hscale.eventually hG]
    with r (hr : 0 < r) hDr hEr hGr
  have hrn : r ^ n ≠ 0 := (pow_pos hr n).ne'
  have h1 : ‖D r‖ₑ ≤ ENNReal.ofReal (K₁ * C₁ * R ^ n * ε') := by
    calc ‖D r‖ₑ ≤ ENNReal.ofReal ((r ^ n)⁻¹) * ENNReal.ofReal K * E (R * r) := hDr
      _ ≤ ENNReal.ofReal ((r ^ n)⁻¹) * ENNReal.ofReal K₁ *
          (ENNReal.ofReal ε' * ENNReal.ofReal (C₁ * (R * r) ^ n)) := by
        gcongr
        calc E (R * r) ≤ ENNReal.ofReal ε' * G (R * r) := hEr
          _ ≤ ENNReal.ofReal ε' * ENNReal.ofReal (C₁ * (R * r) ^ n) := by
            gcongr
            exact hGr.trans (ENNReal.ofReal_le_ofReal (by gcongr))
      _ = ENNReal.ofReal ((r ^ n)⁻¹ * K₁ * (ε' * (C₁ * (R * r) ^ n))) := by
        rw [ENNReal.ofReal_mul (p := (r ^ n)⁻¹ * K₁) (by positivity),
          ENNReal.ofReal_mul (p := (r ^ n)⁻¹) (by positivity),
          ENNReal.ofReal_mul (p := ε') hε'0.le]
      _ = ENNReal.ofReal (K₁ * C₁ * R ^ n * ε') := by
        congr 1
        calc (r ^ n)⁻¹ * K₁ * (ε' * (C₁ * (R * r) ^ n))
            = K₁ * C₁ * R ^ n * ε' * ((r ^ n)⁻¹ * r ^ n) := by ring
          _ = K₁ * C₁ * R ^ n * ε' := by rw [inv_mul_cancel₀ hrn, mul_one]
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  rw [dist_zero_right]
  exact h1.trans_lt hε'

private theorem growth_bound :
    ∀ (P n : ℕ) (M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (x : EuclideanSpace ℝ (Fin P)) (ρ : ℝ)
      (Q : Submodule ℝ (EuclideanSpace ℝ (Fin P))), 0 < ρ → NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) →
      (∀ y ∈ M, 0 ≤ θ y) → IntegrableOn θ (M ∩ closedBall x ρ) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) →
      HasWeightedApproximateTangentSpaceAt n M θ x Q → ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ),
        ∫⁻ z in M ∩ closedBall x s, ENNReal.ofReal (θ z) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) ≤
          ENNReal.ofReal (C * s ^ n) := by
  intro P n M θ x ρ Q hρ hM hθ hθi hT
  obtain ⟨f₀, hf₀0, hf₀1, hf₀nn, hf₀le⟩ : ∃ f₀ : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin P)) ℝ,
      (∀ y, 2 ≤ ‖y‖ → f₀ y = 0) ∧ (∀ y, ‖y‖ ≤ 1 → f₀ y = 1) ∧ (∀ y, 0 ≤ f₀ y) ∧
        ∀ y, f₀ y ≤ 1 := by
    have h0 : ∀ y : EuclideanSpace ℝ (Fin P), 2 ≤ ‖y‖ → max 0 (min 1 (2 - ‖y‖)) = 0 := fun y hy =>
      max_eq_left (min_le_of_right_le (by linarith))
    refine ⟨⟨⟨fun y => max 0 (min 1 (2 - ‖y‖)),
        continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))⟩,
      HasCompactSupport.intro (isCompact_closedBall 0 2) fun y hy =>
        h0 y (not_le.1 fun h => hy (mem_closedBall_zero_iff.2 h)).le⟩, h0, fun y hy => ?_,
      fun y => le_max_left _ _, fun y => max_le zero_le_one (min_le_left _ _)⟩
    change max 0 (min 1 (2 - ‖y‖)) = 1
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  refine ⟨|θ x * ∫ y in (Q : Set (EuclideanSpace ℝ (Fin P))), f₀ y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))| + 1, ?_⟩
  filter_upwards [(hT.2 f₀).eventually (gt_mem_nhds ((le_abs_self _).trans_lt (lt_add_one _))),
    Ioo_mem_nhdsGT (half_pos hρ)] with s hIs hs
  obtain ⟨hs0, hsρ⟩ := hs
  have hη : ∀ z, DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.blowUp x s z = s⁻¹ • (z - x) := fun z => rfl
  have hxη : ∀ z, x + s • DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.blowUp x s z = z := fun z => by
    rw [hη, smul_inv_smul₀ hs0.ne', add_sub_cancel]
  have hcv := blowup_setIntegral P n x s M (fun y => f₀ y * θ (x + s • y)) hs0
  simp only [hxη] at hcv
  have hnη : ∀ z, ‖DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.blowUp x s z‖ = dist z x / s := fun z => by
    rw [hη, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, dist_eq_norm, inv_mul_eq_div]
  have hF0 : ∀ z, z ∉ closedBall x ρ →
      f₀ (DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.blowUp x s z) * θ z = 0 := fun z hz => by
    rw [mem_closedBall, not_le] at hz
    rw [hf₀0 _ (by rw [hnη, le_div_iff₀ hs0]; linarith), zero_mul]
  have hF1 : ∀ z ∈ closedBall x s,
      f₀ (DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.blowUp x s z) * θ z = θ z := fun z hz => by
    rw [hf₀1 _ (by rw [hnη, div_le_one hs0]; exact hz), one_mul]
  have hηc : Continuous (DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.blowUp x s) := by
    change Continuous fun z => s⁻¹ • (z - x)
    fun_prop
  have hFρ : IntegrableOn (fun z => f₀ (DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.blowUp x s z) * θ z)
      (M ∩ closedBall x ρ) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) :=
    Integrable.bdd_mul (c := 1) hθi (f₀.continuous.comp hηc).aestronglyMeasurable
      (Eventually.of_forall fun z => (Real.norm_of_nonneg (hf₀nn _)).trans_le (hf₀le _))
  have hFi : IntegrableOn (fun z => f₀ (DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.blowUp x s z) * θ z) M
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) :=
    hFρ.of_ae_sdiff_eq_zero hM (Eventually.of_forall fun z hz => hF0 z fun h => hz.2 ⟨hz.1, h⟩)
  have hMs : NullMeasurableSet (M ∩ closedBall x s) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) :=
    hM.inter measurableSet_closedBall.nullMeasurableSet
  have hθs : IntegrableOn θ (M ∩ closedBall x s) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) :=
    hθi.mono_set (inter_subset_inter_right _ (closedBall_subset_closedBall (by linarith)))
  rw [← ofReal_integral_eq_lintegral_ofReal hθs
    (by filter_upwards [ae_restrict_mem₀ hMs] with z hz using hθ z hz.1)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∫ z in M ∩ closedBall x s, θ z ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))
      = ∫ z in M ∩ closedBall x s, f₀ (DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.blowUp x s z) * θ z
          ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) :=
        setIntegral_congr_fun₀ hMs fun z hz => (hF1 z hz.2).symm
    _ ≤ ∫ z in M, f₀ (DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.blowUp x s z) * θ z
          ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) :=
        setIntegral_mono_set hFi (by
          filter_upwards [ae_restrict_mem₀ hM] with z hz using mul_nonneg (hf₀nn _) (hθ z hz))
          inter_subset_left.eventuallySubset
    _ = s ^ n * ∫ y in DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.blowUp x s '' M, f₀ y * θ (x + s • y)
          ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := by
        rw [hcv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs0.ne'), one_mul]
    _ ≤ s ^ n * (|θ x * ∫ y in (Q : Set (EuclideanSpace ℝ (Fin P))), f₀ y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))| + 1) :=
        mul_le_mul_of_nonneg_left hIs.le (pow_nonneg hs0.le _)
    _ = _ := mul_comm _ _

private theorem tangent_transfer :
    ∀ (P n : ℕ) (M₁ M₂ : Set (EuclideanSpace ℝ (Fin P))) (θ₁ θ₂ : EuclideanSpace ℝ (Fin P) → ℝ) (x : EuclideanSpace ℝ (Fin P)) (c ρ : ℝ), 0 < ρ → NullMeasurableSet M₁ (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) → NullMeasurableSet M₂ (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) → (∀ y ∈ M₁, 0 ≤ θ₁ y) → IntegrableOn θ₁ (M₁ ∩ closedBall x ρ) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) → IntegrableOn θ₂ (M₂ ∩ closedBall x ρ) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) → θ₂ x = c * θ₁ x → (∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] (0 : ℝ), ∫⁻ z in closedBall x s, ‖M₂.indicator θ₂ z - c * M₁.indicator θ₁ z‖ₑ ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) ≤ ENNReal.ofReal ε * ∫⁻ z in M₁ ∩ closedBall x s, ENNReal.ofReal (θ₁ z) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) → ∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin P)), HasWeightedApproximateTangentSpaceAt n M₁ θ₁ x Q → HasWeightedApproximateTangentSpaceAt n M₂ θ₂ x Q := by
  intro P n M₁ M₂ θ₁ θ₂ x c ρ hρ hM₁ hM₂ hθ₁ hθ₁i hθ₂i hx hsmall Q hT
  obtain ⟨C₀, hC₀⟩ := growth_bound P n M₁ θ₁ x ρ Q hρ hM₁ hθ₁ hθ₁i hT
  refine ⟨hT.1, fun f => ?_⟩
  obtain ⟨R, hR, hfR⟩ := f.hasCompactSupport.exists_pos_le_norm
  obtain ⟨K, hK⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  have hD : Tendsto (fun r : ℝ =>
      (∫ y in DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.blowUp x r '' M₂, f y * θ₂ (x + r • y)
        ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) -
      c * ∫ y in DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.blowUp x r '' M₁, f y * θ₁ (x + r • y)
        ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) (𝓝[>] 0) (𝓝 0) := by
    refine scaling_limit n _
      (fun s => ∫⁻ z in closedBall x s, ‖M₂.indicator θ₂ z - c * M₁.indicator θ₁ z‖ₑ
        ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))))
      (fun s => ∫⁻ z in M₁ ∩ closedBall x s, ENNReal.ofReal (θ₁ z) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))))
      R K C₀ hR hsmall hC₀ ?_
    filter_upwards [Ioo_mem_nhdsGT (div_pos hρ hR)] with r hr
    obtain ⟨hr0, hrρ⟩ := hr
    have hRr : R * r ≤ ρ := by
      rw [lt_div_iff₀ hR, mul_comm] at hrρ
      exact hrρ.le
    have hη : ∀ z, DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.blowUp x r z = r⁻¹ • (z - x) := fun z => rfl
    have hxη : ∀ z, x + r • DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.blowUp x r z = z := fun z => by
      rw [hη, smul_inv_smul₀ hr0.ne', add_sub_cancel]
    have hnη : ∀ z, ‖DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.blowUp x r z‖ = dist z x / r := fun z => by
      rw [hη, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le, dist_eq_norm, inv_mul_eq_div]
    have hηc : Continuous (DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.blowUp x r) := by
      change Continuous fun z => r⁻¹ • (z - x)
      fun_prop
    have hcv₁ := blowup_setIntegral P n x r M₁
      (fun y => f y * θ₁ (x + r • y)) hr0
    have hcv₂ := blowup_setIntegral P n x r M₂
      (fun y => f y * θ₂ (x + r • y)) hr0
    simp only [hxη] at hcv₁ hcv₂
    have hA := weighted_diff_bound P n M₁ M₂ θ₁ θ₂
      (fun z => f (DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.blowUp x r z)) x c ρ (R * r) K hM₁ hM₂ hθ₁i
      hθ₂i (f.continuous.comp hηc) (fun z => hK _) (fun z hz => hfR _ (by
        rw [mem_closedBall, not_le] at hz
        rw [hnη, le_div_iff₀ hr0]
        exact hz.le)) hRr
    rw [hcv₁, hcv₂, mul_left_comm c, ← mul_sub, eNorm_mul,
      Real.eNorm_eq_ofReal (inv_nonneg.2 (pow_nonneg hr0.le n)), mul_assoc]
    exact mul_le_mul_of_nonneg_left hA zero_le
  have h := hD.add ((hT.2 f).const_mul c)
  rw [zero_add, ← mul_assoc, ← hx] at h
  exact h.congr fun r => sub_add_cancel _ _

private theorem ball_reduction :
    ∀ (P : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin P))) (U A : Set (EuclideanSpace ℝ (Fin P))) (Φ : EuclideanSpace ℝ (Fin P) → Prop), IsOpen U →
      A ⊆ U → (∀ (y : EuclideanSpace ℝ (Fin P)) (r : ℝ), closedBall y r ⊆ U →
        ∀ᵐ x ∂(μ.restrict (A ∩ ball y r)), Φ x) → ∀ᵐ x ∂(μ.restrict A), Φ x := by
  intro P μ U A Φ hU hAU hball
  let ι := {p : EuclideanSpace ℝ (Fin P) × ℝ // closedBall p.1 p.2 ⊆ U}
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun i : ι => ball i.1.1 i.1.2) fun i => isOpen_ball
  have hA : A = ⋃ i ∈ T, A ∩ ball i.1.1 i.1.2 := by
    rw [← inter_iUnion₂, hT, eq_comm, inter_eq_left]
    intro x hx
    obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x (hAU hx)
    exact mem_iUnion.2 ⟨⟨(x, δ / 2), (closedBall_subset_ball (half_lt_self hδ)).trans hδU⟩,
      mem_ball_self (half_pos hδ)⟩
  rw [hA, ae_restrict_biUnion_iff _ hTc]
  exact fun i _ => hball i.1.1 i.1.2 i.2

private theorem weighted_lebesgue_point :
    ∀ (P : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin P))) (M : Set (EuclideanSpace ℝ (Fin P))) (θ f : EuclideanSpace ℝ (Fin P) → ℝ) (y : EuclideanSpace ℝ (Fin P)) (r : ℝ),
      NullMeasurableSet M μ → (∀ z ∈ M, 0 < θ z) → IntegrableOn θ (M ∩ closedBall y r) μ →
      IntegrableOn (fun z => θ z * f z) (M ∩ closedBall y r) μ →
      ∀ᵐ x ∂(μ.restrict (M ∩ ball y r)),
        Tendsto (fun s : ℝ =>
          (∫⁻ z in M ∩ closedBall x s, ENNReal.ofReal (θ z) * ‖f z - f x‖ₑ ∂μ) /
            (∫⁻ z in M ∩ closedBall x s, ENNReal.ofReal (θ z) ∂μ)) (𝓝[>] 0) (𝓝 0) := by
  intro P μ M θ f y r hM hpos hθ hθf
  have hS : NullMeasurableSet (M ∩ closedBall y r) μ :=
    hM.inter measurableSet_closedBall.nullMeasurableSet
  have hMB : NullMeasurableSet (M ∩ ball y r) μ :=
    hM.inter measurableSet_ball.nullMeasurableSet
  set μS := μ.restrict (M ∩ closedBall y r) with hμS
  set ν := μS.withDensity (fun z => ENNReal.ofReal (θ z)) with hν
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hθ.2
  have hθm : AEMeasurable (fun z => ENNReal.ofReal (θ z)) μS :=
    hθ.1.aemeasurable.ennreal_ofReal
  have hmemS : ∀ᵐ z ∂μS, z ∈ M ∩ closedBall y r := ae_restrict_mem₀ hS
  have hac : μS ≪ ν := by
    refine withDensity_absolutelyContinuous' hθm ?_
    filter_upwards [hmemS] with z hz
    exact (ENNReal.ofReal_pos.2 (hpos z hz.1)).ne'
  have hfν : Integrable f ν := by
    have hnn : AEMeasurable (fun z => (θ z).toNNReal) μS :=
      hθ.1.aemeasurable.real_toNNReal
    have hνeq : ν = μS.withDensity (fun z => ((θ z).toNNReal : ℝ≥0∞)) := rfl
    rw [hνeq, integrable_withDensity_iff_integrable_smul₀ hnn]
    refine hθf.congr ?_
    filter_upwards [hmemS] with z hz
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hpos z hz.1).le, smul_eq_mul]
  have hfS : AEStronglyMeasurable f μS := hfν.1.mono_ac hac
  have hLeb : ∀ᵐ x ∂ν, Tendsto (fun s : ℝ =>
      (∫⁻ z in closedBall x s, ‖f z - f x‖ₑ ∂ν) / ν (closedBall x s)) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [(Besicovitch.vitaliFamily ν).ae_tendsto_lintegral_eNorm_sub_div
      hfν.locallyIntegrable] with x hx
    exact hx.comp (Besicovitch.tendsto_filterAt ν x)
  have hlam : μ.restrict (M ∩ ball y r) ≪ ν :=
    (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono (inter_subset_inter_right M ball_subset_closedBall) le_rfl)).trans hac
  filter_upwards [hlam.ae_le hLeb, ae_restrict_mem₀ hMB] with x hx hxmem
  refine hx.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (mem_ball.1 hxmem.2))] with s hs
  have hsub : closedBall x s ⊆ closedBall y r :=
    closedBall_subset_closedBall' (by linarith [hs.2])
  have hinter : closedBall x s ∩ (M ∩ closedBall y r) = M ∩ closedBall x s := by
    ext z
    exact ⟨fun hz => ⟨hz.2.1, hz.1⟩, fun hz => ⟨hz.2, hz.1, hsub hz.2⟩⟩
  have hgm : AEMeasurable (fun z => ‖f z - f x‖ₑ) μS :=
    (hfS.sub aestronglyMeasurable_const).eNorm
  have hnum : ∫⁻ z in closedBall x s, ‖f z - f x‖ₑ ∂ν =
      ∫⁻ z in M ∩ closedBall x s, ENNReal.ofReal (θ z) * ‖f z - f x‖ₑ ∂μ := by
    rw [hν, setLIntegral_withDensity_eq_lintegral_mul₀ hθm hgm measurableSet_closedBall,
      hμS, Measure.restrict_restrict measurableSet_closedBall, hinter]
    rfl
  have hden : ν (closedBall x s) = ∫⁻ z in M ∩ closedBall x s, ENNReal.ofReal (θ z) ∂μ := by
    rw [hν, withDensity_apply _ measurableSet_closedBall, hμS,
      Measure.restrict_restrict measurableSet_closedBall, hinter]
  rw [hnum, hden]

private theorem weighted_density_point :
    ∀ (P : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin P))) (M E : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (y : EuclideanSpace ℝ (Fin P)) (r : ℝ),
      NullMeasurableSet M μ → NullMeasurableSet E μ → E ⊆ M → (∀ z ∈ M, 0 < θ z) →
      IntegrableOn θ (M ∩ closedBall y r) μ →
      ∀ᵐ x ∂(μ.restrict (E ∩ ball y r)),
        Tendsto (fun s : ℝ => (∫⁻ z in E ∩ closedBall x s, ENNReal.ofReal (θ z) ∂μ) /
          (∫⁻ z in M ∩ closedBall x s, ENNReal.ofReal (θ z) ∂μ)) (𝓝[>] 0) (𝓝 1) := by
  intro P μ M E θ y r hM hE hEM hθ hint
  have hS : NullMeasurableSet (M ∩ closedBall y r) μ :=
    hM.inter measurableSet_closedBall.nullMeasurableSet
  have hES : NullMeasurableSet E (μ.restrict (M ∩ closedBall y r)) :=
    hE.mono Measure.restrict_le_self
  have : IsFiniteMeasure ((μ.restrict (M ∩ closedBall y r)).withDensity
      fun z => ENNReal.ofReal (θ z)) :=
    isFiniteMeasure_withDensity_ofReal hint.2
  have hac : μ.restrict (M ∩ closedBall y r) ≪ (μ.restrict (M ∩ closedBall y r)).withDensity
      fun z => ENNReal.ofReal (θ z) := by
    refine withDensity_absolutelyContinuous' hint.1.aemeasurable.ennreal_ofReal ?_
    filter_upwards [ae_restrict_mem₀ hS] with z hz
    exact (ENNReal.ofReal_pos.2 (hθ z hz.1)).ne'
  have hle : μ.restrict (E ∩ ball y r) ≤ (μ.restrict (M ∩ closedBall y r)).restrict E := by
    rw [Measure.restrict_restrict₀ hES]
    refine Measure.restrict_mono ?_ le_rfl
    intro z hz
    exact ⟨hz.1, hEM hz.1, ball_subset_closedBall hz.2⟩
  have hlam : μ.restrict (E ∩ ball y r) ≪ ((μ.restrict (M ∩ closedBall y r)).withDensity
      fun z => ENNReal.ofReal (θ z)).restrict E :=
    (Measure.absolutelyContinuous_of_le hle).trans (hac.restrict E)
  filter_upwards [hlam.ae_le (Besicovitch.ae_tendsto_measure_inter_div _ E),
    ae_restrict_mem₀ (hE.inter measurableSet_ball.nullMeasurableSet)] with x hx hxE
  refine hx.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (mem_ball.1 hxE.2))] with s hs
  have hsub : closedBall x s ⊆ closedBall y r :=
    closedBall_subset_closedBall' (by linarith [hs.2])
  have hEs : NullMeasurableSet (E ∩ closedBall x s) (μ.restrict (M ∩ closedBall y r)) :=
    hES.inter measurableSet_closedBall.nullMeasurableSet
  have hE' : E ∩ closedBall x s ∩ (M ∩ closedBall y r) = E ∩ closedBall x s :=
    inter_eq_left.2 fun z hz => ⟨hEM hz.1, hsub hz.2⟩
  have hM' : closedBall x s ∩ (M ∩ closedBall y r) = M ∩ closedBall x s := by
    ext z
    exact ⟨fun hz => ⟨hz.2.1, hz.1⟩, fun hz => ⟨hz.2, hz.1, hsub hz.2⟩⟩
  rw [withDensity_apply₀ _ hEs, Measure.restrict_restrict₀ hEs, hE',
    withDensity_apply _ measurableSet_closedBall,
    Measure.restrict_restrict measurableSet_closedBall, hM']

private theorem local_differentiation :
    ∀ (P n : ℕ) (M₁ M₂ : Set (EuclideanSpace ℝ (Fin P))) (θ₁ θ₂ : EuclideanSpace ℝ (Fin P) → ℝ) (y : EuclideanSpace ℝ (Fin P)) (r : ℝ),
      NullMeasurableSet M₁ (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) →
      NullMeasurableSet M₂ (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) → (∀ z ∈ M₁, 0 < θ₁ z) →
      (∀ z ∈ M₂, 0 < θ₂ z) → IntegrableOn θ₁ (M₁ ∩ closedBall y r) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) →
      IntegrableOn θ₂ (M₂ ∩ closedBall y r) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) →
      ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M₁ ∩ M₂ ∩ ball y r)),
        Tendsto (fun s : ℝ => (∫⁻ z in M₁ ∩ closedBall x s, ENNReal.ofReal (θ₁ z) *
            ‖(M₁ ∩ M₂).indicator (fun w => θ₂ w / θ₁ w) z - θ₂ x / θ₁ x‖ₑ
              ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) /
          (∫⁻ z in M₁ ∩ closedBall x s, ENNReal.ofReal (θ₁ z) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))))
          (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun s : ℝ => (∫⁻ z in M₁ ∩ M₂ ∩ closedBall x s, ENNReal.ofReal (θ₂ z)
            ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) /
          (∫⁻ z in M₂ ∩ closedBall x s, ENNReal.ofReal (θ₂ z) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))))
          (𝓝[>] 0) (𝓝 1) := by
  intro P n M₁ M₂ θ₁ θ₂ y r hM₁ hM₂ hθ₁ hθ₂ hθ₁i hθ₂i
  have hθ₁g : IntegrableOn (fun z => θ₁ z * (M₁ ∩ M₂).indicator (fun w => θ₂ w / θ₁ w) z)
      (M₁ ∩ closedBall y r) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := by
    have h : (fun z => θ₁ z * (M₁ ∩ M₂).indicator (fun w => θ₂ w / θ₁ w) z) =
        (M₁ ∩ M₂).indicator θ₂ := by
      funext z
      by_cases hz : z ∈ M₁ ∩ M₂
      · rw [indicator_of_mem hz, indicator_of_mem hz, mul_div_cancel₀ _ (hθ₁ z hz.1).ne']
      · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]
    rw [h]
    have hm : NullMeasurableSet (M₁ ∩ M₂)
        ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M₁ ∩ closedBall y r)) :=
      (nullMeasurableSet_restrict
        (s := M₁ ∩ closedBall y r) (t := M₁ ∩ M₂)
        (hM₁.inter measurableSet_closedBall.nullMeasurableSet)).2
        (by
          have hset : (M₁ ∩ M₂) ∩ (M₁ ∩ closedBall y r) = (M₁ ∩ M₂) ∩ closedBall y r := by
            ext z
            simp only [Set.mem_inter_iff]
            constructor
            · rintro ⟨⟨h1, h2⟩, -, hb⟩
              exact ⟨⟨h1, h2⟩, hb⟩
            · rintro ⟨⟨h1, h2⟩, hb⟩
              exact ⟨⟨h1, h2⟩, h1, hb⟩
          rw [hset]
          exact (hM₁.inter hM₂).inter measurableSet_closedBall.nullMeasurableSet)
    have hInt : IntegrableOn θ₂ (M₁ ∩ M₂)
        ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M₁ ∩ closedBall y r)) := by
      rw [IntegrableOn, Measure.restrict_restrict₀ hm]
      exact hθ₂i.mono_set fun z hz => ⟨hz.1.2, hz.2.2⟩
    exact hInt.integrable_indicator₀ hm
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (t := M₁ ∩ ball y r)
      (fun z hz => ⟨hz.1.1, hz.2⟩ : M₁ ∩ M₂ ∩ ball y r ⊆ M₁ ∩ ball y r)
      (weighted_lebesgue_point P (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) M₁ θ₁
        ((M₁ ∩ M₂).indicator fun w => θ₂ w / θ₁ w) y r hM₁ hθ₁ hθ₁i hθ₁g),
    weighted_density_point P (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) M₂ (M₁ ∩ M₂)
      θ₂ y r hM₂ (hM₁.inter hM₂) inter_subset_right hθ₂ hθ₂i,
    ae_restrict_mem₀ ((hM₁.inter hM₂).inter measurableSet_ball.nullMeasurableSet)]
    with x hL hD hx
  have hgx : (M₁ ∩ M₂).indicator (fun w => θ₂ w / θ₁ w) x = θ₂ x / θ₁ x :=
    indicator_of_mem hx.1 _
  rw [hgx] at hL
  exact ⟨hL, hD⟩

private theorem pointwise_estimate :
    ∀ (P n : ℕ) (M₁ M₂ : Set (EuclideanSpace ℝ (Fin P))) (θ₁ θ₂ : EuclideanSpace ℝ (Fin P) → ℝ) (x : EuclideanSpace ℝ (Fin P)),
      NullMeasurableSet M₁ (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) →
      NullMeasurableSet M₂ (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) →
      (∀ z ∈ M₁, 0 < θ₁ z) → (∀ z ∈ M₂, 0 < θ₂ z) → x ∈ M₁ ∩ M₂ →
      (∃ ρ : ℝ, 0 < ρ ∧ IntegrableOn θ₁ (M₁ ∩ closedBall x ρ) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) ∧
        IntegrableOn θ₂ (M₂ ∩ closedBall x ρ) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) →
      Tendsto (fun s : ℝ => (∫⁻ z in M₁ ∩ closedBall x s, ENNReal.ofReal (θ₁ z) *
          ‖(M₁ ∩ M₂).indicator (fun w => θ₂ w / θ₁ w) z - θ₂ x / θ₁ x‖ₑ
            ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) /
        (∫⁻ z in M₁ ∩ closedBall x s, ENNReal.ofReal (θ₁ z) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))))
        (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun s : ℝ => (∫⁻ z in M₁ ∩ M₂ ∩ closedBall x s, ENNReal.ofReal (θ₂ z)
            ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) /
        (∫⁻ z in M₂ ∩ closedBall x s, ENNReal.ofReal (θ₂ z) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))))
        (𝓝[>] 0) (𝓝 1) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[>] (0 : ℝ),
        ∫⁻ z in closedBall x s, ‖M₂.indicator θ₂ z - θ₂ x / θ₁ x * M₁.indicator θ₁ z‖ₑ
            ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) ≤
          ENNReal.ofReal ε *
            ∫⁻ z in M₁ ∩ closedBall x s, ENNReal.ofReal (θ₁ z) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := by
  intro P n M₁ M₂ θ₁ θ₂ x hM₁ hM₂ hθ₁ hθ₂ hx hint hL hD ε hε
  obtain ⟨ρ, hρ, hi₁, hi₂⟩ := hint
  generalize (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) = H at hM₁ hM₂ hi₁ hi₂ hL hD ⊢
  have hc : 0 < θ₂ x / θ₁ x := div_pos (hθ₂ x hx.2) (hθ₁ x hx.1)
  generalize θ₂ x / θ₁ x = c at hc hL ⊢
  obtain ⟨δ, hδ, hδ2, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ δ * (3 * c + 3) ≤ ε :=
    ⟨min (1 / 2) (ε / (3 * c + 3)), lt_min (by norm_num) (div_pos hε (by linarith)),
      min_le_left _ _, (le_div_iff₀ (by linarith)).1 (min_le_right _ _)⟩
  filter_upwards [Ioo_mem_nhdsGT hρ,
    (tendsto_order.1 hD).1 (ENNReal.ofReal (1 - δ)) (ENNReal.ofReal_lt_one.2 (by linarith)),
    (tendsto_order.1 hL).2 (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)] with s hs hs2 hs3
  have hBρ : closedBall x s ⊆ closedBall x ρ := closedBall_subset_closedBall hs.2.le
  have hi₁s : IntegrableOn θ₁ (M₁ ∩ closedBall x s) H :=
    hi₁.mono_set (inter_subset_inter_right _ hBρ)
  have hi₂s : IntegrableOn θ₂ (M₂ ∩ closedBall x s) H :=
    hi₂.mono_set (inter_subset_inter_right _ hBρ)
  have hBm : MeasurableSet (closedBall x s) := measurableSet_closedBall
  set B := closedBall x s with hB_def
  set b₁ := ∫⁻ z in M₁ ∩ B, ENNReal.ofReal (θ₁ z) ∂H with hb₁_def
  set I := ∫⁻ z in M₁ ∩ B, ENNReal.ofReal (θ₁ z) *
    ‖(M₁ ∩ M₂).indicator (fun w => θ₂ w / θ₁ w) z - c‖ₑ ∂H with hI_def
  set a₂ := ∫⁻ z in M₁ ∩ M₂ ∩ B, ENNReal.ofReal (θ₂ z) ∂H with ha₂_def
  set b₂ := ∫⁻ z in M₂ ∩ B, ENNReal.ofReal (θ₂ z) ∂H with hb₂_def
  set d₂ := ∫⁻ z in (M₂ \ M₁) ∩ B, ENNReal.ofReal (θ₂ z) ∂H with hd₂_def
  have hb₁ : b₁ ≠ ∞ := hi₁s.setLIntegral_lt_top.ne
  have hb₂ : b₂ ≠ ∞ := hi₂s.setLIntegral_lt_top.ne
  have hsplit : b₂ = a₂ + d₂ := by
    have e : M₁ ∩ M₂ ∩ B = M₂ ∩ B ∩ M₁ := by
      ext z; simp only [mem_inter_iff]; tauto
    rw [hb₂_def, ha₂_def, hd₂_def, e, sdiff_inter_right_comm, ← lintegral_add_measure,
      Measure.restrict_inter_add_sdiff₀ _ hM₁]
  have ha₂ : a₂ ≠ ∞ := ne_top_of_le_ne_top hb₂ (by rw [hsplit]; exact le_self_add)
  have hd₂ : d₂ ≠ ∞ := ne_top_of_le_ne_top hb₂ (by rw [hsplit]; exact le_add_self)
  have h2 : ENNReal.ofReal (1 - δ) * b₂ ≤ a₂ :=
    ((ENNReal.lt_div_iff_mul_lt (Or.inr ENNReal.ofReal_ne_top) (Or.inl hb₂)).1 hs2).le
  have h3 : I ≤ ENNReal.ofReal δ * b₁ := by
    rcases eq_or_ne I 0 with h0 | h0
    · rw [h0]; exact zero_le
    · exact ((ENNReal.div_lt_iff (Or.inr h0) (Or.inl hb₁)).1 hs3).le
  have hI : I ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb₁) h3
  have h4 : a₂ ≤ ENNReal.ofReal c * b₁ + I := by
    have hA : NullMeasurableSet (M₁ ∩ M₂ ∩ B) H := (hM₁.inter hM₂).inter hBm.nullMeasurableSet
    have hm : AEMeasurable (fun z => ENNReal.ofReal c * ENNReal.ofReal (θ₁ z))
        (H.restrict (M₁ ∩ B)) :=
      hi₁s.aestronglyMeasurable.aemeasurable.ennreal_ofReal.const_mul _
    calc a₂ ≤ ∫⁻ z in M₁ ∩ M₂ ∩ B, (ENNReal.ofReal c * ENNReal.ofReal (θ₁ z) +
          ENNReal.ofReal (θ₁ z) * ‖(M₁ ∩ M₂).indicator (fun w => θ₂ w / θ₁ w) z - c‖ₑ) ∂H := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem₀ hA] with z hz
          have h1z : 0 < θ₁ z := hθ₁ z hz.1.1
          have e : θ₁ z * (θ₂ z / θ₁ z) = θ₂ z := mul_div_cancel₀ _ h1z.ne'
          rw [indicator_of_mem hz.1]
          calc ENNReal.ofReal (θ₂ z)
              = ENNReal.ofReal (c * θ₁ z + θ₁ z * (θ₂ z / θ₁ z - c)) := by
                congr 1; rw [mul_sub, e]; ring
            _ ≤ ENNReal.ofReal (c * θ₁ z) + ENNReal.ofReal (θ₁ z * (θ₂ z / θ₁ z - c)) :=
                ENNReal.ofReal_add_le
            _ ≤ ENNReal.ofReal c * ENNReal.ofReal (θ₁ z) + ‖θ₁ z * (θ₂ z / θ₁ z - c)‖ₑ := by
                rw [ENNReal.ofReal_mul hc.le]; gcongr; exact Real.ofReal_le_eNorm _
            _ = ENNReal.ofReal c * ENNReal.ofReal (θ₁ z) +
                ENNReal.ofReal (θ₁ z) * ‖θ₂ z / θ₁ z - c‖ₑ := by
                rw [eNorm_mul, Real.eNorm_of_nonneg h1z.le]
      _ ≤ ∫⁻ z in M₁ ∩ B, (ENNReal.ofReal c * ENNReal.ofReal (θ₁ z) +
          ENNReal.ofReal (θ₁ z) * ‖(M₁ ∩ M₂).indicator (fun w => θ₂ w / θ₁ w) z - c‖ₑ) ∂H :=
          lintegral_mono_set fun z hz => ⟨hz.1.1, hz.2⟩
      _ = ENNReal.ofReal c * b₁ + I := by
          rw [lintegral_add_left' hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hpt : ∀ z, ‖M₂.indicator θ₂ z - c * M₁.indicator θ₁ z‖ₑ ≤
      M₁.indicator (fun z => ENNReal.ofReal (θ₁ z) *
        ‖(M₁ ∩ M₂).indicator (fun w => θ₂ w / θ₁ w) z - c‖ₑ) z +
      (M₂ \ M₁).indicator (fun z => ENNReal.ofReal (θ₂ z)) z := by
    intro z
    by_cases h1 : z ∈ M₁ <;> by_cases h2 : z ∈ M₂
    · have h1z : 0 < θ₁ z := hθ₁ z h1
      have e : θ₁ z * (θ₂ z / θ₁ z) = θ₂ z := mul_div_cancel₀ _ h1z.ne'
      have hn : z ∉ M₂ \ M₁ := fun h => h.2 h1
      simp only [indicator_of_mem h1, indicator_of_mem h2, indicator_of_mem (mem_inter h1 h2),
        indicator_of_notMem hn, add_zero]
      refine le_of_eq ?_
      rw [show θ₂ z - c * θ₁ z = θ₁ z * (θ₂ z / θ₁ z - c) by rw [mul_sub, e]; ring, eNorm_mul,
        Real.eNorm_of_nonneg h1z.le]
    · have h1z : 0 < θ₁ z := hθ₁ z h1
      have hn : z ∉ M₂ \ M₁ := fun h => h.2 h1
      have hn' : z ∉ M₁ ∩ M₂ := fun h => h2 h.2
      simp only [indicator_of_mem h1, indicator_of_notMem h2, indicator_of_notMem hn',
        indicator_of_notMem hn, add_zero]
      refine le_of_eq ?_
      rw [show (0 : ℝ) - c * θ₁ z = θ₁ z * (0 - c) by ring, eNorm_mul,
        Real.eNorm_of_nonneg h1z.le]
    · have h2z : 0 < θ₂ z := hθ₂ z h2
      simp only [indicator_of_notMem h1, indicator_of_mem h2,
        indicator_of_mem (show z ∈ M₂ \ M₁ from ⟨h2, h1⟩), mul_zero, sub_zero, zero_add]
      exact (Real.eNorm_of_nonneg h2z.le).le
    · simp only [indicator_of_notMem h1, indicator_of_notMem h2,
        indicator_of_notMem (show z ∉ M₂ \ M₁ from fun h => h2 h.1), mul_zero, sub_zero,
        eNorm_zero, add_zero, le_refl]
  have h5 : ∫⁻ z in B, ‖M₂.indicator θ₂ z - c * M₁.indicator θ₁ z‖ₑ ∂H ≤ I + d₂ := by
    have hGm : AEMeasurable ((M₂ \ M₁).indicator fun z => ENNReal.ofReal (θ₂ z))
        (H.restrict B) := by
      rw [aemeasurable_indicator_iff₀ ((hM₂.diff hM₁).mono Measure.restrict_le_self),
        Measure.restrict_restrict' hBm]
      exact hi₂s.aestronglyMeasurable.aemeasurable.ennreal_ofReal.mono_set
        (inter_subset_inter_left _ sdiff_subset)
    calc ∫⁻ z in B, ‖M₂.indicator θ₂ z - c * M₁.indicator θ₁ z‖ₑ ∂H
        ≤ ∫⁻ z in B, (M₁.indicator (fun z => ENNReal.ofReal (θ₁ z) *
            ‖(M₁ ∩ M₂).indicator (fun w => θ₂ w / θ₁ w) z - c‖ₑ) z +
          (M₂ \ M₁).indicator (fun z => ENNReal.ofReal (θ₂ z)) z) ∂H := lintegral_mono hpt
      _ = I + d₂ := by
        rw [lintegral_add_right' _ hGm,
          setLIntegral_indicator₀ _ (hM₁.mono Measure.restrict_le_self),
          setLIntegral_indicator₀ _ ((hM₂.diff hM₁).mono Measure.restrict_le_self)]
  have hfin : I + d₂ ≤ ENNReal.ofReal ε * b₁ := by
    have hcb : ENNReal.ofReal c * b₁ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb₁
    have r1 : b₂.toReal = a₂.toReal + d₂.toReal := by rw [hsplit, ENNReal.toReal_add ha₂ hd₂]
    have r2 : (1 - δ) * b₂.toReal ≤ a₂.toReal := by
      have := ENNReal.toReal_mono ha₂ h2
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at this
    have r3 : I.toReal ≤ δ * b₁.toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb₁) h3
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le] at this
    have r4 : a₂.toReal ≤ c * b₁.toReal + I.toReal := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hcb, hI⟩) h4
      rwa [ENNReal.toReal_add hcb hI, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at this
    have hB₁ : 0 ≤ b₁.toReal := ENNReal.toReal_nonneg
    have hB₂ : 0 ≤ b₂.toReal := ENNReal.toReal_nonneg
    have e1 : 0 ≤ (1 / 2 - δ) * b₂.toReal := mul_nonneg (by linarith) hB₂
    have hB2 : b₂.toReal ≤ 2 * (c + δ) * b₁.toReal := by linarith
    have e2 : δ * b₂.toReal ≤ δ * (2 * (c + δ) * b₁.toReal) :=
      mul_le_mul_of_nonneg_left hB2 hδ.le
    have e3 : δ * (3 * c + 3) * b₁.toReal ≤ ε * b₁.toReal := mul_le_mul_of_nonneg_right hδε hB₁
    have e4 : 0 ≤ δ * b₁.toReal * (c + 2 - 2 * δ) :=
      mul_nonneg (mul_nonneg hδ.le hB₁) (by linarith)
    rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨hI, hd₂⟩)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb₁), ENNReal.toReal_add hI hd₂,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le]
    linarith
  exact h5.trans hfin

private theorem ae_l1_density :
    ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (M₁ M₂ : Set (EuclideanSpace ℝ (Fin P))) (θ₁ θ₂ : EuclideanSpace ℝ (Fin P) → ℝ),
      M₁ ⊆ U → NullMeasurableSet M₁ (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) →
      NullMeasurableSet M₂ (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) → (∀ x ∈ M₁, 0 < θ₁ x) →
      (∀ x ∈ M₂, 0 < θ₂ x) → (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U →
        IntegrableOn θ₁ (M₁ ∩ K) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) →
      (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U →
        IntegrableOn θ₂ (M₂ ∩ K) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) →
      ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M₁ ∩ M₂)), ∀ ε : ℝ, 0 < ε →
        ∀ᶠ s in 𝓝[>] (0 : ℝ), ∫⁻ z in closedBall x s,
          ‖M₂.indicator θ₂ z - θ₂ x / θ₁ x * M₁.indicator θ₁ z‖ₑ ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) ≤
            ENNReal.ofReal ε * ∫⁻ z in M₁ ∩ closedBall x s, ENNReal.ofReal (θ₁ z)
              ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := by
  intro P n U hU M₁ M₂ θ₁ θ₂ hM₁U hM₁ hM₂ hθ₁ hθ₂ hθ₁i hθ₂i
  refine ball_reduction P _ U (M₁ ∩ M₂) _ hU
    (inter_subset_left.trans hM₁U) fun y r hyr => ?_
  filter_upwards [local_differentiation P n M₁ M₂ θ₁ θ₂ y r hM₁ hM₂ hθ₁ hθ₂
      (hθ₁i _ (isCompact_closedBall y r) hyr) (hθ₂i _ (isCompact_closedBall y r) hyr),
    ae_restrict_mem₀ ((hM₁.inter hM₂).inter measurableSet_ball.nullMeasurableSet)]
    with x ⟨hL, hD⟩ hx
  have hρU : closedBall x (r - dist x y) ⊆ U :=
    (closedBall_subset_closedBall' (sub_add_cancel r _).le).trans hyr
  exact pointwise_estimate P n M₁ M₂ θ₁ θ₂ x hM₁ hM₂ hθ₁ hθ₂ hx.1
    ⟨r - dist x y, sub_pos.2 (mem_ball.1 hx.2), hθ₁i _ (isCompact_closedBall x _) hρU,
      hθ₂i _ (isCompact_closedBall x _) hρU⟩ hL hD

theorem weighted_approximate_tangent_space_locality :
    ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (M₁ M₂ : Set (EuclideanSpace ℝ (Fin P))) (θ₁ θ₂ : EuclideanSpace ℝ (Fin P) → ℝ), M₁ ⊆ U → M₂ ⊆ U → NullMeasurableSet M₁ (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) → NullMeasurableSet M₂ (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) → (∀ x ∈ M₁, 0 < θ₁ x) → (∀ x ∈ M₂, 0 < θ₂ x) → (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → IntegrableOn θ₁ (M₁ ∩ K) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) → (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → IntegrableOn θ₂ (M₂ ∩ K) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) → ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M₁ ∩ M₂)), ∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin P)), HasWeightedApproximateTangentSpaceAt n M₁ θ₁ x Q → HasWeightedApproximateTangentSpaceAt n M₂ θ₂ x Q := by
  intro P n U hU M₁ M₂ θ₁ θ₂ hM₁U hM₂U hM₁ hM₂ hθ₁ hθ₂ hθ₁i hθ₂i
  filter_upwards [ae_l1_density P n U hU M₁ M₂ θ₁ θ₂ hM₁U hM₁ hM₂ hθ₁ hθ₂
    hθ₁i hθ₂i, ae_restrict_mem₀ (hM₁.inter hM₂)] with x hdens hx Q hQ
  obtain ⟨ρ, hρ, hρU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds (hM₂U hx.2))
  exact tangent_transfer P n M₁ M₂ θ₁ θ₂ x (θ₂ x / θ₁ x) ρ hρ hM₁ hM₂
    (fun y hy => (hθ₁ y hy).le) (hθ₁i _ (isCompact_closedBall x ρ) hρU)
    (hθ₂i _ (isCompact_closedBall x ρ) hρU) (div_mul_cancel₀ (θ₂ x) (hθ₁ x hx.1).ne').symm
    hdens Q hQ

theorem integer_multiplicity_tsum : ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (T : ℕ → CurrentOn U n) (c : ℕ → ℤ), (∀ r, IsIntegerMultiplicity (T r)) → (∀ W, IsCompactlyContainedOpen W U → (∑' r, ((c r).natAbs : ℝ≥0∞) * (T r).massOn W) < ∞) → ∃ S : CurrentOn U n, (∀ ω, HasSum (fun r => (c r : ℝ) * T r ω) (S ω)) ∧ (∀ W, S.massOn W ≤ ∑' r, ((c r).natAbs : ℝ≥0∞) * (T r).massOn W) ∧ IsIntegerMultiplicity S := by
  intro P n U hU T c hIM hmass
  obtain ⟨S, hS, hSmass⟩ := exists_series_current P n U hU T c hmass
  have hIM' : ∀ r, ∃ (M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n),
      IsRectifiableTriple U n M θ ξ ∧ (∀ x ∈ M, ∃ k : ℕ, θ x = k) ∧
        ∀ ω : TestFormOn U n, T r ω = rectifiableCurrentIntegral n M θ ξ ω := hIM
  choose M θ ξ htri hnat hrep using hIM'
  have hint : ∀ W, IsCompactlyContainedOpen W U →
      (∑' r, ((c r).natAbs : ℝ≥0∞) *
        ∫⁻ x in M r ∩ W, ENNReal.ofReal (θ r x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) < ∞ := by
    intro W hW
    have hEq : ∀ r, (T r).massOn W =
        ∫⁻ x in M r ∩ W, ENNReal.ofReal (θ r x) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := fun r =>
      mass_rectifiableCurrentIntegral P n U hU (T r) (M r) (θ r) (ξ r) (htri r) (hrep r) W hW.1
    simpa only [hEq] using hmass W hW
  obtain ⟨M', θ', ξ', htri', hnat', hsum'⟩ :=
    combine_integer_multiplicity P n U hU (weighted_approximate_tangent_space_locality P n U hU) M θ ξ c htri
      hnat hint
  refine ⟨S, hS, hSmass, M', θ', ξ', htri', hnat', fun ω => (hS ω).unique ?_⟩
  simpa only [hrep] using hsum' ω

end

end DifferentialGeometry.Analysis.GeometricMeasure.Currents
