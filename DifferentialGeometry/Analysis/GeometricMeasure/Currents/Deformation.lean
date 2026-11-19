/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.CoareaPieces
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.AffinePushforward
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Completeness
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.DeformationSkeleton
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.IntegerSeries
public import DifferentialGeometry.Analysis.GeometricMeasure.Deformation.PolyhedralSkeleton
public import DifferentialGeometry.Analysis.GeometricMeasure.Integrality.IntegerDensity
public import DifferentialGeometry.Analysis.GeometricMeasure.Integrality.Localization

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal _root_.Topology

local notation "Eucl " n:max => EuclideanSpace ℝ (Fin n)

namespace DifferentialGeometry.Analysis.GeometricMeasure.Currents

open CurrentOn
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

private theorem hasWeightedApproximateTangentSpaceAt_iff_subset :
    ∀ (N k : ℕ) (E M : Set (Eucl N)) (θ : Eucl N → ℝ), E ⊆ M →
      NullMeasurableSet E (μHE[k] : Measure (Eucl N)) →
      NullMeasurableSet M (μHE[k] : Measure (Eucl N)) →
      (∀ K : Set (Eucl N), IsCompact K → IntegrableOn θ (M ∩ K) (μHE[k] : Measure (Eucl N))) →
      ∀ᵐ x ∂((μHE[k] : Measure (Eucl N)).restrict E), ∀ Q : Submodule ℝ (Eucl N),
        HasWeightedApproximateTangentSpaceAt k M θ x Q ↔
          HasWeightedApproximateTangentSpaceAt k E θ x Q := by
  intro N k E M θ hEM hE hM hθ
  have hS : NullMeasurableSet (M \ E) (μHE[k] : Measure (Eucl N)) := hM.diff hE
  have hfin : ∀ K : Set (Eucl N), IsCompact K → K ⊆ univ →
      ∫⁻ z in (M \ E) ∩ K, ‖θ z‖ₑ ∂(μHE[k] : Measure (Eucl N)) < ∞ := fun K hK _ =>
    (lintegral_mono_set (inter_subset_inter_left K Set.sdiff_subset)).trans_lt
      (hasFiniteIntegral_iff_enorm.mp (hθ K hK).hasFiniteIntegral)
  filter_upwards [ae_restrict_of_ae (AreaFormula.ae_zero_density_off_set N k univ (M \ E)
    (fun z => ‖θ z‖ₑ) isOpen_univ hS hfin), ae_restrict_mem₀ hE] with x hx hxE
  have hdens := hx (mem_univ x) fun h => h.2 hxE
  have hlint : ∀ ρ : ℝ, ∫⁻ z in closedBall x ρ, ‖M.indicator θ z - E.indicator θ z‖ₑ
      ∂(μHE[k] : Measure (Eucl N)) =
        ∫⁻ z in (M \ E) ∩ closedBall x ρ, ‖θ z‖ₑ ∂(μHE[k] : Measure (Eucl N)) := by
    intro ρ
    have hpt : ∀ z, ‖M.indicator θ z - E.indicator θ z‖ₑ =
        (M \ E).indicator (fun z => ‖θ z‖ₑ) z := fun z => by
      rw [← enorm_indicator_eq_indicator_enorm, indicator_sdiff hEM, Pi.sub_apply]
    simp_rw [hpt]
    exact setLIntegral_indicator₀ _ (hS.mono Measure.restrict_le_self)
  refine Integrality.weighted_tangent_locality N k M E θ θ x hM hE rfl
    ⟨1, one_pos, hθ _ (isCompact_closedBall x 1),
      (hθ _ (isCompact_closedBall x 1)).mono_set (inter_subset_inter_left _ hEM)⟩ ?_
  intro R hR
  have hRr : Tendsto (fun r : ℝ => R * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_const_mul R).tendsto' 0 0 (mul_zero R)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) using mul_pos hR hr
  have h0 := ENNReal.Tendsto.const_mul (hdens.comp hRr)
    (Or.inr (ENNReal.ofReal_ne_top (r := R ^ k)))
  rw [mul_zero] at h0
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  rw [Function.comp_apply, hlint, ENNReal.div_eq_inv_mul,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), mul_pow, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero k hR.ne'), one_mul]

private theorem hasWeightedApproximateTangentSpaceAt_congr_overlap :
    ∀ (N k : ℕ) (M₁ M₂ : Set (Eucl N)) (θ₁ θ₂ : Eucl N → ℝ),
      NullMeasurableSet M₁ (μHE[k] : Measure (Eucl N)) →
      NullMeasurableSet M₂ (μHE[k] : Measure (Eucl N)) →
      (∀ x ∈ M₁, 0 < θ₁ x) → (∀ x ∈ M₂, 0 < θ₂ x) →
      (∀ K : Set (Eucl N), IsCompact K → IntegrableOn θ₁ (M₁ ∩ K) (μHE[k] : Measure (Eucl N))) →
      (∀ K : Set (Eucl N), IsCompact K → IntegrableOn θ₂ (M₂ ∩ K) (μHE[k] : Measure (Eucl N))) →
      ∀ᵐ x ∂((μHE[k] : Measure (Eucl N)).restrict (M₁ ∩ M₂)), ∀ Q : Submodule ℝ (Eucl N),
        HasWeightedApproximateTangentSpaceAt k M₁ θ₁ x Q →
          HasWeightedApproximateTangentSpaceAt k M₂ θ₂ x Q := by
  intro N k M₁ M₂ θ₁ θ₂ hM₁ hM₂ hpos₁ hpos₂ hint₁ hint₂
  have hsup : ∀ (M : Set (Eucl N)) (θ : Eucl N → ℝ),
      NullMeasurableSet M (μHE[k] : Measure (Eucl N)) →
      (∀ K : Set (Eucl N), IsCompact K → IntegrableOn θ (M ∩ K) (μHE[k] : Measure (Eucl N))) →
      ∀ t : ℝ, NullMeasurableSet (M ∩ {y | t ≤ θ y}) (μHE[k] : Measure (Eucl N)) := by
    intro M θ hM hint t
    have hθ : AEStronglyMeasurable θ ((μHE[k] : Measure (Eucl N)).restrict M) := by
      rw [← iUnion_inter_closedBall_nat M 0, aestronglyMeasurable_iUnion_iff]
      exact fun m => (hint _ (isCompact_closedBall _ _)).aestronglyMeasurable
    obtain ⟨g, hg, hθg⟩ := hθ
    have hθg' : ∀ᵐ y ∂(μHE[k] : Measure (Eucl N)), y ∈ M → θ y = g y :=
      (ae_restrict_iff'₀ hM).1 hθg
    have hgt : NullMeasurableSet (M ∩ {y | t ≤ g y}) (μHE[k] : Measure (Eucl N)) :=
      hM.inter (measurableSet_le measurable_const hg.measurable).nullMeasurableSet
    refine hgt.congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hθg'] with y hy
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1, (hy h.1).symm ▸ h.2⟩, fun h => ⟨h.1, hy h.1 ▸ h.2⟩⟩
  set E : ℕ → Set (Eucl N) := fun j =>
    (M₁ ∩ {y | 1 / ((j : ℝ) + 1) ≤ θ₁ y}) ∩ (M₂ ∩ {y | 1 / ((j : ℝ) + 1) ≤ θ₂ y}) with hE
  have hU : M₁ ∩ M₂ = ⋃ j, E j := by
    ext y
    simp only [hE, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h₁, h₂⟩
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (lt_min (hpos₁ y h₁) (hpos₂ y h₂))
      exact ⟨j, ⟨h₁, hj.le.trans (min_le_left _ _)⟩, h₂, hj.le.trans (min_le_right _ _)⟩
    · rintro ⟨j, ⟨h₁, -⟩, h₂, -⟩
      exact ⟨h₁, h₂⟩
  have hsub₁ : ∀ j, E j ⊆ M₁ := fun j y hy => hy.1.1
  have hsub₂ : ∀ j, E j ⊆ M₂ := fun j y hy => hy.2.1
  have hEm : ∀ j, NullMeasurableSet (E j) (μHE[k] : Measure (Eucl N)) := fun j =>
    (hsup M₁ θ₁ hM₁ hint₁ _).inter (hsup M₂ θ₂ hM₂ hint₂ _)
  have hfin : ∀ j, ∀ K : Set (Eucl N), IsCompact K →
      (μHE[k] : Measure (Eucl N)) (E j ∩ K) < ∞ := by
    intro j K hK
    have hc : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((j : ℝ) + 1)) :=
      ENNReal.ofReal_pos.2 (by positivity)
    have hsub : E j ∩ K ⊆
        {y | ENNReal.ofReal (1 / ((j : ℝ) + 1)) ≤ ‖θ₁ y‖ₑ} ∩ (M₁ ∩ K) := by
      rintro y ⟨⟨⟨hy, hyc⟩, -⟩, hyK⟩
      refine ⟨?_, hy, hyK⟩
      simp only [mem_ofPred_eq] at hyc ⊢
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hyc.trans (le_abs_self _))
    have hcheb := mul_meas_ge_le_lintegral₀ (hint₁ K hK).aestronglyMeasurable.enorm
      (ENNReal.ofReal (1 / ((j : ℝ) + 1)))
    exact ((measure_mono hsub).trans (Measure.le_restrict_apply _ _)).trans_lt
      (ENNReal.lt_top_of_mul_ne_top_right (hcheb.trans_lt (hint₁ K hK).hasFiniteIntegral).ne
        hc.ne')
  rw [hU, ae_restrict_iUnion_iff]
  intro j
  have h₁ := hasWeightedApproximateTangentSpaceAt_iff_subset N k (E j) M₁ θ₁ (hsub₁ j) (hEm j)
    hM₁ hint₁
  have hw₁ := weightedTangent_iff_approxTangent N k (E j) θ₁ (hEm j) (hfin j)
    (fun x hx => hpos₁ x (hsub₁ j hx))
    (fun K hK => (hint₁ K hK).mono_set (inter_subset_inter_left _ (hsub₁ j)))
  have hw₂ := weightedTangent_iff_approxTangent N k (E j) θ₂ (hEm j) (hfin j)
    (fun x hx => hpos₂ x (hsub₂ j hx))
    (fun K hK => (hint₂ K hK).mono_set (inter_subset_inter_left _ (hsub₂ j)))
  have h₂ := hasWeightedApproximateTangentSpaceAt_iff_subset N k (E j) M₂ θ₂ (hsub₂ j) (hEm j)
    hM₂ hint₂
  filter_upwards [h₁, hw₁, hw₂, h₂] with x hx₁ hx₁' hx₂' hx₂ Q hQ
  exact (hx₂ Q).2 ((hx₂' Q).2 ((hx₁' Q).1 ((hx₁ Q).1 hQ)))

theorem CurrentOn.IsIntegerMultiplicity.int_linear_comb : ∀ (N k : ℕ) (X Y Z : CurrentOn (univ : Set (Eucl N)) k) (a b : ℤ), IsIntegerMultiplicity X → IsIntegerMultiplicity Y → (∀ ω, Z ω = a * X ω + b * Y ω) → IsIntegerMultiplicity Z := by
  intro N k X Y Z a b hX hY hZ
  obtain ⟨M₁, θ₁, ξ₁, hT₁, hθ₁, hX⟩ := hX
  obtain ⟨M₂, θ₂, ξ₂, hT₂, hθ₂, hY⟩ := hY
  let Ms : ℕ → Set (Eucl N) := fun r => if r = 0 then M₁ else M₂
  let θs : ℕ → Eucl N → ℝ := fun r => if r = 0 then θ₁ else θ₂
  let ξs : ℕ → Eucl N → NVector (Eucl N) k := fun r => if r = 0 then ξ₁ else ξ₂
  let c : ℕ → ℤ := fun r => if r = 0 then a else if r = 1 then b else 0
  have hc : ∀ r ∉ ({0, 1} : Finset ℕ), c r = 0 := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    simp only [c, hr.1, hr.2, ↓reduceIte]
  have hTs : ∀ r, IsRectifiableTriple univ k (Ms r) (θs r) (ξs r) := by
    intro r
    by_cases hr : r = 0
    · simpa only [Ms, θs, ξs, hr, ↓reduceIte] using hT₁
    · simpa only [Ms, θs, ξs, hr, ↓reduceIte] using hT₂
  have hθs : ∀ r, ∀ x ∈ Ms r, ∃ m : ℕ, θs r x = m := by
    intro r
    by_cases hr : r = 0
    · simpa only [Ms, θs, hr, ↓reduceIte] using hθ₁
    · simpa only [Ms, θs, hr, ↓reduceIte] using hθ₂
  have hfin : ∀ (A : Set (Eucl N)) (ϑ : Eucl N → ℝ) (ζ : Eucl N → NVector (Eucl N) k),
      IsRectifiableTriple univ k A ϑ ζ → ∀ W, IsCompactlyContainedOpen W (univ : Set (Eucl N)) →
        ∫⁻ x in A ∩ W, ENNReal.ofReal (ϑ x) ∂(μHE[k] : Measure (Eucl N)) < ∞ := by
    intro A ϑ ζ hT W hW
    exact (lintegral_mono_set (inter_subset_inter_right A subset_closure)).trans_lt
      (Integrable.lintegral_lt_top (hT.integrableOn _ hW.2.1 (subset_univ _)))
  have hsum : ∀ W, IsCompactlyContainedOpen W (univ : Set (Eucl N)) →
      (∑' r, ((c r).natAbs : ℝ≥0∞) * ∫⁻ x in Ms r ∩ W, ENNReal.ofReal (θs r x)
        ∂(μHE[k] : Measure (Eucl N))) < ∞ := by
    intro W hW
    have h0 : ∀ r ∉ ({0, 1} : Finset ℕ), ((c r).natAbs : ℝ≥0∞) *
        ∫⁻ x in Ms r ∩ W, ENNReal.ofReal (θs r x) ∂(μHE[k] : Measure (Eucl N)) = 0 := by
      intro r hr
      rw [hc r hr, Int.natAbs_zero, Nat.cast_zero, zero_mul]
    rw [tsum_eq_sum (L := SummationFilter.unconditional ℕ) h0, Finset.sum_pair zero_ne_one]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
      (hfin M₁ θ₁ ξ₁ hT₁ W hW), ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
      (hfin M₂ θ₂ ξ₂ hT₂ W hW)⟩
  obtain ⟨M', θ', ξ', hT', hθ', hS⟩ := combine_integer_multiplicity N k univ isOpen_univ
    (fun A₁ A₂ ϑ₁ ϑ₂ _ _ hm₁ hm₂ hp₁ hp₂ hi₁ hi₂ =>
      hasWeightedApproximateTangentSpaceAt_congr_overlap N k A₁ A₂ ϑ₁ ϑ₂ hm₁ hm₂ hp₁ hp₂
        (fun K hK => hi₁ K hK (subset_univ K)) (fun K hK => hi₂ K hK (subset_univ K)))
    Ms θs ξs c hTs hθs hsum
  refine ⟨M', θ', ξ', hT', hθ', fun ω => ?_⟩
  have hfs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
    (f := fun r => (c r : ℝ) * rectifiableCurrentIntegral k (Ms r) (θs r) (ξs r) ω) (s := {0, 1})
    fun r hr => by simp only [hc r hr, Int.cast_zero, zero_mul]
  rw [Finset.sum_pair zero_ne_one] at hfs
  rw [hZ ω, hX ω, hY ω]
  exact hfs.unique (hS ω)

private theorem hasWeightedApproximateTangentSpaceAt_smul :
    ∀ (N k : ℕ) (ρ : ℝ) (M : Set (Eucl N)) (θ : Eucl N → ℝ) (x : Eucl N)
      (Q : Submodule ℝ (Eucl N)), 0 < ρ → HasWeightedApproximateTangentSpaceAt k M θ x Q →
        HasWeightedApproximateTangentSpaceAt k ((fun y : Eucl N => ρ • y) '' M)
          (fun y : Eucl N => θ (ρ⁻¹ • y)) (ρ • x) Q := by
  intro N k ρ M θ x Q hρ hQ
  simpa using Integrality.hasWeightedApproximateTangentSpaceAt_blowUp N k M θ 0 x ρ⁻¹ Q (inv_pos.2 hρ) hQ

private theorem IsRectifiableTriple.smul :
    ∀ (N k : ℕ) (ρ : ℝ) (M : Set (Eucl N)) (θ : Eucl N → ℝ) (ξ : Eucl N → NVector (Eucl N) k),
      0 < ρ → IsRectifiableTriple (univ : Set (Eucl N)) k M θ ξ →
      IsRectifiableTriple (univ : Set (Eucl N)) k ((fun x : Eucl N => ρ • x) '' M)
        (fun y : Eucl N => θ (ρ⁻¹ • y)) (fun y : Eucl N => ξ (ρ⁻¹ • y)) := by
  intro N k ρ M θ ξ hρ hT
  simpa using Integrality.isRectifiableTriple_blowUp N k M θ ξ 0 ρ⁻¹ (inv_pos.2 hρ) hT

private theorem rectifiableCurrentIntegral_smul :
    ∀ (N k : ℕ) (ρ : ℝ) (M : Set (Eucl N)) (θ : Eucl N → ℝ) (ξ : Eucl N → NVector (Eucl N) k)
      (ω : EuclideanForm (Eucl N) k), 0 < ρ →
      rectifiableCurrentIntegral k M θ ξ (fun x : Eucl N => ρ ^ k • ω (ρ • x)) =
        rectifiableCurrentIntegral k ((fun x : Eucl N => ρ • x) '' M) (fun y : Eucl N => θ (ρ⁻¹ • y))
          (fun y : Eucl N => ξ (ρ⁻¹ • y)) ω := by
  intro N k ρ M θ ξ ω hρ
  simpa [inv_pow] using Integrality.rectifiableCurrentIntegral_blowUp N k M θ ξ 0 ρ⁻¹ ω (inv_pos.2 hρ)

private theorem dilation_pushforward_calculus :
    ∀ (N : ℕ) (ρ : ℝ), 0 < ρ → ∀ k : ℕ, (∀ ω : TestFormOn (univ : Set (Eucl N)) k, ∃ η : TestFormOn (univ : Set (Eucl N)) k, ∀ x, (η : EuclideanForm (Eucl N) k) x = ρ ^ k • (ω : EuclideanForm (Eucl N) k) (ρ • x)) ∧ (∀ X : CurrentOn (univ : Set (Eucl N)) k, ∃ Y : CurrentOn (univ : Set (Eucl N)) k, (∀ ω η : TestFormOn (univ : Set (Eucl N)) k, (∀ x, (η : EuclideanForm (Eucl N) k) x = ρ ^ k • (ω : EuclideanForm (Eucl N) k) (ρ • x)) → Y ω = X η)) ∧ ∀ X Y : CurrentOn (univ : Set (Eucl N)) (k + 1), (∀ ω η : TestFormOn (univ : Set (Eucl N)) (k + 1), (∀ x, (η : EuclideanForm (Eucl N) (k + 1)) x = ρ ^ (k + 1) • (ω : EuclideanForm (Eucl N) (k + 1)) (ρ • x)) → Y ω = X η) → ∀ ω η : TestFormOn (univ : Set (Eucl N)) k, (∀ x, (η : EuclideanForm (Eucl N) k) x = ρ ^ k • (ω : EuclideanForm (Eucl N) k) (ρ • x)) → Y.boundary ω = X.boundary η := by
  intro N ρ hρ k
  let L : Eucl N →L[ℝ] Eucl N := ρ • ContinuousLinearMap.id ℝ (Eucl N)
  have hLx : ∀ y : Eucl N, (0 : Eucl N) + L y = ρ • y := fun y => by simp [L]
  have hproper : IsProperMap (fun y : Eucl N => (0 : Eucl N) + L y) := by
    have he : (fun y : Eucl N => (0 : Eucl N) + L y) = ⇑(Homeomorph.smulOfNeZero ρ hρ.ne') := by
      funext y
      simp [L]
    rw [he]
    exact Homeomorph.isProperMap _
  have hcov : ∀ (j : ℕ) (α : Covector (Eucl N) j), α.compContinuousLinearMap L = ρ ^ j • α := by
    intro j α
    ext v
    have h := α.map_smul_univ (fun _ => ρ) v
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, ← h]
    rfl
  have hpb : ∀ (j : ℕ) (ω : TestFormOn (univ : Set (Eucl N)) j) (x : Eucl N),
      (affinePullbackTestOn L 0 hproper univ j ω : EuclideanForm (Eucl N) j) x =
        ρ ^ j • (ω : EuclideanForm (Eucl N) j) (ρ • x) := by
    intro j ω x
    rw [affinePullbackTestOn_coe]
    simp only [affinePullbackForm, hLx, hcov]
  refine ⟨fun ω => ⟨affinePullbackTestOn L 0 hproper univ k ω, hpb k ω⟩, fun X => ?_, ?_⟩
  · refine ⟨CurrentOn.affinePushforward L 0 hproper
      (X : CurrentOn ((fun y : Eucl N => (0 : Eucl N) + L y) ⁻¹' (univ : Set (Eucl N))) k),
      fun ω η hη => ?_⟩
    change X (affinePullbackTestOn L 0 hproper univ k ω) = X η
    congr 1
    exact Subtype.ext (funext fun y => (hpb k ω y).trans (hη y).symm)
  · intro X Y hXY ω η hη
    have hY : Y = CurrentOn.affinePushforward (V := (univ : Set (Eucl N))) L 0 hproper
        (X : CurrentOn ((fun y : Eucl N => (0 : Eucl N) + L y) ⁻¹' (univ : Set (Eucl N))) (k + 1)) :=
      CurrentOn.ext fun ω' => hXY ω' _ (hpb (k + 1) ω')
    have hb := CurrentOn.boundary_affinePushforward (V := (univ : Set (Eucl N))) L 0 hproper
      (X : CurrentOn ((fun y : Eucl N => (0 : Eucl N) + L y) ⁻¹' (univ : Set (Eucl N))) (k + 1))
    rw [hY]
    refine (congrArg (fun T : CurrentOn (univ : Set (Eucl N)) k => T ω) hb).trans ?_
    change X.boundary (affinePullbackTestOn L 0 hproper univ k ω) = X.boundary η
    congr 1
    exact Subtype.ext (funext fun y => (hpb k ω y).trans (hη y).symm)

private theorem dilation_measurePreserving : ∀ (N k : ℕ) (ρ : ℝ), 0 < ρ → MeasurableEmbedding (fun x : Eucl N => ρ • x) ∧ MeasurePreserving (fun x : Eucl N => ρ • x) (ENNReal.ofReal (ρ ^ k) • (μHE[k] : Measure (Eucl N))) (μHE[k] : Measure (Eucl N)) := by
  intro N k ρ hρ
  simpa [inv_pow] using Integrality.blowUp_measurePreserving N k 0 ρ⁻¹ (inv_pos.2 hρ)

private theorem mass_dilation : ∀ (N : ℕ) (ρ : ℝ), 0 < ρ → ∀ k : ℕ, ∀ X Y : CurrentOn (univ : Set (Eucl N)) k, (∀ ω η : TestFormOn (univ : Set (Eucl N)) k, (∀ x, (η : EuclideanForm (Eucl N) k) x = ρ ^ k • (ω : EuclideanForm (Eucl N) k) (ρ • x)) → Y ω = X η) → Y.mass = ENNReal.ofReal (ρ ^ k) * X.mass := by
  intro N ρ hρ k X Y hXY
  have half : ∀ σ : ℝ, 0 < σ → ∀ A B : CurrentOn (univ : Set (Eucl N)) k,
      (∀ ω η : TestFormOn (univ : Set (Eucl N)) k,
        (∀ x, (η : EuclideanForm (Eucl N) k) x =
          σ ^ k • (ω : EuclideanForm (Eucl N) k) (σ • x)) → B ω = A η) →
      B.mass ≤ ENNReal.ofReal (σ ^ k) * A.mass := by
    intro σ hσ A B hAB
    have h := Integrality.massOn_blowUp_le N k A B 0 σ⁻¹ (inv_pos.2 hσ)
      (fun ω => by
        obtain ⟨η, hη⟩ := (dilation_pushforward_calculus N σ hσ k).1 ω
        exact ⟨η, fun y => by simpa [inv_pow] using hη y⟩)
      (fun ω η hη => hAB ω η fun y => by simpa [inv_pow] using hη y) univ
    simpa [CurrentOn.mass, inv_pow] using h
  have hYX : ∀ ω η : TestFormOn (univ : Set (Eucl N)) k,
      (∀ x, (η : EuclideanForm (Eucl N) k) x =
        ρ⁻¹ ^ k • (ω : EuclideanForm (Eucl N) k) (ρ⁻¹ • x)) → X ω = Y η := by
    intro ω η hη
    refine (hXY η ω fun x => ?_).symm
    rw [hη (ρ • x), inv_smul_smul₀ hρ.ne', smul_smul, ← mul_pow, mul_inv_cancel₀ hρ.ne',
      one_pow, one_smul]
  refine le_antisymm (half ρ hρ X Y hXY) ?_
  calc ENNReal.ofReal (ρ ^ k) * X.mass
      ≤ ENNReal.ofReal (ρ ^ k) * (ENNReal.ofReal (ρ⁻¹ ^ k) * Y.mass) :=
        mul_le_mul_right (half ρ⁻¹ (inv_pos.2 hρ) Y X hYX) _
    _ = Y.mass := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hρ.le k), ← mul_pow,
          mul_inv_cancel₀ hρ.ne', one_pow, ENNReal.ofReal_one, one_mul]

private theorem support_dilation : ∀ (N : ℕ) (ρ : ℝ), 0 < ρ → ∀ k : ℕ, ∀ X Y : CurrentOn (univ : Set (Eucl N)) k, (∀ ω η : TestFormOn (univ : Set (Eucl N)) k, (∀ x, (η : EuclideanForm (Eucl N) k) x = ρ ^ k • (ω : EuclideanForm (Eucl N) k) (ρ • x)) → Y ω = X η) → Y.support = (fun x => ρ • x) '' X.support := by
  intro N ρ hρ k X Y hXY
  have hzero_image : ∀ σ : ℝ, 0 < σ → ∀ A B : CurrentOn (univ : Set (Eucl N)) k,
      (∀ ω η : TestFormOn (univ : Set (Eucl N)) k,
        (∀ x, (η : EuclideanForm (Eucl N) k) x =
          σ ^ k • (ω : EuclideanForm (Eucl N) k) (σ • x)) → B ω = A η) →
      (fun x => σ • x) '' A.zeroRegion ⊆ B.zeroRegion := by
    intro σ hσ A B hAB
    let φ : Eucl N ≃ₜ Eucl N := Homeomorph.smulOfNeZero σ hσ.ne'
    rintro _ ⟨x, ⟨W, ⟨⟨hWo, hWc, -⟩, hWv⟩, hxW⟩, rfl⟩
    refine ⟨φ '' W, ⟨⟨φ.isOpenMap W hWo, ?_, subset_univ _⟩, ?_⟩, mem_image_of_mem φ hxW⟩
    · rw [← φ.image_closure]
      exact hWc.image φ.continuous
    · intro ω hω
      obtain ⟨η, hη⟩ := (dilation_pushforward_calculus N σ hσ k).1 ω
      rw [hAB ω η hη]
      apply hWv η
      have hηω : (η : EuclideanForm (Eucl N) k) =
          fun x => σ ^ k • ((ω : EuclideanForm (Eucl N) k) ∘ φ) x := funext hη
      calc tsupport (η : EuclideanForm (Eucl N) k)
          ⊆ tsupport ((ω : EuclideanForm (Eucl N) k) ∘ φ) := by
            rw [hηω]
            exact tsupport_smul_subset_right (fun _ => σ ^ k) _
        _ ⊆ φ ⁻¹' tsupport (ω : EuclideanForm (Eucl N) k) :=
            tsupport_comp_subset_preimage _ φ.continuous
        _ ⊆ φ ⁻¹' (φ '' W) := preimage_mono hω
        _ = W := preimage_image_eq W φ.injective
  have hYX : ∀ ω η : TestFormOn (univ : Set (Eucl N)) k,
      (∀ x, (η : EuclideanForm (Eucl N) k) x =
        ρ⁻¹ ^ k • (ω : EuclideanForm (Eucl N) k) (ρ⁻¹ • x)) → X ω = Y η := by
    intro ω η hη
    refine (hXY η ω fun x => ?_).symm
    rw [hη, inv_smul_smul₀ hρ.ne', smul_smul, ← mul_pow, mul_inv_cancel₀ hρ.ne', one_pow,
      one_smul]
  have hzero : Y.zeroRegion = (fun x => ρ • x) '' X.zeroRegion :=
    Subset.antisymm
      (fun y hy => ⟨ρ⁻¹ • y, hzero_image ρ⁻¹ (inv_pos.2 hρ) Y X hYX (mem_image_of_mem _ hy),
        smul_inv_smul₀ hρ.ne' y⟩)
      (hzero_image ρ hρ X Y hXY)
  have hbij : Function.Bijective fun x : Eucl N => ρ • x :=
    (Homeomorph.smulOfNeZero ρ hρ.ne').bijective
  rw [CurrentOn.support, CurrentOn.support, ← compl_eq_univ_sdiff,
    ← compl_eq_univ_sdiff, hzero, image_compl_eq hbij]

private theorem isIntegerMultiplicity_dilation : ∀ (N : ℕ) (ρ : ℝ), 0 < ρ → ∀ k : ℕ, ∀ X Y : CurrentOn (univ : Set (Eucl N)) k, (∀ ω η : TestFormOn (univ : Set (Eucl N)) k, (∀ x, (η : EuclideanForm (Eucl N) k) x = ρ ^ k • (ω : EuclideanForm (Eucl N) k) (ρ • x)) → Y ω = X η) → IsIntegerMultiplicity X → IsIntegerMultiplicity Y := by
  intro N ρ hρ k X Y hXY hX
  obtain ⟨M, θ, ξ, hT, hθ, hrep⟩ := hX
  refine ⟨(fun x : Eucl N => ρ • x) '' M, fun y => θ (ρ⁻¹ • y), fun y => ξ (ρ⁻¹ • y),
    IsRectifiableTriple.smul N k ρ M θ ξ hρ hT, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa only [inv_smul_smul₀ hρ.ne'] using hθ x hx
  · intro ω
    obtain ⟨η, hη⟩ := (dilation_pushforward_calculus N ρ hρ k).1 ω
    rw [hXY ω η hη, hrep η, show (η : EuclideanForm (Eucl N) k) =
      fun x => ρ ^ k • (ω : EuclideanForm (Eucl N) k) (ρ • x) from funext hη]
    exact rectifiableCurrentIntegral_smul N k ρ M θ ξ ω hρ

private theorem isLatticeChain_dilation :
    ∀ (N : ℕ) (ρ : ℝ), 0 < ρ → ∀ k : ℕ, ∀ X Y : CurrentOn (univ : Set (Eucl N)) k,
      (∀ ω η : TestFormOn (univ : Set (Eucl N)) k,
        (∀ x, (η : EuclideanForm (Eucl N) k) x =
          ρ ^ k • (ω : EuclideanForm (Eucl N) k) (ρ • x)) → Y ω = X η) →
      ∀ β : LatticeFaceIndex k N → ℝ, IsLatticeChain 1 β X → IsLatticeChain ρ β Y := by
  intro N ρ hρ k X Y hXY β hX ω
  have hface : ∀ F : LatticeFaceIndex k N,
      latticeFace ρ F = (fun x : Eucl N => ρ • x) '' latticeFace 1 F := by
    intro F
    ext y
    constructor
    · intro hy
      refine ⟨ρ⁻¹ • y, fun i => ?_, smul_inv_smul₀ hρ.ne' y⟩
      rw [PiLp.smul_apply, smul_eq_mul, one_mul, one_mul]
      refine ⟨fun hi => ?_, fun hi => ?_⟩
      · obtain ⟨h₁, h₂⟩ := (hy i).1 hi
        exact ⟨(le_inv_mul_iff₀ hρ).2 h₁, (inv_mul_le_iff₀ hρ).2 h₂⟩
      · rw [(hy i).2 hi, inv_mul_cancel_left₀ hρ.ne']
    · rintro ⟨x, hx, rfl⟩ i
      rw [PiLp.smul_apply, smul_eq_mul]
      refine ⟨fun hi => ?_, fun hi => ?_⟩
      · obtain ⟨h₁, h₂⟩ := (hx i).1 hi
        rw [one_mul] at h₁ h₂
        exact ⟨mul_le_mul_of_nonneg_left h₁ hρ.le, mul_le_mul_of_nonneg_left h₂ hρ.le⟩
      · rw [(hx i).2 hi, one_mul]
  obtain ⟨hemb, hmp⟩ := dilation_measurePreserving N k ρ hρ
  have hact : ∀ F : LatticeFaceIndex k N,
      latticeFaceIntegral 1 F (fun x => ρ ^ k • (ω : EuclideanForm (Eucl N) k) (ρ • x)) =
        latticeFaceIntegral ρ F ω := by
    intro F
    rw [latticeFaceIntegral, latticeFaceIntegral, hface F, hmp.setIntegral_image_emb hemb,
      Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul, ← integral_const_mul]
    rfl
  obtain ⟨η, hη⟩ := (dilation_pushforward_calculus N ρ hρ k).1 ω
  rw [hXY ω η hη, hX η, funext hη]
  exact tsum_congr fun F => by rw [hact F]

private theorem dilation_pushforward_spec : ∀ (N : ℕ) (ρ : ℝ), 0 < ρ → ∀ k : ℕ, (∀ ω : TestFormOn (univ : Set (Eucl N)) k, ∃ η : TestFormOn (univ : Set (Eucl N)) k, ∀ x, (η : EuclideanForm (Eucl N) k) x = ρ ^ k • (ω : EuclideanForm (Eucl N) k) (ρ • x)) ∧ (∀ X : CurrentOn (univ : Set (Eucl N)) k, ∃ Y : CurrentOn (univ : Set (Eucl N)) k, (∀ ω η : TestFormOn (univ : Set (Eucl N)) k, (∀ x, (η : EuclideanForm (Eucl N) k) x = ρ ^ k • (ω : EuclideanForm (Eucl N) k) (ρ • x)) → Y ω = X η)) ∧ (∀ X Y : CurrentOn (univ : Set (Eucl N)) k, (∀ ω η : TestFormOn (univ : Set (Eucl N)) k, (∀ x, (η : EuclideanForm (Eucl N) k) x = ρ ^ k • (ω : EuclideanForm (Eucl N) k) (ρ • x)) → Y ω = X η) → Y.mass = ENNReal.ofReal (ρ ^ k) * X.mass ∧ Y.support = (fun x => ρ • x) '' X.support ∧ (IsIntegerMultiplicity X → IsIntegerMultiplicity Y) ∧ ∀ β : LatticeFaceIndex k N → ℝ, IsLatticeChain 1 β X → IsLatticeChain ρ β Y) ∧ ∀ X Y : CurrentOn (univ : Set (Eucl N)) (k + 1), (∀ ω η : TestFormOn (univ : Set (Eucl N)) (k + 1), (∀ x, (η : EuclideanForm (Eucl N) (k + 1)) x = ρ ^ (k + 1) • (ω : EuclideanForm (Eucl N) (k + 1)) (ρ • x)) → Y ω = X η) → ∀ ω η : TestFormOn (univ : Set (Eucl N)) k, (∀ x, (η : EuclideanForm (Eucl N) k) x = ρ ^ k • (ω : EuclideanForm (Eucl N) k) (ρ • x)) → Y.boundary ω = X.boundary η := by
  intro N ρ hρ k
  obtain ⟨hpull, hpush, hbdry⟩ := dilation_pushforward_calculus N ρ hρ k
  exact ⟨hpull, hpush, fun X Y hXY =>
    ⟨mass_dilation N ρ hρ k X Y hXY,
      support_dilation N ρ hρ k X Y hXY,
      isIntegerMultiplicity_dilation N ρ hρ k X Y hXY,
      isLatticeChain_dilation N ρ hρ k X Y hXY⟩, hbdry⟩

theorem deformation_of_finite_mass :
  ∀ m ℓ : ℕ, 1 ≤ ℓ → ∃ C : ℝ≥0, ∀ (T : CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) (m + 1)),
    T.mass + T.boundary.mass < ∞ → ∀ ρ : ℝ, 0 < ρ →
    ∃ (Pc : CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) (m + 1))
      (β : LatticeFaceIndex (m + 1) (m + 1 + ℓ) → ℝ)
      (R : CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) (m + 2))
      (S : CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) (m + 1)),
      IsLatticeChain ρ β Pc ∧
      (∀ ω, T ω - Pc ω = R.boundary ω + S ω) ∧
      Pc.mass ≤ C * T.mass ∧ Pc.boundary.mass ≤ C * T.boundary.mass ∧
      R.mass ≤ C * ENNReal.ofReal ρ * T.mass ∧ S.mass ≤ C * ENNReal.ofReal ρ * T.boundary.mass ∧
      Pc.support ∪ R.support ⊆
        thickening (2 * Real.sqrt ((m + 1 + ℓ : ℕ) : ℝ) * ρ) T.support ∧
      Pc.boundary.support ∪ S.support ⊆
        thickening (2 * Real.sqrt ((m + 1 + ℓ : ℕ) : ℝ) * ρ) T.boundary.support ∧
      (IsIntegerMultiplicity T →
        (∀ F, ∃ k : ℤ, β F = k) ∧ IsIntegerMultiplicity Pc ∧ IsIntegerMultiplicity R) ∧
      (IsIntegerMultiplicity T → IsIntegerMultiplicity T.boundary → IsIntegerMultiplicity S) := by
  intro m ℓ hℓ
  obtain ⟨C₁, hC₁⟩ := deformation_onto_unit_skeleton m ℓ hℓ
  obtain ⟨C₂, hC₂⟩ := Deformation.exists_lattice_chain_deformation_of_skeleton m ℓ hℓ
  refine ⟨C₁ + C₁ * C₂, fun T hT ρ hρ => ?_⟩
  set sd : ℝ := Real.sqrt ((m + 1 + ℓ : ℕ) : ℝ)
  set sn : ℝ := Real.sqrt ((m + 1 : ℕ) : ℝ)
  have hsn0 : 0 ≤ sn := Real.sqrt_nonneg _
  have hsd0 : 0 ≤ sd := Real.sqrt_nonneg _
  have hsnd : sn < sd := Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (Nat.cast_lt.mpr (by omega))
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hρi : 0 < ρ⁻¹ := inv_pos.mpr hρ
  obtain ⟨-, dilI, propI, -⟩ := dilation_pushforward_spec (m + 1 + ℓ) ρ⁻¹ hρi (m + 1)
  obtain ⟨-, -, propIb, bdI⟩ := dilation_pushforward_spec (m + 1 + ℓ) ρ⁻¹ hρi m
  obtain ⟨pull, dil, prop, bdR⟩ := dilation_pushforward_spec (m + 1 + ℓ) ρ hρ (m + 1)
  obtain ⟨-, -, propb, bd⟩ := dilation_pushforward_spec (m + 1 + ℓ) ρ hρ m
  obtain ⟨-, dilR, propR, -⟩ := dilation_pushforward_spec (m + 1 + ℓ) ρ hρ (m + 2)
  obtain ⟨T', hT'⟩ := dilI T
  have hbT' := bdI T T' hT'
  obtain ⟨hT'm, hT's, hT'im, -⟩ := propI T T' hT'
  obtain ⟨hbT'm, hbT's, hbT'im, -⟩ := propIb T.boundary T'.boundary hbT'
  obtain ⟨hTm, hTbm⟩ := ENNReal.add_lt_top.mp hT
  have hT'fin : T'.mass + T'.boundary.mass < ∞ := by
    rw [hT'm, hbT'm]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hTm, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hTbm⟩
  obtain ⟨Q, R₁, S₁, hTQ, hQskel, hQface, hQm, hQbm, hR₁m, hS₁m, hQR₁s, hQbS₁s, hIM₁, hIM₂⟩ :=
    hC₁ T' hT'fin
  have hQfin : Q.mass + Q.boundary.mass < ∞ :=
    ENNReal.add_lt_top.mpr
      ⟨hQm.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.mp hT'fin).1),
        hQbm.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.mp hT'fin).2)⟩
  obtain ⟨β, P, S', hPβ, hQP, hPm, hPbm, hS'm, hPs, hPbS's, hIMP⟩ := hC₂ Q hQfin hQskel hQface
  obtain ⟨S'', hS''⟩ : ∃ S'' : CurrentOn (univ : Set (Eucl (m + 1 + ℓ))) (m + 1),
      ∀ ω, S'' ω = S₁ ω + S' ω :=
    ⟨⟨S₁.toAlgebraicCurrent + S'.toAlgebraicCurrent, fun seq hseq => by
      simpa using (S₁.continuous' seq hseq).add (S'.continuous' seq hseq)⟩, fun _ => rfl⟩
  have hS''m : S''.mass ≤ S₁.mass + S'.mass := by
    refine sSup_le ?_
    rintro r ⟨ω, hω, rfl⟩
    simp only [hS'']
    exact ENNReal.ofReal_add_le.trans (add_le_add (S₁.le_massOn hω) (S'.le_massOn hω))
  have hS''s : S''.support ⊆ S₁.support ∪ S'.support := by
    rintro x ⟨-, hx⟩
    by_contra hx'
    rw [mem_union, not_or] at hx'
    have h₁ : x ∈ S₁.zeroRegion := by_contra fun h => hx'.1 ⟨mem_univ x, h⟩
    have h₂ : x ∈ S'.zeroRegion := by_contra fun h => hx'.2 ⟨mem_univ x, h⟩
    obtain ⟨W₁, ⟨⟨hW₁o, hW₁c, -⟩, hW₁⟩, hxW₁⟩ := h₁
    obtain ⟨W₂, ⟨⟨hW₂o, -, -⟩, hW₂⟩, hxW₂⟩ := h₂
    refine hx (mem_sUnion.mpr ⟨W₁ ∩ W₂, ⟨⟨hW₁o.inter hW₂o,
      hW₁c.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left),
      subset_univ _⟩, fun ω hω => ?_⟩, hxW₁, hxW₂⟩)
    rw [hS'', hW₁ ω (hω.trans inter_subset_left), hW₂ ω (hω.trans inter_subset_right), add_zero]
  obtain ⟨Pc, hPc⟩ := dil P
  obtain ⟨S, hS⟩ := dil S''
  obtain ⟨R, hR⟩ := dilR R₁
  have hbPc := bd P Pc hPc
  have hbR := bdR R₁ R hR
  obtain ⟨hPcm, hPcs, hPcim, hPcβ⟩ := prop P Pc hPc
  obtain ⟨hbPcm, hbPcs, -, -⟩ := propb P.boundary Pc.boundary hbPc
  obtain ⟨hSm, hSs, hSim, -⟩ := prop S'' S hS
  obtain ⟨hRm, hRs, hRim, -⟩ := propR R₁ R hR
  have hC12 : (C₁ : ℝ≥0∞) * C₂ ≤ ((C₁ + C₁ * C₂ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_mul]
    exact le_add_self
  have hC1 : (C₁ : ℝ≥0∞) ≤ ((C₁ + C₁ * C₂ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add]
    exact le_self_add
  have hcancel : ∀ k : ℕ, ENNReal.ofReal (ρ ^ k) * ENNReal.ofReal (ρ⁻¹ ^ k) = 1 := by
    intro k
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_inv_cancel₀ hρ0, one_pow,
      ENNReal.ofReal_one]
  have hpow1 : ENNReal.ofReal (ρ ^ (m + 1)) = ENNReal.ofReal ρ * ENNReal.ofReal (ρ ^ m) := by
    rw [← ENNReal.ofReal_mul hρ.le, pow_succ']
  have hpow2 : ENNReal.ofReal (ρ ^ (m + 2)) = ENNReal.ofReal ρ * ENNReal.ofReal (ρ ^ (m + 1)) := by
    rw [← ENNReal.ofReal_mul hρ.le]
    congr 1
    ring
  have hscale : ∀ A B : Set (Eucl (m + 1 + ℓ)),
      B ⊆ cthickening (sn + sd) ((fun x => ρ⁻¹ • x) '' A) →
        (fun x => ρ • x) '' B ⊆ thickening (2 * sd * ρ) A := by
    intro A B hB
    rintro _ ⟨y, hy, rfl⟩
    have hy' : y ∈ thickening (2 * sd) ((fun x => ρ⁻¹ • x) '' A) :=
      cthickening_subset_thickening' (by linarith) (by linarith) _ (hB hy)
    obtain ⟨_, ⟨a, ha, rfl⟩, hya⟩ := mem_thickening_iff.mp hy'
    refine mem_thickening_iff.mpr ⟨a, ha, ?_⟩
    calc dist (ρ • y) a = dist (ρ • y) (ρ • ρ⁻¹ • a) := by
          rw [smul_smul, mul_inv_cancel₀ hρ0, one_smul]
      _ = ρ * dist y (ρ⁻¹ • a) := by rw [dist_smul₀, Real.norm_of_nonneg hρ.le]
      _ < ρ * (2 * sd) := mul_lt_mul_of_pos_left hya hρ
      _ = 2 * sd * ρ := by ring
  have hcc : ∀ A B : Set (Eucl (m + 1 + ℓ)), B ⊆ cthickening sd A →
      cthickening sn B ⊆ cthickening (sn + sd) A := fun A B h =>
    (cthickening_subset_of_subset sn h).trans (cthickening_cthickening_subset hsn0 hsd0 A)
  have hc1 : ∀ A : Set (Eucl (m + 1 + ℓ)), cthickening sd A ⊆ cthickening (sn + sd) A :=
    fun A => cthickening_mono (le_add_of_nonneg_left hsn0) A
  have hQs : Q.support ⊆ cthickening sd T'.support := subset_union_left.trans hQR₁s
  have hR₁s : R₁.support ⊆ cthickening sd T'.support := subset_union_right.trans hQR₁s
  have hQbs : Q.boundary.support ⊆ cthickening sd T'.boundary.support :=
    subset_union_left.trans hQbS₁s
  have hS₁s : S₁.support ⊆ cthickening sd T'.boundary.support := subset_union_right.trans hQbS₁s
  have hPbs : P.boundary.support ⊆ cthickening sn Q.boundary.support :=
    subset_union_left.trans hPbS's
  have hS's : S'.support ⊆ cthickening sn Q.boundary.support := subset_union_right.trans hPbS's
  refine ⟨Pc, β, R, S, hPcβ β hPβ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω
    obtain ⟨η, hη⟩ := pull ω
    have hηω : ∀ x, (ω : EuclideanForm (Eucl (m + 1 + ℓ)) (m + 1)) x =
        ρ⁻¹ ^ (m + 1) • (η : EuclideanForm (Eucl (m + 1 + ℓ)) (m + 1)) (ρ⁻¹ • x) := by
      intro x
      rw [hη]
      simp only [smul_smul, ← mul_pow, inv_mul_cancel₀ hρ0, mul_inv_cancel₀ hρ0, one_pow,
        one_smul]
    rw [(hT' η ω hηω).symm, hPc ω η hη, hbR ω η hη, hS ω η hη, hS'']
    linarith [hTQ η, hQP η]
  · calc Pc.mass = ENNReal.ofReal (ρ ^ (m + 1)) * P.mass := hPcm
      _ ≤ ENNReal.ofReal (ρ ^ (m + 1)) * (C₂ * (C₁ * T'.mass)) := by
          gcongr
          exact hPm.trans (by gcongr)
      _ = (C₁ : ℝ≥0∞) * C₂ * (ENNReal.ofReal (ρ ^ (m + 1)) * ENNReal.ofReal (ρ⁻¹ ^ (m + 1))) *
          T.mass := by
          rw [hT'm]
          ring
      _ = (C₁ : ℝ≥0∞) * C₂ * T.mass := by rw [hcancel, mul_one]
      _ ≤ ((C₁ + C₁ * C₂ : ℝ≥0) : ℝ≥0∞) * T.mass := mul_le_mul_left hC12 _
  · calc Pc.boundary.mass = ENNReal.ofReal (ρ ^ m) * P.boundary.mass := hbPcm
      _ ≤ ENNReal.ofReal (ρ ^ m) * (C₂ * (C₁ * T'.boundary.mass)) := by
          gcongr
          exact hPbm.trans (by gcongr)
      _ = (C₁ : ℝ≥0∞) * C₂ * (ENNReal.ofReal (ρ ^ m) * ENNReal.ofReal (ρ⁻¹ ^ m)) *
          T.boundary.mass := by
          rw [hbT'm]
          ring
      _ = (C₁ : ℝ≥0∞) * C₂ * T.boundary.mass := by rw [hcancel, mul_one]
      _ ≤ ((C₁ + C₁ * C₂ : ℝ≥0) : ℝ≥0∞) * T.boundary.mass := mul_le_mul_left hC12 _
  · calc R.mass = ENNReal.ofReal (ρ ^ (m + 2)) * R₁.mass := hRm
      _ ≤ ENNReal.ofReal (ρ ^ (m + 2)) * (C₁ * T'.mass) := by gcongr
      _ = (C₁ : ℝ≥0∞) * ENNReal.ofReal ρ *
          (ENNReal.ofReal (ρ ^ (m + 1)) * ENNReal.ofReal (ρ⁻¹ ^ (m + 1))) * T.mass := by
          rw [hT'm, hpow2]
          ring
      _ = (C₁ : ℝ≥0∞) * ENNReal.ofReal ρ * T.mass := by rw [hcancel, mul_one]
      _ ≤ ((C₁ + C₁ * C₂ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ρ * T.mass :=
          mul_le_mul_left (mul_le_mul_left hC1 _) _
  · calc S.mass = ENNReal.ofReal (ρ ^ (m + 1)) * S''.mass := hSm
      _ ≤ ENNReal.ofReal (ρ ^ (m + 1)) *
          (C₁ * T'.boundary.mass + C₂ * (C₁ * T'.boundary.mass)) := by
          gcongr
          calc S''.mass ≤ S₁.mass + S'.mass := hS''m
            _ ≤ C₁ * T'.boundary.mass + C₂ * Q.boundary.mass := add_le_add hS₁m hS'm
            _ ≤ C₁ * T'.boundary.mass + C₂ * (C₁ * T'.boundary.mass) := by gcongr
      _ = ((C₁ : ℝ≥0∞) + C₁ * C₂) * ENNReal.ofReal ρ *
          (ENNReal.ofReal (ρ ^ m) * ENNReal.ofReal (ρ⁻¹ ^ m)) * T.boundary.mass := by
          rw [hbT'm, hpow1]
          ring
      _ = ((C₁ + C₁ * C₂ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ρ * T.boundary.mass := by
          rw [hcancel, mul_one, ENNReal.coe_add, ENNReal.coe_mul]
  · rw [hPcs, hRs]
    refine union_subset (hscale _ _ ?_) (hscale _ _ ?_)
    · rw [← hT's]
      exact hPs.trans (hcc _ _ hQs)
    · rw [← hT's]
      exact hR₁s.trans (hc1 _)
  · rw [hbPcs, hSs]
    refine union_subset (hscale _ _ ?_) (hscale _ _ ?_)
    · rw [← hbT's]
      exact hPbs.trans (hcc _ _ hQbs)
    · rw [← hbT's]
      exact hS''s.trans (union_subset (hS₁s.trans (hc1 _)) (hS's.trans (hcc _ _ hQbs)))
  · intro hTim
    obtain ⟨hQim, hR₁im⟩ := hIM₁ (hT'im hTim)
    obtain ⟨hβ, hPim⟩ := hIMP hQim
    exact ⟨hβ, hPcim hPim, hRim hR₁im⟩
  · intro hTim hTbim
    have hT'im' := hT'im hTim
    have hS₁im := hIM₂ hT'im' (hbT'im hTbim)
    have hQim := (hIM₁ hT'im').1
    have hPim := (hIMP hQim).2
    have hS'im : IsIntegerMultiplicity S' :=
      IsIntegerMultiplicity.int_linear_comb _ _ Q P S' 1 (-1) hQim hPim fun ω => by
        rw [← hQP ω]
        push_cast
        ring
    have hS''im : IsIntegerMultiplicity S'' :=
      IsIntegerMultiplicity.int_linear_comb _ _ S₁ S' S'' 1 1 hS₁im hS'im fun ω => by
        rw [hS'']
        push_cast
        ring
    exact hSim hS''im

end DifferentialGeometry.Analysis.GeometricMeasure.Currents
