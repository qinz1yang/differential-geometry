/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.MassCompactness
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.IntegerSeries
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.BesicovitchFedererProjection
public import DifferentialGeometry.Analysis.Integration.Measure.Radon.PolarRepresentation
public import DifferentialGeometry.Analysis.Integration.Measure.Radon.VectorFunctionalEnvelope

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal _root_.Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Currents

open Currents
open CurrentOn
open AreaFormula Rectifiable

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal _root_.Topology

private theorem boundary_mass_le_massOn_of_eq_on_open : ∀ (P m : ℕ) (U₁ U₂ W V : Set (EuclideanSpace ℝ (Fin P))) (X : CurrentOn U₁ (m + 1)) (A : CurrentOn U₂ (m + 1)), IsOpen W → W ⊆ U₂ → IsCompact (closure V) → closure V ⊆ W → (∀ (η : TestFormOn U₁ (m + 1)) (η' : TestFormOn U₂ (m + 1)), (∀ x ∈ V, (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x = (η' : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x) → X η = A η') → X.boundary.mass ≤ A.boundary.massOn W := by
  intro P m U₁ U₂ W V X A hW hWU hV hVW hXA
  obtain ⟨δ, hδ, hCW⟩ := hV.exists_cthickening_subset_open hW hVW
  have hCc : IsCompact (cthickening δ (closure V)) := hV.cthickening
  have hVC : closure V ⊆ interior (cthickening δ (closure V)) :=
    (self_subset_thickening hδ _).trans
      (interior_maximal (thickening_subset_cthickening δ _) isOpen_thickening)
  obtain ⟨χ, hχ1, hχ0, hχI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin P))) (n := ⊤) isClosed_closure hVC
  have hχs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ : EuclideanSpace ℝ (Fin P) → ℝ) :=
    contMDiff_iff_contDiff.mp χ.contMDiff
  have hhom : ∀ (c : ℝ) (α : Covector (EuclideanSpace ℝ (Fin P)) m),
      euclideanCovectorNorm (c • α) = |c| * euclideanCovectorNorm α := by
    intro c α
    unfold euclideanCovectorNorm
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs <;> simp [mul_pow]
  refine sSup_le ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  set ψf : EuclideanForm (EuclideanSpace ℝ (Fin P)) m := (ψ : EuclideanForm (EuclideanSpace ℝ (Fin P)) m)
  let ψ'f : EuclideanForm (EuclideanSpace ℝ (Fin P)) m := fun x => χ x • ψf x
  have hψ'0 : ∀ x ∉ cthickening δ (closure V), ψ'f x = 0 := fun x hx => by
    simp only [ψ'f, hχ0 x hx, zero_smul]
  have hψ'C : tsupport ψ'f ⊆ cthickening δ (closure V) :=
    closure_minimal (Function.support_subset_iff'.mpr hψ'0) isClosed_cthickening
  let ψ' : TestFormOn U₂ m :=
    ⟨ψ'f, ⟨⟨hχs.smul ψ.property.1.1, HasCompactSupport.intro hCc hψ'0⟩, hψ'C.trans (hCW.trans hWU)⟩⟩
  have hψ'adm : ψ' ∈ massAdmissibleOn U₂ m W := by
    refine ⟨hψ'C.trans hCW, fun x => ?_⟩
    change euclideanCovectorNorm (χ x • ψf x) ≤ 1
    rw [hhom, abs_of_nonneg (hχI x).1]
    calc χ x * euclideanCovectorNorm (ψf x) ≤ 1 * 1 :=
          mul_le_mul (hχI x).2 (hψ.2 x) (euclideanCovectorNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hloc : ∀ x ∈ V, extDeriv ψf x = extDeriv ψ'f x := by
    intro x hx
    apply Filter.EventuallyEq.extDeriv_eq
    filter_upwards [nhds_le_nhdsSet (subset_closure hx) hχ1] with y hy
    simp only [ψ'f, hy, one_smul]
  have key : X.boundary ψ = A.boundary ψ' := by
    rw [CurrentOn.boundary_apply, CurrentOn.boundary_apply]
    exact hXA _ _ hloc
  calc ENNReal.ofReal (X.boundary ψ) = ENNReal.ofReal (A.boundary ψ') := by rw [key]
    _ ≤ A.boundary.massOn W := A.boundary.le_massOn hψ'adm

theorem integrableOn_rectifiableCurrentIntegral : ∀ (P k : ℕ) (U M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k), IsRectifiableTriple U k M θ ξ → (∀ (K : Set (EuclideanSpace ℝ (Fin P))) (b : Covector (EuclideanSpace ℝ (Fin P)) k), IsCompact K → K ⊆ U → IntegrableOn (fun x => θ x * ξ x b) (M ∩ K) (μHE[k] : Measure (EuclideanSpace ℝ (Fin P)))) ∧ ∀ ω : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k, Continuous ω → HasCompactSupport ω → tsupport ω ⊆ U → IntegrableOn (fun x => θ x * ξ x (ω x)) M (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) := by
  intro P k U M θ ξ hT
  have hunit : ∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M),
      ∀ α : Covector (EuclideanSpace ℝ (Fin P)) k, ‖ξ x α‖ ≤ ‖α‖ := by
    filter_upwards [hT.orients] with x hx α
    obtain ⟨τ, hτ, -, hξ⟩ := hx
    have hs : ‖simpleNVector τ α‖ ≤ ‖α‖ :=
      calc ‖simpleNVector τ α‖ = ‖α τ‖ := rfl
        _ ≤ ‖α‖ * ∏ i, ‖τ i‖ := α.le_opNorm τ
        _ = ‖α‖ := by simp [hτ.norm_eq_one]
    rcases hξ with h | h
    · rw [h]; exact hs
    · rw [h, neg_apply, norm_neg]; exact hs
  have hmeas : ∀ ω : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k,
      AEStronglyMeasurable ω ((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) →
      AEStronglyMeasurable (fun x => ξ x (ω x)) ((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) := by
    intro ω hω
    have hev : Continuous fun p : NVector (EuclideanSpace ℝ (Fin P)) k × Covector (EuclideanSpace ℝ (Fin P)) k => p.1 p.2 :=
      continuous_fst.clm_apply continuous_snd
    exact hev.comp_aestronglyMeasurable (hT.aestronglyMeasurable.prodMk hω)
  have hK : ∀ (K : Set (EuclideanSpace ℝ (Fin P))) (ω : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k) (C : ℝ), IsCompact K →
      K ⊆ U → AEStronglyMeasurable ω ((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) →
      (∀ x, ‖ω x‖ ≤ C) →
      IntegrableOn (fun x => θ x * ξ x (ω x)) (M ∩ K) (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) := by
    intro K ω C hKc hKU hω hC
    have hle : (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M ∩ K) ≤
        (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M :=
      Measure.restrict_mono Set.inter_subset_left le_rfl
    have hθ : Integrable θ ((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M ∩ K)) :=
      hT.integrableOn K hKc hKU
    refine hθ.mul_bdd (c := C) ((hmeas ω hω).mono_measure hle) ?_
    filter_upwards [ae_mono hle hunit] with x hx
    exact (hx (ω x)).trans (hC x)
  refine ⟨fun K b hKc hKU => hK K (fun _ => b) ‖b‖ hKc hKU aestronglyMeasurable_const
    (fun _ => le_rfl), ?_⟩
  intro ω hωc hωs hωU
  obtain ⟨C, hC⟩ := hωc.bounded_above_of_compact_support hωs
  refine (hK (tsupport ω) ω C hωs hωU hωc.aestronglyMeasurable hC).of_ae_sdiff_eq_zero
    hT.nullMeasurableSet (Filter.Eventually.of_forall fun x hx => ?_)
  have hx' : x ∉ tsupport ω := fun h => hx.2 ⟨hx.1, h⟩
  rw [image_eq_zero_of_notMem_tsupport hx', map_zero, mul_zero]

theorem rectifiableCurrentIntegral_congr_on_open :
    ∀ (P k : ℕ) (M M' : Set (EuclideanSpace ℝ (Fin P))) (θ θ' : EuclideanSpace ℝ (Fin P) → ℝ) (ξ ξ' : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k)
      (V : Set (EuclideanSpace ℝ (Fin P))), IsOpen V → (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) (symmDiff M M' ∩ V) = 0 →
      (∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M ∩ V)), θ x = θ' x ∧ ξ x = ξ' x) →
      ∀ ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k, tsupport ω ⊆ V →
        rectifiableCurrentIntegral k M θ ξ ω = rectifiableCurrentIntegral k M' θ' ξ' ω := by
  intro P k M M' θ θ' ξ ξ' V hV hMM' hθξ ω hω
  have hvan : ∀ (η : EuclideanSpace ℝ (Fin P) → ℝ) (ζ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k) (x : EuclideanSpace ℝ (Fin P)), x ∉ V →
      η x * ζ x (ω x) = 0 := by
    intro η ζ x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hω h)), map_zero, mul_zero]
  have hcut : ∀ (A : Set (EuclideanSpace ℝ (Fin P))) (η : EuclideanSpace ℝ (Fin P) → ℝ) (ζ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k),
      ∫ x in A, η x * ζ x (ω x) ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) =
        ∫ x in A ∩ V, η x * ζ x (ω x) ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) := by
    intro A η ζ
    rw [inter_comm, ← Measure.restrict_restrict hV.measurableSet,
      setIntegral_eq_integral_of_forall_compl_eq_zero (hvan η ζ)]
  have hset : M ∩ V =ᵐ[(μHE[k] : Measure (EuclideanSpace ℝ (Fin P)))] M' ∩ V := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ hMM'
      rintro x ⟨⟨hxM, hxV⟩, hx⟩
      exact ⟨Or.inl ⟨hxM, fun hxM' => hx ⟨hxM', hxV⟩⟩, hxV⟩
    · refine measure_mono_null ?_ hMM'
      rintro x ⟨⟨hxM', hxV⟩, hx⟩
      exact ⟨Or.inr ⟨hxM', fun hxM => hx ⟨hxM, hxV⟩⟩, hxV⟩
  have hae : ∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M ∩ V)),
      θ x * ξ x (ω x) = θ' x * ξ' x (ω x) := by
    filter_upwards [hθξ] with x hx
    rw [hx.1, hx.2]
  calc rectifiableCurrentIntegral k M θ ξ ω
      = ∫ x in M ∩ V, θ x * ξ x (ω x) ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) := hcut M θ ξ
    _ = ∫ x in M ∩ V, θ' x * ξ' x (ω x) ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) := integral_congr_ae hae
    _ = ∫ x in M' ∩ V, θ' x * ξ' x (ω x) ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) :=
        setIntegral_congr_set hset
    _ = rectifiableCurrentIntegral k M' θ' ξ' ω := (hcut M' θ' ξ').symm

theorem exists_current_eq_rectifiableCurrentIntegral : ∀ (P n : ℕ) (V M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n), IsRectifiableTriple V n M θ ξ → ∃ X : CurrentOn V n, ∀ ω : TestFormOn V n, X ω = rectifiableCurrentIntegral n M θ ξ ω := by
  intro P n V M θ ξ hTr
  have hint : ∀ ω : TestFormOn V n, IntegrableOn
      (fun x => θ x * ξ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x)) M (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) :=
    fun ω => (integrableOn_rectifiableCurrentIntegral P n V M θ ξ hTr).2 _
      ω.property.1.1.continuous ω.property.1.2 ω.property.2
  have hub : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M),
      ∀ α : Covector (EuclideanSpace ℝ (Fin P)) n, |ξ x α| ≤ ‖α‖ := by
    filter_upwards [hTr.orients] with x hx
    obtain ⟨τ, hτ, -, hξ⟩ := hx
    intro α
    have h1 : |simpleNVector τ α| ≤ ‖α‖ := by
      rw [simpleNVector_apply, ← Real.norm_eq_abs]
      calc ‖α τ‖ ≤ ‖α‖ * ∏ i, ‖τ i‖ := α.le_opNorm τ
        _ = ‖α‖ := by simp [hτ.1]
    rcases hξ with h | h
    · rw [h]
      exact h1
    · rw [h]
      simpa [abs_neg] using h1
  let L : AlgebraicCurrentOn V n :=
    { toFun := fun ω => rectifiableCurrentIntegral n M θ ξ ω
      map_add' := by
        intro ω η
        simp only [rectifiableCurrentIntegral]
        rw [← integral_add (hint ω) (hint η)]
        refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
        simp only [Submodule.coe_add, Pi.add_apply, map_add, mul_add]
      map_smul' := by
        intro c ω
        simp only [rectifiableCurrentIntegral, RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
        simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul]
        ring }
  refine ⟨⟨L, ?_⟩, fun ω => rfl⟩
  intro ωs hconv
  obtain ⟨K, hK, hKV, hsupp, -, hderiv⟩ := hconv
  have hsmall : ∀ δ > 0, ∀ᶠ j in atTop, ∀ x ∈ K,
      ‖(ωs j : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x‖ < δ := by
    intro δ hδ
    have h0 := (Metric.tendstoUniformlyOn_iff.mp (hderiv 0)) δ hδ
    filter_upwards [h0] with j hj x hx
    have := hj x hx
    rw [dist_comm, dist_eq_norm] at this
    simpa [norm_iteratedFDeriv_zero] using this
  have hIK : IntegrableOn θ (M ∩ K) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) :=
    hTr.integrableOn K hK hKV
  set C : ℝ := ∫ x in M ∩ K, θ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))
  have hgint : Integrable (K.indicator θ) ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) := by
    rw [integrable_indicator_iff hK.measurableSet, IntegrableOn,
      Measure.restrict_restrict hK.measurableSet, inter_comm]
    exact hIK
  have hgC : ∫ x, K.indicator θ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) = C := by
    rw [integral_indicator hK.measurableSet, Measure.restrict_restrict hK.measurableSet,
      inter_comm]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (|C| + 1) := by positivity
  filter_upwards [hsmall _ hδ] with j hj
  rw [Real.dist_eq, sub_zero]
  have hbound : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M),
      ‖θ x * ξ x ((ωs j : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x)‖ ≤
        (ε / (|C| + 1)) * K.indicator θ x := by
    filter_upwards [hub, ae_restrict_mem₀ hTr.nullMeasurableSet] with x hx hxM
    have hθ := hTr.pos x hxM
    by_cases hxK : x ∈ K
    · rw [indicator_of_mem hxK, Real.norm_eq_abs, abs_mul, abs_of_pos hθ]
      calc θ x * |ξ x ((ωs j : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x)|
          ≤ θ x * ‖(ωs j : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x‖ :=
            mul_le_mul_of_nonneg_left (hx _) hθ.le
        _ ≤ θ x * (ε / (|C| + 1)) := mul_le_mul_of_nonneg_left (hj x hxK).le hθ.le
        _ = ε / (|C| + 1) * θ x := mul_comm _ _
    · have hz : (ωs j : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hxK (hsupp j h))
      rw [indicator_of_notMem hxK, hz, map_zero, mul_zero, norm_zero, mul_zero]
  have hle := norm_integral_le_of_norm_le (hgint.const_mul (ε / (|C| + 1))) hbound
  rw [integral_const_mul, hgC, Real.norm_eq_abs] at hle
  change |∫ x in M, θ x * ξ x ((ωs j : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x)
    ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))| < ε
  calc _ ≤ ε / (|C| + 1) * C := hle
    _ ≤ ε / (|C| + 1) * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) hδ.le
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg C]

theorem hasWeightedApproximateTangentSpaceAt_congr_on_open :
    ∀ (P k : ℕ) (M M' : Set (EuclideanSpace ℝ (Fin P))) (θ θ' : EuclideanSpace ℝ (Fin P) → ℝ) (x : EuclideanSpace ℝ (Fin P)) (V : Set (EuclideanSpace ℝ (Fin P))),
      IsOpen V → x ∈ V → (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) (symmDiff M M' ∩ V) = 0 →
      (∀ᵐ y ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M ∩ V)), θ y = θ' y) → θ x = θ' x →
      ∀ L : Submodule ℝ (EuclideanSpace ℝ (Fin P)), HasWeightedApproximateTangentSpaceAt k M θ x L →
        HasWeightedApproximateTangentSpaceAt k M' θ' x L := by
  open Rectifiable (blowUp) in
  intro P k M M' θ θ' x V hV hxV hMM' hθθ' hθx L hL
  have hnull : ∀ r : ℝ, r ≠ 0 → ∀ Z : Set (EuclideanSpace ℝ (Fin P)), (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) Z = 0 →
      (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) (blowUp x r '' Z) = 0 := by
    open scoped Pointwise in
    intro r hr Z hZ
    have himage : blowUp x r '' Z = r⁻¹ • (IsometryEquiv.subRight x '' Z) := by
      rw [← Set.image_smul, Set.image_image]
      rfl
    rw [himage, Measure.euclideanHausdorffMeasure_smul₀ k (inv_ne_zero hr),
      (IsometryEquiv.subRight x).isometry.euclideanHausdorffMeasure_image, hZ, smul_zero]
  have hinv : ∀ r : ℝ, r ≠ 0 → ∀ z : EuclideanSpace ℝ (Fin P), x + r • blowUp x r z = z := by
    intro r hr z
    simp only [blowUp, smul_smul, mul_inv_cancel₀ hr, one_smul, add_sub_cancel]
  obtain ⟨N, hNsub, hNmeas, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hθθ')
  rw [Measure.restrict_apply hNmeas] at hN0
  refine ⟨hL.1, fun f => ?_⟩
  rw [← hθx]
  refine (hL.2 f).congr' ?_
  obtain ⟨R, hR, hfR⟩ := f.hasCompactSupport.exists_pos_le_norm
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp hV x hxV
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hR)] with r hr
  obtain ⟨hr0, hrR⟩ := hr
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin P) => x + r • y :=
    continuous_const.add (continuous_const_smul r)
  set W : Set (EuclideanSpace ℝ (Fin P)) := (fun y => x + r • y) ⁻¹' V with hW
  have hWmeas : MeasurableSet W := (hV.preimage hcont).measurableSet
  have hvan : ∀ g : EuclideanSpace ℝ (Fin P) → ℝ, ∀ y, y ∉ W → f y * g (x + r • y) = 0 := by
    intro g y hy
    have hfy : f y = 0 := by
      apply hfR
      have h1 : x + r • y ∉ ball x δ := fun h => hy (hδV h)
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr0, not_lt] at h1
      rw [lt_div_iff₀ hR] at hrR
      exact le_of_lt (lt_of_mul_lt_mul_left (hrR.trans_le h1) hr0.le)
    rw [hfy, zero_mul]
  have hcut : ∀ (S : Set (EuclideanSpace ℝ (Fin P))) (g : EuclideanSpace ℝ (Fin P) → ℝ),
      ∫ y in blowUp x r '' S, f y * g (x + r • y) ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) =
        ∫ y in W ∩ blowUp x r '' S, f y * g (x + r • y) ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) := by
    intro S g
    rw [← Measure.restrict_restrict hWmeas,
      setIntegral_eq_integral_of_forall_compl_eq_zero (hvan g)]
  have hset : W ∩ blowUp x r '' M =ᵐ[(μHE[k] : Measure (EuclideanSpace ℝ (Fin P)))] W ∩ blowUp x r '' M' := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ (hnull r hr0.ne' _ hMM')
      rintro y ⟨⟨hyW, z, hzM, rfl⟩, hy⟩
      refine ⟨z, ⟨Or.inl ⟨hzM, fun hzM' => hy ⟨hyW, z, hzM', rfl⟩⟩, ?_⟩, rfl⟩
      simpa [hW, hinv r hr0.ne' z] using hyW
    · refine measure_mono_null ?_ (hnull r hr0.ne' _ hMM')
      rintro y ⟨⟨hyW, z, hzM, rfl⟩, hy⟩
      refine ⟨z, ⟨Or.inr ⟨hzM, fun hzM' => hy ⟨hyW, z, hzM', rfl⟩⟩, ?_⟩, rfl⟩
      simpa [hW, hinv r hr0.ne' z] using hyW
  have hae : ∀ᵐ y ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict (W ∩ blowUp x r '' M)),
      f y * θ (x + r • y) = f y * θ' (x + r • y) := by
    have hN'meas : MeasurableSet ((fun y => x + r • y) ⁻¹' N) :=
      hNmeas.preimage hcont.measurable
    rw [ae_iff]
    refine measure_mono_null (t := (fun y => x + r • y) ⁻¹' N) ?_ ?_
    · intro y hy
      by_contra hyN
      apply hy
      have hθy : θ (x + r • y) = θ' (x + r • y) := by
        by_contra hne
        exact hyN (hNsub hne)
      rw [hθy]
    · rw [Measure.restrict_apply hN'meas]
      refine measure_mono_null ?_ (hnull r hr0.ne' _ hN0)
      rintro y ⟨hyN, hyW, z, hzM, rfl⟩
      refine ⟨z, ⟨?_, hzM, ?_⟩, rfl⟩
      · simpa [hinv r hr0.ne' z] using hyN
      · simpa [hW, hinv r hr0.ne' z] using hyW
  calc ∫ y in blowUp x r '' M, f y * θ (x + r • y) ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P)))
      = ∫ y in W ∩ blowUp x r '' M, f y * θ (x + r • y) ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) :=
        hcut M θ
    _ = ∫ y in W ∩ blowUp x r '' M, f y * θ' (x + r • y) ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) :=
        integral_congr_ae hae
    _ = ∫ y in W ∩ blowUp x r '' M', f y * θ' (x + r • y) ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) := by
        rw [Measure.restrict_congr_set hset]
    _ = ∫ y in blowUp x r '' M', f y * θ' (x + r • y) ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) :=
        (hcut M' θ').symm

theorem integral_mul_eq_of_smooth_compactSupport_eq : ∀ (P : ℕ) (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin P))) (g₁ g₂ : EuclideanSpace ℝ (Fin P) → ℝ), Integrable g₁ μ₁ → Integrable g₂ μ₂ → ∀ O : Set (EuclideanSpace ℝ (Fin P)), IsOpen O → (∀ φ : EuclideanSpace ℝ (Fin P) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ O → ∫ x, φ x * g₁ x ∂μ₁ = ∫ x, φ x * g₂ x ∂μ₂) → ∀ φ : EuclideanSpace ℝ (Fin P) → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ O → ∫ x, φ x * g₁ x ∂μ₁ = ∫ x, φ x * g₂ x ∂μ₂ := by
  intro P μ₁ μ₂ g₁ g₂ hg₁ hg₂ O hO hsmooth φ hφ hφc hφO
  have happrox : ∀ ε : ℝ, 0 < ε → ∃ η : EuclideanSpace ℝ (Fin P) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η ∧
      HasCompactSupport η ∧ tsupport η ⊆ O ∧ ∀ x, dist (η x) (φ x) ≤ ε := by
    intro ε hε
    obtain ⟨V, hVo, hKV, hVO, hVc⟩ :=
      exists_open_between_and_isCompact_closure hφc.isCompact hO hφO
    obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ :=
      exists_contDiff_support_eq_eq_one_iff (n := ⊤) hVo (isClosed_tsupport φ) hKV
    obtain ⟨δ, hδ, hφδ⟩ :=
      Metric.uniformContinuous_iff.mp (hφc.uniformContinuous_of_continuous hφ) ε hε
    obtain ⟨ψ₀, hψ₀s, hψ₀c, hψ₀d, hψ₀r, hψ₀0⟩ :=
      exists_contDiff_tsupport_subset (n := ⊤) (ball_mem_nhds (0 : EuclideanSpace ℝ (Fin P)) hδ)
    have hψ₀nn : ∀ y, 0 ≤ ψ₀ y := fun y => (hψ₀r (mem_range_self y)).1
    have hψ₀int : 0 < ∫ y, ψ₀ y :=
      hψ₀d.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hψ₀c (fun y => hψ₀nn y)
        (hψ₀0.symm ▸ one_ne_zero : ψ₀ 0 ≠ 0)
    set ψ : EuclideanSpace ℝ (Fin P) → ℝ := fun y => (∫ z, ψ₀ z)⁻¹ * ψ₀ y with hψ_def
    have hψd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := contDiff_const.mul hψ₀d
    have hψc : HasCompactSupport ψ := hψ₀c.mul_left
    have hψnn : ∀ y, 0 ≤ ψ y := fun y => mul_nonneg (inv_nonneg.mpr hψ₀int.le) (hψ₀nn y)
    have hψs : Function.support ψ ⊆ ball 0 δ :=
      (Function.support_mul_subset_right _ _).trans ((subset_tsupport ψ₀).trans hψ₀s)
    have hψ1 : ∫ y, ψ y = 1 := by
      rw [hψ_def, integral_const_mul, inv_mul_cancel₀ hψ₀int.ne']
    obtain ⟨f, hf, hfd⟩ : ∃ f : EuclideanSpace ℝ (Fin P) → ℝ,
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ ∀ x, dist (f x) (φ x) ≤ ε :=
      ⟨convolution ψ φ (ContinuousLinearMap.lsmul ℝ ℝ) volume,
        hψc.contDiff_convolution_left _ hψd hφ.locallyIntegrable,
        fun x => dist_convolution_le hε.le hψs hψnn hψ1 hφ.aestronglyMeasurable
          fun y hy => (hφδ (mem_ball.mp hy)).le⟩
    have hηs : tsupport (fun x => χ x * f x) ⊆ closure V := by
      refine tsupport_mul_subset_left.trans ?_
      rw [tsupport, hχs]
    refine ⟨fun x => χ x * f x, hχ.mul hf, hVc.of_isClosed_subset (isClosed_tsupport _) hηs,
      hηs.trans hVO, fun x => ?_⟩
    change dist (χ x * f x) (φ x) ≤ ε
    by_cases hx : x ∈ tsupport φ
    · rw [(hχ1 x).1 hx, one_mul]
      exact hfd x
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hχx := hχr (mem_range_self x)
      have hfx : |f x| ≤ ε := by simpa [h0, Real.dist_eq] using hfd x
      rw [h0, Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hχx.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hχx.2).trans hfx
  choose η hηd hηc hηO hηφ using fun n : ℕ => happrox (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨M, hM⟩ := hφc.exists_bound_of_continuous hφ
  have hlim : ∀ (μ : Measure (EuclideanSpace ℝ (Fin P))) (g : EuclideanSpace ℝ (Fin P) → ℝ), Integrable g μ →
      Tendsto (fun n => ∫ x, η n x * g x ∂μ) atTop (𝓝 (∫ x, φ x * g x ∂μ)) := by
    intro μ g hg
    refine tendsto_integral_of_dominated_convergence (fun x => (M + 1) * ‖g x‖)
      (fun n => (hηd n).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (hg.norm.const_mul _) (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have h1 : dist (η n x) (φ x) ≤ 1 := (hηφ n x).trans <| by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      calc ‖η n x‖ ≤ ‖φ x‖ + ‖η n x - φ x‖ := norm_le_norm_add_norm_sub' _ _
        _ ≤ M + 1 := add_le_add (hM x) (by rwa [← dist_eq_norm])
    · refine Tendsto.mul_const _ (tendsto_iff_dist_tendsto_zero.mpr ?_)
      exact squeeze_zero (fun n => dist_nonneg) (fun n => hηφ n x)
        tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_nhds_unique
    ((hlim μ₁ g₁ hg₁).congr fun n => hsmooth _ (hηd n) (hηc n) (hηO n)) (hlim μ₂ g₂ hg₂)

theorem integral_mul_eq_of_continuous_compactSupport_eq : ∀ (P : ℕ) (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin P))) (g₁ g₂ : EuclideanSpace ℝ (Fin P) → ℝ), Integrable g₁ μ₁ → Integrable g₂ μ₂ → ∀ O : Set (EuclideanSpace ℝ (Fin P)), IsOpen O → (∀ φ : EuclideanSpace ℝ (Fin P) → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ O → ∫ x, φ x * g₁ x ∂μ₁ = ∫ x, φ x * g₂ x ∂μ₂) → ∀ h : EuclideanSpace ℝ (Fin P) → ℝ, Measurable h → (∃ C : ℝ, ∀ x, |h x| ≤ C) → (∀ x, x ∉ O → h x = 0) → ∫ x, h x * g₁ x ∂μ₁ = ∫ x, h x * g₂ x ∂μ₂ := by
  intro P μ₁ μ₂ g₁ g₂ hg₁ hg₂ O hO H h hh ⟨C, hC⟩ hhO
  have split : ∀ (μ : Measure (EuclideanSpace ℝ (Fin P))) (g : EuclideanSpace ℝ (Fin P) → ℝ), Integrable g μ →
      ∀ f : EuclideanSpace ℝ (Fin P) → ℝ, Measurable f → ∀ D : ℝ, (∀ x, |f x| ≤ D) →
        ∫ x, f x ∂(μ.withDensity fun x => ENNReal.ofReal (g x)) -
          ∫ x, f x ∂(μ.withDensity fun x => ENNReal.ofReal (-g x)) = ∫ x, f x * g x ∂μ := by
    intro μ g hg f hf D hD
    have hb : ∀ {ρ : Measure (EuclideanSpace ℝ (Fin P))}, ∀ᵐ x ∂ρ, ‖f x‖ ≤ D :=
      Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hD x
    have hmax : ∀ t : ℝ, ENNReal.ofReal (max t 0) = ENNReal.ofReal t := by
      intro t
      rcases le_total t 0 with ht | ht
      · rw [max_eq_right ht, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos ht]
      · rw [max_eq_left ht]
    have hpos : ∀ u : EuclideanSpace ℝ (Fin P) → ℝ, Integrable u μ →
        ∫ x, f x ∂(μ.withDensity fun x => ENNReal.ofReal (u x)) = ∫ x, max (u x) 0 * f x ∂μ := by
      intro u hu
      have : IsFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal (u x)) :=
        isFiniteMeasure_withDensity_ofReal hu.2
      have hρ : AEMeasurable (fun x => ENNReal.ofReal (u x)) μ :=
        ENNReal.measurable_ofReal.comp_aemeasurable hu.aemeasurable
      have e₁ : ∫⁻ x, ENNReal.ofReal (f x) ∂(μ.withDensity fun x => ENNReal.ofReal (u x)) =
          ∫⁻ x, ENNReal.ofReal (max (u x) 0 * f x) ∂μ := by
        rw [lintegral_withDensity_eq_lintegral_mul₀ hρ hf.ennreal_ofReal.aemeasurable]
        refine lintegral_congr fun x => ?_
        rw [Pi.mul_apply, ENNReal.ofReal_mul (le_max_right _ _), hmax]
      have e₂ : ∫⁻ x, ENNReal.ofReal (-f x) ∂(μ.withDensity fun x => ENNReal.ofReal (u x)) =
          ∫⁻ x, ENNReal.ofReal (-(max (u x) 0 * f x)) ∂μ := by
        have hnf : AEMeasurable (fun x => ENNReal.ofReal (-f x)) μ :=
          hf.neg.ennreal_ofReal.aemeasurable
        rw [lintegral_withDensity_eq_lintegral_mul₀ hρ hnf]
        refine lintegral_congr fun x => ?_
        rw [Pi.mul_apply, ← mul_neg, ENNReal.ofReal_mul (le_max_right _ _), hmax]
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part
          (Integrable.of_bound hf.aestronglyMeasurable D hb),
        integral_eq_lintegral_pos_part_sub_lintegral_neg_part
          (hu.pos_part.mul_bdd hf.aestronglyMeasurable hb), e₁, e₂]
    rw [hpos g hg, hpos (fun x => -g x) hg.neg,
      ← integral_sub (hg.pos_part.mul_bdd hf.aestronglyMeasurable hb)
        (hg.neg_part.mul_bdd hf.aestronglyMeasurable hb)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have := max_zero_sub_max_neg_zero_eq_self (g x)
    simp only
    linear_combination (f x) * this
  set m₁ : Measure (EuclideanSpace ℝ (Fin P)) := (μ₁.withDensity fun x => ENNReal.ofReal (g₁ x)) +
    μ₂.withDensity fun x => ENNReal.ofReal (-g₂ x) with hm₁
  set m₂ : Measure (EuclideanSpace ℝ (Fin P)) := (μ₁.withDensity fun x => ENNReal.ofReal (-g₁ x)) +
    μ₂.withDensity fun x => ENNReal.ofReal (g₂ x) with hm₂
  have : IsFiniteMeasure (μ₁.withDensity fun x => ENNReal.ofReal (g₁ x)) :=
    isFiniteMeasure_withDensity_ofReal hg₁.2
  have : IsFiniteMeasure (μ₁.withDensity fun x => ENNReal.ofReal (-g₁ x)) :=
    isFiniteMeasure_withDensity_ofReal hg₁.neg.2
  have : IsFiniteMeasure (μ₂.withDensity fun x => ENNReal.ofReal (g₂ x)) :=
    isFiniteMeasure_withDensity_ofReal hg₂.2
  have : IsFiniteMeasure (μ₂.withDensity fun x => ENNReal.ofReal (-g₂ x)) :=
    isFiniteMeasure_withDensity_ofReal hg₂.neg.2
  have : IsFiniteMeasure m₁ := by rw [hm₁]; infer_instance
  have : IsFiniteMeasure m₂ := by rw [hm₂]; infer_instance
  have star : ∀ f : EuclideanSpace ℝ (Fin P) → ℝ, Measurable f → ∀ D : ℝ, (∀ x, |f x| ≤ D) →
      ∫ x, f x ∂m₁ - ∫ x, f x ∂m₂ = ∫ x, f x * g₁ x ∂μ₁ - ∫ x, f x * g₂ x ∂μ₂ := by
    intro f hf D hD
    have hb : ∀ {ρ : Measure (EuclideanSpace ℝ (Fin P))}, ∀ᵐ x ∂ρ, ‖f x‖ ≤ D :=
      Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hD x
    have i : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin P))) [IsFiniteMeasure ρ], Integrable f ρ :=
      fun ρ _ => Integrable.of_bound hf.aestronglyMeasurable D hb
    rw [hm₁, hm₂, integral_add_measure (i _) (i _), integral_add_measure (i _) (i _),
      ← split μ₁ g₁ hg₁ f hf D hD, ← split μ₂ g₂ hg₂ f hf D hD]
    ring
  have agree : ∀ φ : EuclideanSpace ℝ (Fin P) → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ O →
      ∫ x, φ x ∂m₁ = ∫ x, φ x ∂m₂ := by
    intro φ hφ hφc hφO
    obtain ⟨D, hD⟩ := hφ.bounded_above_of_compact_support hφc
    have := star φ hφ.measurable D fun x => by simpa [Real.norm_eq_abs] using hD x
    rw [H φ hφ hφc hφO, sub_self, sub_eq_zero] at this
    exact this
  have le_of_agree : ∀ (ρ₁ ρ₂ : Measure (EuclideanSpace ℝ (Fin P))) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂],
      (∀ φ : EuclideanSpace ℝ (Fin P) → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ O →
        ∫ x, φ x ∂ρ₁ = ∫ x, φ x ∂ρ₂) →
      ∀ V : Set (EuclideanSpace ℝ (Fin P)), IsOpen V → V ⊆ O → ρ₁ V ≤ ρ₂ V := by
    intro ρ₁ ρ₂ _ _ hρ V hV hVO
    rw [hV.measure_eq_iSup_isCompact ρ₁]
    refine iSup_le fun K => iSup_le fun hKV => iSup_le fun hK => ?_
    obtain ⟨φ, hφK, hφc, hφV, hφ01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hV hKV
    have hφi : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin P))) [IsFiniteMeasure ρ], Integrable φ ρ := by
      intro ρ _
      refine Integrable.of_bound φ.continuous.aestronglyMeasurable 1
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hφ01 x).1], (hφ01 x).2⟩
    have h₁ : ρ₁.real K ≤ ∫ x, φ x ∂ρ₁ := by
      rw [← integral_indicator_one hK.measurableSet]
      refine integral_mono ((integrable_const (1 : ℝ)).indicator hK.measurableSet) (hφi ρ₁)
        fun x => ?_
      by_cases hx : x ∈ K
      · simp [Set.indicator_of_mem hx, hφK hx]
      · simp [Set.indicator_of_notMem hx, (hφ01 x).1]
    have h₂ : ∫ x, φ x ∂ρ₂ ≤ ρ₂.real V := by
      rw [← integral_indicator_one hV.measurableSet]
      refine integral_mono (hφi ρ₂) ((integrable_const (1 : ℝ)).indicator hV.measurableSet)
        fun x => ?_
      by_cases hx : x ∈ V
      · simp [Set.indicator_of_mem hx, (hφ01 x).2]
      · have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hx' => hx (hφV hx')
        simp [Set.indicator_of_notMem hx, this]
    have := h₁.trans ((hρ φ φ.continuous hφc (hφV.trans hVO)).le.trans h₂)
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 this
  have eq_open : ∀ V : Set (EuclideanSpace ℝ (Fin P)), IsOpen V → V ⊆ O → m₁ V = m₂ V := fun V hV hVO =>
    le_antisymm (le_of_agree m₁ m₂ agree V hV hVO)
      (le_of_agree m₂ m₁ (fun φ hφ hφc hφO => (agree φ hφ hφc hφO).symm) V hV hVO)
  have hrestr : m₁.restrict O = m₂.restrict O := by
    refine ext_of_generate_finite {s | IsOpen s} BorelSpace.measurable_eq isPiSystem_isOpen
      (fun s hs => ?_) ?_
    · have hs' : IsOpen s := hs
      rw [Measure.restrict_apply hs'.measurableSet, Measure.restrict_apply hs'.measurableSet]
      exact eq_open _ (hs'.inter hO) inter_subset_right
    · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
      exact eq_open O hO subset_rfl
  have hint : ∫ x, h x ∂m₁ = ∫ x, h x ∂m₂ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := m₁) hhO,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := m₂) hhO, hrestr]
  have := star h hh C hC
  rw [hint, sub_self] at this
  linarith

theorem IsRectifiableTriple.inter_open :
    ∀ (P n : ℕ) (U U' V M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n),
      IsRectifiableTriple U n M θ ξ → IsOpen V → M ∩ V ⊆ U' →
      (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U' →
        IntegrableOn θ (M ∩ V ∩ K) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) →
      IsRectifiableTriple U' n (M ∩ V) θ ξ := by
  intro P n U U' V M θ ξ hTr hV hsub hint
  have hnull : NullMeasurableSet (M ∩ V) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) :=
    hTr.nullMeasurableSet.inter hV.measurableSet.nullMeasurableSet
  refine
    { subset := hsub
      nullMeasurableSet := hnull
      countablyRectifiable := hTr.countablyRectifiable.mono inter_subset_left
      pos := fun x hx => hTr.pos x hx.1
      integrableOn := hint
      aestronglyMeasurable :=
        hTr.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
      orients := ?_ }
  have h1 : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M ∩ V)), ∃ τ : Fin n → EuclideanSpace ℝ (Fin P),
      Orthonormal ℝ τ ∧
      HasWeightedApproximateTangentSpaceAt n M θ x (Submodule.span ℝ (range τ)) ∧
      (ξ x = simpleNVector τ ∨ ξ x = -simpleNVector τ) :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hTr.orients
  have hsd : (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (symmDiff M (M ∩ V) ∩ V) = 0 := by
    have : symmDiff M (M ∩ V) ∩ V = ∅ := by
      ext x
      simp only [Set.mem_symmDiff, mem_inter_iff, mem_empty_iff_false, iff_false]
      tauto
    rw [this, measure_empty]
  filter_upwards [h1, ae_restrict_mem₀ hnull] with x hx hxMV
  obtain ⟨τ, hτ, htan, hξ⟩ := hx
  exact ⟨τ, hτ, hasWeightedApproximateTangentSpaceAt_congr_on_open P n M (M ∩ V) θ θ x V hV hxMV.2 hsd
    (Filter.Eventually.of_forall (fun _ => rfl)) rfl _ htan, hξ⟩

private theorem compactL1DualField_represents_test {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.Regular]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : Lp H 1 μ →L[ℝ] ℝ) (hT : ‖T‖ ≤ 1) (f : CompactlySupportedContinuousMap X H) :
    T (compactlySupportedToL1 μ f) =
      ∫ x in tsupport f, inner ℝ (f x)
        (compactL1DualField μ (tsupport f) f.hasCompactSupport T hT x) ∂μ := by
  let K : Set X := tsupport f
  have hK : IsCompact K := f.hasCompactSupport
  let _ : Fact (μ K < ∞) := ⟨hK.measure_lt_top⟩
  have hf : MemLp (f : X → H) 2 (μ.restrict K) :=
    f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  have hzero : zeroExtendL1Continuous μ hK.measurableSet
      ((hf.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLp f) =
        compactlySupportedToL1 μ f := by
    apply Lp.ext
    refine (zeroExtendL1Continuous_coeFn_toLp μ hK.measurableSet _).trans ?_
    refine EventuallyEq.trans ?_ (compactlySupportedToL1_coeFn μ f).symm
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
  rw [← hzero]
  exact (boundedFiniteRestrictedL1Field_spec μ hK.measurableSet T hT).2.2 f hf

private theorem restriction_theory : (∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (X : CurrentOn U k) (μ : Measure (EuclideanSpace ℝ (Fin P))) (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k), IsMeasureRepresentation X μ v → ∀ W, IsCompactlyContainedOpen W U → X.massOn W < ∞) ∧ (∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (X : CurrentOn U k) (A : Set (EuclideanSpace ℝ (Fin P))) (S₁ S₂ : CurrentOn U k), IsRestriction X A S₁ → IsRestriction X A S₂ → S₁ = S₂) ∧ (∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ X : CurrentOn U k, (∀ W, IsCompactlyContainedOpen W U → X.massOn W < ∞) → ∃ μ : Measure (EuclideanSpace ℝ (Fin P)), IsMassMeasure X μ ∧ (∀ A : Set (EuclideanSpace ℝ (Fin P)), MeasurableSet A → ∃ S : CurrentOn U k, IsRestriction X A S) ∧ ∀ (A : Set (EuclideanSpace ℝ (Fin P))) (S : CurrentOn U k), IsRestriction X A S → ∀ W : Set (EuclideanSpace ℝ (Fin P)), IsOpen W → W ⊆ U → S.massOn W = μ (W ∩ A)) := by
  classical
  have coeff : ∀ (P k : ℕ), ∃ (cv : Covector (EuclideanSpace ℝ (Fin P)) k →L[ℝ] EuclideanSpace ℝ (Fin k → Fin P))
      (emb : EuclideanSpace ℝ (Fin k → Fin P) →L[ℝ] Covector (EuclideanSpace ℝ (Fin P)) k),
      (∀ α, ‖cv α‖ = euclideanCovectorNorm α) ∧ (∀ α, emb (cv α) = α) ∧
      (∀ c, euclideanCovectorNorm (emb c) ≤ ‖c‖) := by
    intro P k
    classical
    obtain ⟨cv, hcv⟩ : ∃ cv : Covector (EuclideanSpace ℝ (Fin P)) k →L[ℝ] EuclideanSpace ℝ (Fin k → Fin P),
        ∀ α J, cv α J = if StrictMono J then
          α (fun i => EuclideanSpace.basisFun (Fin P) ℝ (J i)) else 0 := by
      refine ⟨(EuclideanSpace.equiv (Fin k → Fin P) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun J => if StrictMono J then
          simpleNVector (fun i => EuclideanSpace.basisFun (Fin P) ℝ (J i)) else 0), fun α J => ?_⟩
      by_cases hJ : StrictMono J <;> simp [hJ]
    have hcvn : ∀ α, ‖cv α‖ = euclideanCovectorNorm α := by
      intro α
      rw [EuclideanSpace.norm_eq]
      unfold euclideanCovectorNorm
      congr 1
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [hcv]
      by_cases hJ : StrictMono J <;> simp [hJ]
    have hK : ∀ β γ : IncreasingMultiIndex k P,
        wedgeCovectors k (fun j => EuclideanSpace.proj (β j))
          (fun j => EuclideanSpace.single (γ j) (1 : ℝ)) = if β = γ then 1 else 0 := by
      intro β γ
      rw [wedgeCovectors_apply_det]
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
    obtain ⟨emb, hemb⟩ : ∃ emb : EuclideanSpace ℝ (Fin k → Fin P) →L[ℝ] Covector (EuclideanSpace ℝ (Fin P)) k,
        ∀ c, emb c = ∑ I : IncreasingMultiIndex k P,
          c (⇑I) • wedgeCovectors k (fun j => EuclideanSpace.proj (I j)) :=
      ⟨∑ I : IncreasingMultiIndex k P, (EuclideanSpace.proj (⇑I : Fin k → Fin P)).smulRight
          (wedgeCovectors k (fun j => EuclideanSpace.proj (I j))), fun c => by simp⟩
    refine ⟨cv, emb, hcvn, fun α => ?_, fun c => ?_⟩
    · rw [hemb]
      conv_rhs => rw [covector_eq_sum_euclideanCovectorCoordinate_smul_wedge P k α]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [hcv, ite_eq_left I.strictMono]
      simp [euclideanCovectorCoordinate, EuclideanSpace.basisFun_apply]
    · rw [← hcvn, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro J _
      rw [hcv]
      split_ifs with hJ
      · have hγ : (fun i => EuclideanSpace.basisFun (Fin P) ℝ (J i)) =
            fun j => EuclideanSpace.single ((OrderEmbedding.ofStrictMono J hJ) j) (1 : ℝ) := by
          funext i
          simp [EuclideanSpace.basisFun_apply]
        have hval : emb c (fun i => EuclideanSpace.basisFun (Fin P) ℝ (J i)) = c J := by
          rw [hγ, hemb, ContinuousAlternatingMap.sum_apply]
          simp only [ContinuousAlternatingMap.smul_apply, hK, smul_eq_mul, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rfl
        exact le_of_eq (by rw [hval])
      · have h := sq_nonneg ‖c J‖
        simpa using h
  have intOn : ∀ {P k : ℕ} {U : Set (EuclideanSpace ℝ (Fin P))} (hU : IsOpen U)
      {X : CurrentOn U k} {μ : Measure (EuclideanSpace ℝ (Fin P))} {v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k}
      (hrep : IsMeasureRepresentation X μ v) {K : Set (EuclideanSpace ℝ (Fin P))} (hK : IsCompact K) (hKU : K ⊆ U)
      (α : Covector (EuclideanSpace ℝ (Fin P)) k), IntegrableOn (fun x => v x α) K μ := by
    intro P k U hU X μ v hrep K hK hKU α
    obtain ⟨W, hW, hcov⟩ := exists_compactlyContainedOpen_exhaustion P U hU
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
  have R0 : ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (X : CurrentOn U k)
      (μ : Measure (EuclideanSpace ℝ (Fin P))) (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k), IsMeasureRepresentation X μ v →
      ∀ W, IsCompactlyContainedOpen W U → X.massOn W < ∞ := by
    intro P k U hU X μ v hrep W hW
    obtain ⟨hWo, hWc, hWU⟩ := hW
    let d : IncreasingMultiIndex k P → Covector (EuclideanSpace ℝ (Fin P)) k :=
      fun I => wedgeCovectors k (fun j => EuclideanSpace.proj (I j))
    have hint : ∀ I, IntegrableOn (fun x => v x (d I)) (closure W) μ :=
      fun I => intOn hU hrep hWc hWU (d I)
    set C : ℝ := ∑ I, ∫ x in closure W, |v x (d I)| ∂μ with hC
    have key : ∀ ω ∈ massAdmissibleOn U k W, X ω ≤ C := by
      intro ω hω
      obtain ⟨hωW, hω1⟩ := hω
      rw [(hrep ω).2]
      have hpt : ∀ x, v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤
          (closure W).indicator (fun x => ∑ I, |v x (d I)|) x := by
        intro x
        by_cases hx : x ∈ closure W
        · rw [indicator_of_mem hx]
          rw [covector_eq_sum_euclideanCovectorCoordinate_smul_wedge P k
            ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x), map_sum]
          apply Finset.sum_le_sum
          intro I _
          rw [map_smul, smul_eq_mul]
          calc euclideanCovectorCoordinate ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) I * v x (d I)
              ≤ |euclideanCovectorCoordinate ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) I * v x (d I)| :=
                le_abs_self _
            _ = |euclideanCovectorCoordinate ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) I| * |v x (d I)| :=
                abs_mul _ _
            _ ≤ 1 * |v x (d I)| := by
                apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
                exact (abs_euclideanCovectorCoordinate_le_covectorEuclideanNorm P k _ I).trans (hω1 x)
            _ = |v x (d I)| := one_mul _
        · have h0 : (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0 :=
            image_eq_zero_of_notMem_tsupport (fun h => hx (subset_closure (hωW h)))
          simp [h0, indicator_of_notMem hx]
      have hintS : Integrable (fun x => ∑ I, |v x (d I)|) (μ.restrict (closure W)) :=
        integrable_finsetSum _ (fun I _ => (hint I).abs)
      calc ∫ x, v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ
          ≤ ∫ x, (closure W).indicator (fun x => ∑ I, |v x (d I)|) x ∂μ :=
            integral_mono (hrep ω).1 ((integrable_indicator_iff isClosed_closure.measurableSet).2 hintS) hpt
        _ = ∫ x in closure W, ∑ I, |v x (d I)| ∂μ := integral_indicator isClosed_closure.measurableSet
        _ = C := integral_finsetSum _ (fun I _ => (hint I).abs)
    have hle : X.massOn W ≤ ENNReal.ofReal C := by
      apply sSup_le
      rintro r ⟨ω, hω, rfl⟩
      exact ENNReal.ofReal_le_ofReal (key ω hω)
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have setInt : ∀ {P k : ℕ} {U : Set (EuclideanSpace ℝ (Fin P))} (hU : IsOpen U)
      {X : CurrentOn U k} {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin P))} {v₁ v₂ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k}
      (hrep₁ : IsMeasureRepresentation X μ₁ v₁) (hrep₂ : IsMeasureRepresentation X μ₂ v₂)
      {A : Set (EuclideanSpace ℝ (Fin P))} (hA : MeasurableSet A) (ω : TestFormOn U k),
      ∫ x in A, v₁ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ₁ =
        ∫ x in A, v₂ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ₂ := by
    intro P k U hU X μ₁ μ₂ v₁ v₂ hrep₁ hrep₂ A hA ω
    have hKc : IsCompact (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k)) := ω.2.1.2
    have hKU : tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ U := ω.2.2
    obtain ⟨W, hW, hcov⟩ := exists_compactlyContainedOpen_exhaustion P U hU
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
      have hcont := integral_mul_eq_of_smooth_compactSupport_eq P (μ₁.restrict (closure O))
        (μ₂.restrict (closure O)) _ _ hg₁ hg₂ O hWo hsmooth
      refine integral_mul_eq_of_continuous_compactSupport_eq P (μ₁.restrict (closure O))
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
          conv_lhs => rw [covector_eq_sum_euclideanCovectorCoordinate_smul_wedge P k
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
  have R1 : ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (X : CurrentOn U k)
      (A : Set (EuclideanSpace ℝ (Fin P))) (S₁ S₂ : CurrentOn U k), IsRestriction X A S₁ →
      IsRestriction X A S₂ → S₁ = S₂ := by
    intro P k U hU X A S₁ S₂ h₁ h₂
    obtain ⟨hA, μ₁, v₁, hrep₁, hS₁⟩ := h₁
    obtain ⟨-, μ₂, v₂, hrep₂, hS₂⟩ := h₂
    apply CurrentOn.ext
    intro ω
    rw [hS₁, hS₂]
    exact setInt hU hrep₁ hrep₂ hA ω
  have euclNormLe : ∀ {P k : ℕ} (α : Covector (EuclideanSpace ℝ (Fin P)) k),
      euclideanCovectorNorm α ≤ Real.sqrt (Fintype.card (Fin k → Fin P)) * ‖α‖ := by
    intro P k α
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
  have restrCur : ∀ {P k : ℕ} {U : Set (EuclideanSpace ℝ (Fin P))} (μ : Measure (EuclideanSpace ℝ (Fin P)))
      (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k)
      (hint : ∀ ω : TestFormOn U k, Integrable (fun x => v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) μ)
      (hfin : ∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → μ K < ∞)
      (hv : ∀ (x : EuclideanSpace ℝ (Fin P)) (α : Covector (EuclideanSpace ℝ (Fin P)) k), |v x α| ≤ euclideanCovectorNorm α)
      (A : Set (EuclideanSpace ℝ (Fin P))), ∃ S : CurrentOn U k, ∀ ω : TestFormOn U k,
        S ω = ∫ x in A, v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ := by
    intro P k U μ v hint hfin hv A
    let T : AlgebraicCurrentOn U k :=
      { toFun := fun ω => ∫ x in A, v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ
        map_add' := by
          intro ω η
          simp only [Submodule.coe_add, Pi.add_apply, map_add]
          exact integral_add (hint ω).integrableOn (hint η).integrableOn
        map_smul' := by
          intro c ω
          simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
          exact integral_const_mul c _ }
    refine ⟨⟨T, ?_⟩, fun ω => rfl⟩
    intro ωs hconv
    obtain ⟨K, hK, hKU, hsupp, -, hunif⟩ := hconv
    set c : ℝ := Real.sqrt (Fintype.card (Fin k → Fin P)) with hc
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    have hμK : μ K < ∞ := hfin K hK hKU
    rw [Metric.tendsto_atTop]
    intro ε hε
    set δ : ℝ := ε / ((c + 1) * (μ.real K + 1)) with hδ
    have hδpos : 0 < δ := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 (hunif 0) δ hδpos)
    refine ⟨N, fun j hj => ?_⟩
    have hb : ∀ x ∈ K, ‖(ωs j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x‖ < δ := by
      intro x hx
      have h := hN j hj x hx
      simpa [dist_eq_norm, norm_iteratedFDeriv_zero] using h
    have hpt : ∀ x, ‖v x ((ωs j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)‖ ≤ K.indicator (fun _ => c * δ) x := by
      intro x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, Real.norm_eq_abs]
        calc |v x ((ωs j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)|
            ≤ euclideanCovectorNorm ((ωs j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) := hv x _
          _ ≤ c * ‖(ωs j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x‖ := euclNormLe _
          _ ≤ c * δ := mul_le_mul_of_nonneg_left (hb x hx).le hc0
      · have h0 : (ωs j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp j h))
        rw [indicator_of_notMem hx, h0, map_zero, norm_zero]
    have hgi : Integrable (K.indicator (fun _ : EuclideanSpace ℝ (Fin P) => c * δ)) μ :=
      (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hμK.ne)
    have hbound : ‖T (ωs j)‖ ≤ c * δ * μ.real K := by
      calc ‖T (ωs j)‖ = ‖∫ x in A, v x ((ωs j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ‖ := rfl
        _ ≤ ∫ x in A, K.indicator (fun _ => c * δ) x ∂μ :=
            norm_integral_le_of_norm_le hgi.integrableOn (Eventually.of_forall hpt)
        _ ≤ ∫ x, K.indicator (fun _ => c * δ) x ∂μ :=
            setIntegral_le_integral hgi (Eventually.of_forall (fun x =>
              indicator_nonneg (fun _ _ => mul_nonneg hc0 hδpos.le) x))
        _ = c * δ * μ.real K := by
            rw [integral_indicator hK.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
    rw [dist_zero_right]
    calc ‖T (ωs j)‖ ≤ c * δ * μ.real K := hbound
      _ < ε := by
        have hμr : 0 ≤ μ.real K := measureReal_nonneg
        rw [hδ]
        have hden : 0 < (c + 1) * (μ.real K + 1) := by positivity
        rw [show c * (ε / ((c + 1) * (μ.real K + 1))) * μ.real K =
            ε * (c * μ.real K / ((c + 1) * (μ.real K + 1))) by ring]
        have hlt : c * μ.real K / ((c + 1) * (μ.real K + 1)) < 1 := by
          rw [div_lt_one hden]; nlinarith
        calc ε * (c * μ.real K / ((c + 1) * (μ.real K + 1))) < ε * 1 :=
              mul_lt_mul_of_pos_left hlt hε
          _ = ε := mul_one ε
  have massLe : ∀ {P k : ℕ} {U : Set (EuclideanSpace ℝ (Fin P))} {μ : Measure (EuclideanSpace ℝ (Fin P))}
      {v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k}
      (hv : ∀ (x : EuclideanSpace ℝ (Fin P)) (α : Covector (EuclideanSpace ℝ (Fin P)) k), |v x α| ≤ euclideanCovectorNorm α)
      {A : Set (EuclideanSpace ℝ (Fin P))} (S : CurrentOn U k)
      (hS : ∀ ω : TestFormOn U k, S ω = ∫ x in A, v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ)
      {W : Set (EuclideanSpace ℝ (Fin P))} (hW : MeasurableSet W), S.massOn W ≤ μ (W ∩ A) := by
    intro P k U μ v hv A S hS W hW
    apply sSup_le
    rintro r ⟨ω, ⟨hωW, hω1⟩, rfl⟩
    dsimp only
    rw [hS ω]
    have hpt : ∀ x, ‖v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)‖ₑ ≤ W.indicator 1 x := by
      intro x
      by_cases hx : x ∈ W
      · rw [indicator_of_mem hx, Pi.one_apply, ← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_one.2 ((hv x _).trans (hω1 x))
      · have h0 : (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hx (hωW h))
        simp [h0]
    calc ENNReal.ofReal (∫ x in A, v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ)
        ≤ ‖∫ x in A, v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ‖ₑ := by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ ≤ ∫⁻ x in A, ‖v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ x in A, W.indicator 1 x ∂μ := lintegral_mono hpt
      _ = μ (W ∩ A) := by rw [lintegral_indicator_one hW, Measure.restrict_apply hW]
  have massEq : ∀ {P k : ℕ} {U : Set (EuclideanSpace ℝ (Fin P))} (hU : IsOpen U) {X : CurrentOn U k}
      {μ : Measure (EuclideanSpace ℝ (Fin P))} {v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k}
      (hmass : IsMassMeasure X μ) (hrep : IsMeasureRepresentation X μ v)
      (hfin : ∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → μ K < ∞)
      (hv : ∀ (x : EuclideanSpace ℝ (Fin P)) (α : Covector (EuclideanSpace ℝ (Fin P)) k), |v x α| ≤ euclideanCovectorNorm α)
      {A : Set (EuclideanSpace ℝ (Fin P))} (hA : MeasurableSet A) (S : CurrentOn U k)
      (hS : ∀ ω : TestFormOn U k, S ω = ∫ x in A, v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ)
      {W : Set (EuclideanSpace ℝ (Fin P))} (hW : IsOpen W) (hWU : W ⊆ U), S.massOn W = μ (W ∩ A) := by
    intro P k U hU X μ v hmass hrep hfin hv A hA S hS W hW hWU
    apply le_antisymm (massLe hv S hS hW.measurableSet)
    obtain ⟨S', hS'⟩ := restrCur μ v (fun ω => (hrep ω).1) hfin hv Aᶜ
    have hV : ∀ V, IsCompactlyContainedOpen V U → μ (V ∩ A) ≤ S.massOn V := by
      intro V hVc
      have hX : X.massOn V ≤ S.massOn V + S'.massOn V := by
        apply sSup_le
        rintro r ⟨ω, hω, rfl⟩
        dsimp only
        have hsum : X ω = S ω + S' ω := by
          rw [hS, hS', (hrep ω).2, integral_add_compl hA (hrep ω).1]
        rw [hsum]
        exact ENNReal.ofReal_add_le.trans (add_le_add (S.le_massOn hω) (S'.le_massOn hω))
      have h1 : S'.massOn V ≤ μ (V ∩ Aᶜ) := massLe hv S' hS' hVc.1.measurableSet
      have hfinV : μ (V ∩ Aᶜ) ≠ ⊤ :=
        ne_top_of_le_ne_top (hfin _ hVc.2.1 hVc.2.2).ne
          (measure_mono (inter_subset_left.trans subset_closure))
      apply ENNReal.le_of_add_le_add_right hfinV
      calc μ (V ∩ A) + μ (V ∩ Aᶜ) = μ V := by
            rw [← Set.sdiff_eq, measure_inter_add_sdiff V hA]
        _ = X.massOn V := hmass.2 V hVc
        _ ≤ S.massOn V + S'.massOn V := hX
        _ ≤ S.massOn V + μ (V ∩ Aᶜ) := add_le_add_right h1 _
    obtain ⟨Wi, hWi, hcov⟩ := exists_compactlyContainedOpen_exhaustion P U hU
    have hσ : SigmaFinite (μ.restrict (W ∩ A)) := by
      refine Measure.FiniteSpanningSetsIn.sigmaFinite (C := {s | MeasurableSet s})
        ⟨fun i => Wi i ∪ Uᶜ, fun i => ((hWi i).1.measurableSet.union hU.measurableSet.compl),
          fun i => ?_, ?_⟩
      · rw [Measure.restrict_apply ((hWi i).1.measurableSet.union hU.measurableSet.compl)]
        calc μ ((Wi i ∪ Uᶜ) ∩ (W ∩ A)) ≤ μ (closure (Wi i)) := measure_mono (by
                rintro x ⟨hx1 | hx1, hx2, -⟩
                · exact subset_closure hx1
                · exact absurd (hWU hx2) hx1)
          _ < ∞ := hfin _ (hWi i).2.1 (hWi i).2.2
      · ext x
        simp only [mem_iUnion, mem_univ, iff_true, mem_union, mem_compl_iff]
        by_cases hx : x ∈ U
        · obtain ⟨i, hi⟩ := hcov {x} isCompact_singleton (singleton_subset_iff.2 hx)
          exact ⟨i, Or.inl (hi rfl)⟩
        · exact ⟨0, Or.inr hx⟩
    obtain ⟨C, hCc, hCsub, hnull⟩ := locally_lipschitz_image_inner_compact_approx P μ (W ∩ A)
      (hW.measurableSet.inter hA).nullMeasurableSet hσ
    have hle1 : μ (W ∩ A) ≤ μ (⋃ j, C j) := by
      calc μ (W ∩ A) ≤ μ ((W ∩ A) ∩ ⋃ j, C j) + μ ((W ∩ A) \ ⋃ j, C j) :=
            measure_le_inter_add_sdiff μ _ _
        _ = μ ((W ∩ A) ∩ ⋃ j, C j) := by rw [hnull, add_zero]
        _ ≤ μ (⋃ j, C j) := measure_mono inter_subset_right
    rw [measure_iUnion_eq_iSup_accumulate] at hle1
    refine hle1.trans (iSup_le fun n => ?_)
    have hDc : IsCompact (Set.accumulate C n) := by
      rw [Set.accumulate_def]
      exact (Set.finite_Iic n).isCompact_biUnion (fun j _ => hCc j)
    have hDsub : Set.accumulate C n ⊆ W ∩ A := by
      rw [Set.accumulate_def]
      exact iUnion₂_subset (fun j _ => hCsub j)
    obtain ⟨i, hi⟩ := hcov _ hDc (hDsub.trans (inter_subset_left.trans hWU))
    have hVc : IsCompactlyContainedOpen (W ∩ Wi i) U :=
      ⟨hW.inter (hWi i).1,
        (hWi i).2.1.of_isClosed_subset isClosed_closure (closure_mono inter_subset_right),
        (closure_mono inter_subset_right).trans (hWi i).2.2⟩
    calc μ (Set.accumulate C n) ≤ μ ((W ∩ Wi i) ∩ A) := measure_mono (fun x hx =>
            ⟨⟨(hDsub hx).1, hi hx⟩, (hDsub hx).2⟩)
      _ ≤ S.massOn (W ∩ Wi i) := hV _ hVc
      _ ≤ S.massOn W := S.massOn_mono inter_subset_left
  have extL : ∀ {P k : ℕ} {U : Set (EuclideanSpace ℝ (Fin P))} (hU : IsOpen U) (X : CurrentOn U k)
      (hX : ∀ W, IsCompactlyContainedOpen W U → X.massOn W < ∞),
      ∃ L : (EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k) → ℝ,
        (∀ ω : TestFormOn U k, L (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) = X ω) ∧
        (∀ φ ψ : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ U →
          Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ U → L (φ + ψ) = L φ + L ψ) ∧
        (∀ (c : ℝ) (φ : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k), Continuous φ → HasCompactSupport φ →
          tsupport φ ⊆ U → L (c • φ) = c * L φ) ∧
        (∀ (V : Set (EuclideanSpace ℝ (Fin P))) (φ : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k), IsOpen V → V ⊆ U → Continuous φ →
          HasCompactSupport φ → tsupport φ ⊆ V → (∀ x, euclideanCovectorNorm (φ x) ≤ 1) →
          ENNReal.ofReal (L φ) ≤ X.massOn V) := by
    intro P k U hU X hX
    classical
    obtain ⟨cv, emb, hcvn, -, -⟩ := coeff P k
    have hN_sub : ∀ α β γ : Covector (EuclideanSpace ℝ (Fin P)) k, euclideanCovectorNorm (α - β) ≤
        euclideanCovectorNorm (α - γ) + euclideanCovectorNorm (γ - β) := by
      intro α β γ
      rw [← hcvn, ← hcvn, ← hcvn, map_sub, map_sub, map_sub]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hN_comm : ∀ α β : Covector (EuclideanSpace ℝ (Fin P)) k,
        euclideanCovectorNorm (α - β) = euclideanCovectorNorm (β - α) := by
      intro α β
      rw [← hcvn, ← hcvn, map_sub, map_sub, norm_sub_rev]
    have hN_smul : ∀ (c : ℝ) (α : Covector (EuclideanSpace ℝ (Fin P)) k),
        euclideanCovectorNorm (c • α) = |c| * euclideanCovectorNorm α := by
      intro c α
      rw [← hcvn, ← hcvn, map_smul, norm_smul, Real.norm_eq_abs]
    have hN_add : ∀ α β : Covector (EuclideanSpace ℝ (Fin P)) k,
        euclideanCovectorNorm (α + β) ≤ euclideanCovectorNorm α + euclideanCovectorNorm β := by
      intro α β
      rw [← hcvn, ← hcvn, ← hcvn, map_add]
      exact norm_add_le _ _
    obtain ⟨Wx, hWx, hcov⟩ := exists_compactlyContainedOpen_exhaustion P U hU
    have hccU : ∀ V₁ V₂ : Set (EuclideanSpace ℝ (Fin P)), IsCompactlyContainedOpen V₁ U → IsCompactlyContainedOpen V₂ U →
        IsCompactlyContainedOpen (V₁ ∪ V₂) U := by
      rintro V₁ V₂ ⟨h1o, h1c, h1U⟩ ⟨h2o, h2c, h2U⟩
      refine ⟨h1o.union h2o, ?_, ?_⟩
      · rw [closure_union]; exact h1c.union h2c
      · rw [closure_union]; exact union_subset h1U h2U
    have hF1 : ∀ V : Set (EuclideanSpace ℝ (Fin P)), IsCompactlyContainedOpen V U → ∀ (ω : TestFormOn U k) (C : ℝ),
        tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ V →
        (∀ x, euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ C) →
        |X ω| ≤ (X.massOn V).toReal * C := by
      intro V hV ω C hωV hC
      exact abs_apply_le_of_massOn_le P k U V X ω _ C ENNReal.toReal_nonneg
        (by rw [ENNReal.ofReal_toReal (hX V hV).ne]) hωV hC
    have hcoe_sub : ∀ a b : TestFormOn U k, ((a - b : TestFormOn U k) : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) =
        (a : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) - (b : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) := fun a b => rfl
    have hclose : ∀ V : Set (EuclideanSpace ℝ (Fin P)), IsCompactlyContainedOpen V U →
        ∀ (η η' : ℕ → TestFormOn U k) (δ : ℕ → ℝ),
        (∀ j, tsupport (η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ V) →
        (∀ j, tsupport (η' j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ V) →
        (∀ j x, euclideanCovectorNorm ((η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x -
          (η' j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ δ j) →
        Tendsto δ atTop (𝓝 0) → Tendsto (fun j => X (η j) - X (η' j)) atTop (𝓝 0) := by
      intro V hV η η' δ hη hη' hδ hδ0
      have hbd : ∀ j, |X (η j) - X (η' j)| ≤ (X.massOn V).toReal * δ j := by
        intro j
        have hsub : X (η j) - X (η' j) = X (η j - η' j) := (map_sub X.toAlgebraicCurrent _ _).symm
        rw [hsub]
        refine hF1 V hV (η j - η' j) (δ j) ?_ (fun x => ?_)
        · rw [hcoe_sub]
          exact (tsupport_sub _ _).trans (union_subset (hη j) (hη' j))
        · rw [hcoe_sub, Pi.sub_apply]
          exact hδ j x
      have h2 : Tendsto (fun j => (X.massOn V).toReal * δ j) atTop (𝓝 0) := by
        simpa using hδ0.const_mul (X.massOn V).toReal
      exact squeeze_zero_norm (fun j => by rw [Real.norm_eq_abs]; exact hbd j) h2
    have hseq : ∀ φ : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k, Continuous φ → HasCompactSupport φ →
        tsupport φ ⊆ U → ∃ V : Set (EuclideanSpace ℝ (Fin P)), IsCompactlyContainedOpen V U ∧
          ∃ η : ℕ → TestFormOn U k, (∀ j, tsupport (η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ V) ∧
          ∀ (j : ℕ) x, euclideanCovectorNorm (φ x - (η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤
            1 / ((j : ℝ) + 1) := by
      intro φ hφ hφc hφU
      obtain ⟨i, hi⟩ := hcov _ hφc hφU
      refine ⟨Wx i, hWx i, ?_⟩
      choose η hηV hηφ using fun j : ℕ => exists_testFormOn_covectorEuclideanNorm_sub_le P k U (Wx i) φ
        (hWx i).1 (subset_closure.trans (hWx i).2.2) hφ hφc hi (1 / ((j : ℝ) + 1))
        Nat.one_div_pos_of_nat
      exact ⟨η, hηV, hηφ⟩
    have hlim : ∀ φ : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k, Continuous φ → HasCompactSupport φ →
        tsupport φ ⊆ U → ∃ l : ℝ, ∀ V : Set (EuclideanSpace ℝ (Fin P)), IsCompactlyContainedOpen V U →
          ∀ (η : ℕ → TestFormOn U k) (δ : ℕ → ℝ),
          (∀ j, tsupport (η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ V) →
          (∀ j x, euclideanCovectorNorm (φ x - (η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ δ j) →
          Tendsto δ atTop (𝓝 0) → Tendsto (fun j => X (η j)) atTop (𝓝 l) := by
      intro φ hφ hφc hφU
      obtain ⟨V₀, hV₀, η₀, hη₀V, hη₀φ⟩ := hseq φ hφ hφc hφU
      have htri : ∀ (η η' : ℕ → TestFormOn U k) (δ δ' : ℕ → ℝ),
          (∀ j x, euclideanCovectorNorm (φ x - (η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ δ j) →
          (∀ j x, euclideanCovectorNorm (φ x - (η' j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ δ' j) →
          ∀ j x, euclideanCovectorNorm ((η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x -
            (η' j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ δ j + δ' j := by
        intro η η' δ δ' hη hη' j x
        calc euclideanCovectorNorm ((η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x -
              (η' j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)
            ≤ euclideanCovectorNorm ((η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x - φ x) +
              euclideanCovectorNorm (φ x - (η' j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) := hN_sub _ _ _
          _ = euclideanCovectorNorm (φ x - (η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) +
              euclideanCovectorNorm (φ x - (η' j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) := by
            rw [hN_comm ((η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) (φ x)]
          _ ≤ δ j + δ' j := add_le_add (hη j x) (hη' j x)
      have hcauchy : CauchySeq (fun j => X (η₀ j)) := by
        refine cauchySeq_of_le_tendsto_0
          (fun N : ℕ => (X.massOn V₀).toReal * (2 / ((N : ℝ) + 1))) (fun n m N hn hm => ?_) ?_
        · rw [Real.dist_eq]
          have hsub : X (η₀ n) - X (η₀ m) = X (η₀ n - η₀ m) := (map_sub X.toAlgebraicCurrent _ _).symm
          rw [hsub]
          refine (hF1 V₀ hV₀ (η₀ n - η₀ m) (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) ?_ ?_).trans ?_
          · rw [hcoe_sub]
            exact (tsupport_sub _ _).trans (union_subset (hη₀V n) (hη₀V m))
          · intro x
            rw [hcoe_sub, Pi.sub_apply]
            exact htri (fun _ => η₀ n) (fun _ => η₀ m) (fun _ => 1 / ((n : ℝ) + 1))
              (fun _ => 1 / ((m : ℝ) + 1)) (fun _ x => hη₀φ n x) (fun _ x => hη₀φ m x) 0 x
          · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
            have hn' : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
            have hm' : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
            have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) hn'
            have h2 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity) hm'
            have h3 : (2 : ℝ) / ((N : ℝ) + 1) = 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := by ring
            linarith
        · have h := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)).const_mul
            (X.massOn V₀).toReal
          simp only [mul_zero] at h
          refine h.congr fun N => ?_
          ring
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcauchy
      refine ⟨l, fun V hV η δ hηV hηδ hδ => ?_⟩
      have h0 := hclose (V ∪ V₀) (hccU _ _ hV hV₀) η η₀ (fun j => δ j + 1 / ((j : ℝ) + 1))
        (fun j => (hηV j).trans subset_union_left) (fun j => (hη₀V j).trans subset_union_right)
        (htri η η₀ δ (fun j => 1 / ((j : ℝ) + 1)) hηδ hη₀φ)
        (by simpa using hδ.add tendsto_one_div_add_atTop_nhds_zero_nat)
      have := h0.add hl
      simpa using this
    choose Lg hLg using hlim
    set L : (EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k) → ℝ := fun φ =>
      if h : Continuous φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U then Lg φ h.1 h.2.1 h.2.2 else 0
      with hL
    have hconv : ∀ φ : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k, Continuous φ → HasCompactSupport φ →
        tsupport φ ⊆ U → ∀ V : Set (EuclideanSpace ℝ (Fin P)), IsCompactlyContainedOpen V U →
          ∀ (η : ℕ → TestFormOn U k) (δ : ℕ → ℝ),
          (∀ j, tsupport (η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ V) →
          (∀ j x, euclideanCovectorNorm (φ x - (η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ δ j) →
          Tendsto δ atTop (𝓝 0) → Tendsto (fun j => X (η j)) atTop (𝓝 (L φ)) := by
      intro φ hφ hφc hφU
      have : L φ = Lg φ hφ hφc hφU := by
        rw [hL]
        exact dite_eq_left ⟨hφ, hφc, hφU⟩
      rw [this]
      exact hLg φ hφ hφc hφU
    have hcoe_add : ∀ a b : TestFormOn U k, ((a + b : TestFormOn U k) : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) =
        (a : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) + (b : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) := fun a b => rfl
    have hcoe_smul : ∀ (c : ℝ) (a : TestFormOn U k),
        ((c • a : TestFormOn U k) : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) = c • (a : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) :=
      fun c a => rfl
    refine ⟨L, fun ω => ?_, fun φ ψ hφ hφc hφU hψ hψc hψU => ?_, fun c φ hφ hφc hφU => ?_,
      fun V φ hV hVU hφ hφc hφV hφ1 => ?_⟩
    · have hω : Continuous (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) := ω.2.1.1.continuous
      obtain ⟨i, hi⟩ := hcov _ ω.2.1.2 ω.2.2
      have hb : ∀ (j : ℕ) x, euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x -
          (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ (0 : ℝ) := fun j x => by simp
      have h := hconv _ hω ω.2.1.2 ω.2.2 (Wx i) (hWx i) (fun _ => ω) (fun _ => 0) (fun _ => hi)
        hb tendsto_const_nhds
      exact tendsto_nhds_unique h tendsto_const_nhds
    · obtain ⟨V₁, hV₁, η₁, hη₁V, hη₁φ⟩ := hseq φ hφ hφc hφU
      obtain ⟨V₂, hV₂, η₂, hη₂V, hη₂ψ⟩ := hseq ψ hψ hψc hψU
      have hsupp : ∀ j, tsupport ((η₁ j + η₂ j : TestFormOn U k) : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆
          V₁ ∪ V₂ := by
        intro j
        rw [hcoe_add]
        exact (tsupport_add _ _).trans (union_subset_union (hη₁V j) (hη₂V j))
      have hb : ∀ (j : ℕ) x, euclideanCovectorNorm ((φ + ψ) x -
          ((η₁ j + η₂ j : TestFormOn U k) : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤
          1 / ((j : ℝ) + 1) + 1 / ((j : ℝ) + 1) := by
        intro j x
        have e : (φ + ψ) x - ((η₁ j + η₂ j : TestFormOn U k) : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x =
            (φ x - (η₁ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) +
              (ψ x - (η₂ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) := by
          rw [hcoe_add, Pi.add_apply, Pi.add_apply]
          abel
        rw [e]
        exact (hN_add _ _).trans (add_le_add (hη₁φ j x) (hη₂ψ j x))
      have hδ : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1) + 1 / ((j : ℝ) + 1)) atTop (𝓝 0) := by
        have h1n : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using h1n.add h1n
      have hsum := hconv (φ + ψ) (hφ.add hψ) (hφc.add hψc)
        ((tsupport_add _ _).trans (union_subset hφU hψU)) (V₁ ∪ V₂) (hccU _ _ hV₁ hV₂)
        (fun j => η₁ j + η₂ j) _ hsupp hb hδ
      have h1 := hconv φ hφ hφc hφU V₁ hV₁ η₁ _ hη₁V hη₁φ tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := hconv ψ hψ hψc hψU V₂ hV₂ η₂ _ hη₂V hη₂ψ tendsto_one_div_add_atTop_nhds_zero_nat
      refine tendsto_nhds_unique hsum ?_
      refine (h1.add h2).congr fun j => ?_
      exact (map_add X.toAlgebraicCurrent _ _).symm
    · obtain ⟨V₁, hV₁, η₁, hη₁V, hη₁φ⟩ := hseq φ hφ hφc hφU
      have hcs : tsupport (c • φ) ⊆ U := (tsupport_smul_subset_right (fun _ => c) φ).trans hφU
      have hsupp : ∀ j, tsupport ((c • η₁ j : TestFormOn U k) : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ V₁ := by
        intro j
        rw [hcoe_smul]
        exact (tsupport_smul_subset_right (fun _ => c) _).trans (hη₁V j)
      have hb : ∀ (j : ℕ) x, euclideanCovectorNorm ((c • φ) x -
          ((c • η₁ j : TestFormOn U k) : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ |c| * (1 / ((j : ℝ) + 1)) := by
        intro j x
        have e : (c • φ) x - ((c • η₁ j : TestFormOn U k) : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x =
            c • (φ x - (η₁ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) := by
          rw [hcoe_smul, Pi.smul_apply, Pi.smul_apply, smul_sub]
        rw [e, hN_smul]
        exact mul_le_mul_of_nonneg_left (hη₁φ j x) (abs_nonneg c)
      have hδ : Tendsto (fun j : ℕ => |c| * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul |c|
      have hsm := hconv (c • φ) (hφ.const_smul c) hφc.smul_left hcs V₁ hV₁ (fun j => c • η₁ j) _
        hsupp hb hδ
      have h1 := hconv φ hφ hφc hφU V₁ hV₁ η₁ _ hη₁V hη₁φ tendsto_one_div_add_atTop_nhds_zero_nat
      refine tendsto_nhds_unique hsm ?_
      refine (h1.const_mul c).congr fun j => ?_
      show c * X (η₁ j) = X (c • η₁ j)
      rw [map_smul, smul_eq_mul]
    · obtain ⟨i, hi⟩ := hcov _ hφc (hφV.trans hVU)
      choose η hηV hηφ using fun j : ℕ => exists_testFormOn_covectorEuclideanNorm_sub_le P k U
        (V ∩ Wx i) φ (hV.inter (hWx i).1) (inter_subset_left.trans hVU) hφ hφc
        (subset_inter hφV hi) (1 / ((j : ℝ) + 1)) Nat.one_div_pos_of_nat
      have hlimη := hconv φ hφ hφc (hφV.trans hVU) (Wx i) (hWx i) η _
        (fun j => (hηV j).trans inter_subset_right) hηφ tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, ∀ j, s j = (1 + 1 / ((j : ℝ) + 1))⁻¹ := ⟨_, fun j => rfl⟩
      have hs0 : ∀ j, 0 < s j := fun j => by rw [hs]; positivity
      have hslim : Tendsto s atTop (𝓝 1) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)).inv₀ (by norm_num)
        rw [show s = fun j : ℕ => (1 + 1 / ((j : ℝ) + 1))⁻¹ from funext hs]
        simpa using h
      have hadm : ∀ j, s j • η j ∈ massAdmissibleOn U k V := by
        intro j
        refine ⟨?_, fun x => ?_⟩
        · rw [hcoe_smul]
          exact (tsupport_smul_subset_right (fun _ => s j) _).trans ((hηV j).trans inter_subset_left)
        · rw [hcoe_smul, Pi.smul_apply, hN_smul, abs_of_pos (hs0 j)]
          have hle : euclideanCovectorNorm ((η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤
              1 + 1 / ((j : ℝ) + 1) := by
            have h := hN_sub ((η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) 0 (φ x)
            simp only [sub_zero] at h
            rw [hN_comm] at h
            linarith [hφ1 x, hηφ j x]
          calc s j * euclideanCovectorNorm ((η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)
              ≤ s j * (1 + 1 / ((j : ℝ) + 1)) := mul_le_mul_of_nonneg_left hle (hs0 j).le
            _ = 1 := by rw [hs]; exact inv_mul_cancel₀ (by positivity)
      have hval : Tendsto (fun j => X (s j • η j)) atTop (𝓝 (L φ)) := by
        have h := hslim.mul hlimη
        rw [one_mul] at h
        refine h.congr fun j => ?_
        show s j * X (η j) = X (s j • η j)
        rw [map_smul, smul_eq_mul]
      exact le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp hval)
        fun j => X.le_massOn (hadm j)
  have core : ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ X : CurrentOn U k,
      (∀ W, IsCompactlyContainedOpen W U → X.massOn W < ∞) →
      ∃ (μ : Measure (EuclideanSpace ℝ (Fin P))) (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k), IsMassMeasure X μ ∧
        IsMeasureRepresentation X μ v ∧ (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → μ K < ∞) ∧
        ∀ (x : EuclideanSpace ℝ (Fin P)) (α : Covector (EuclideanSpace ℝ (Fin P)) k), |v x α| ≤ euclideanCovectorNorm α := by
    intro P k U hU X hX
    classical
    obtain ⟨cv, emb, hcvn, hembcv, hembn⟩ := coeff P k
    obtain ⟨L, hLX, hLadd, hLsmul, hLbd⟩ := extL hU X hX
    obtain ⟨Wx, hWx, hcov⟩ := exists_compactlyContainedOpen_exhaustion P U hU
    let : LocallyCompactSpace U := hU.locallyCompactSpace
    obtain ⟨Φ, hΦdef⟩ : ∃ Φ : CompactlySupportedContinuousMap U (EuclideanSpace ℝ (Fin k → Fin P)) →
        EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k,
        ∀ f x, Φ f x = emb (if hx : x ∈ U then f ⟨x, hx⟩ else 0) :=
      ⟨fun f x => emb (if hx : x ∈ U then f ⟨x, hx⟩ else 0), fun _ _ => rfl⟩
    have hΦprop : ∀ f : CompactlySupportedContinuousMap U (EuclideanSpace ℝ (Fin k → Fin P)),
        Continuous (Φ f) ∧ HasCompactSupport (Φ f) ∧ tsupport (Φ f) ⊆ Subtype.val '' tsupport f := by
      intro f
      have hKc : IsCompact (Subtype.val '' tsupport f) :=
        f.hasCompactSupport.image continuous_subtype_val
      have hsupp : tsupport (fun x : EuclideanSpace ℝ (Fin P) => if hx : x ∈ U then f ⟨x, hx⟩ else 0) ⊆
          Subtype.val '' tsupport f := by
        refine closure_minimal (fun x hx => ?_) hKc.isClosed
        by_cases hxU : x ∈ U
        · refine ⟨⟨x, hxU⟩, subset_tsupport _ ?_, rfl⟩
          have hx' : f ⟨x, hxU⟩ ≠ 0 := by simpa [Function.mem_support, hxU] using hx
          exact Function.mem_support.2 hx'
        · simp [hxU] at hx
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin P) => if hx : x ∈ U then f ⟨x, hx⟩ else 0) := by
        refine ContinuousOn.continuous_of_tsupport_subset ?_ hU
          (hsupp.trans (Subtype.coe_image_subset _ _))
        rw [continuousOn_iff_continuous_domRestrict]
        convert f.continuous using 1
        funext y
        simp [Set.domRestrict_apply]
      have e : Φ f = fun x => emb (if hx : x ∈ U then f ⟨x, hx⟩ else 0) := funext (hΦdef f)
      have ht : tsupport (Φ f) ⊆ Subtype.val '' tsupport f := by
        rw [e]
        exact (tsupport_comp_subset (map_zero emb) _).trans hsupp
      refine ⟨?_, hKc.of_isClosed_subset (isClosed_tsupport _) ht, ht⟩
      rw [e]
      exact emb.continuous.comp hcont
    have hΦU : ∀ f, tsupport (Φ f) ⊆ U := fun f => (hΦprop f).2.2.trans (Subtype.coe_image_subset _ _)
    have hΦadd : ∀ f g, Φ (f + g) = Φ f + Φ g := by
      intro f g
      funext x
      simp only [hΦdef, Pi.add_apply]
      by_cases hx : x ∈ U <;> simp [hx]
    have hΦsmul : ∀ (c : ℝ) f, Φ (c • f) = c • Φ f := by
      intro c f
      funext x
      simp only [hΦdef, Pi.smul_apply]
      by_cases hx : x ∈ U <;> simp [hx]
    have hΦnorm : ∀ f (C : ℝ), 0 ≤ C → (∀ y, ‖f y‖ ≤ C) → ∀ x, euclideanCovectorNorm (Φ f x) ≤ C := by
      intro f C hC hf x
      rw [hΦdef]
      refine (hembn _).trans ?_
      by_cases hx : x ∈ U
      · rw [dite_eq_left hx]; exact hf _
      · rw [dite_eq_right hx, norm_zero]; exact hC
    obtain ⟨Lc, hLc⟩ : ∃ Lc : CompactlySupportedContinuousMap U (EuclideanSpace ℝ (Fin k → Fin P)) →ₗ[ℝ] ℝ,
        ∀ f, Lc f = L (Φ f) :=
      ⟨{ toFun := fun f => L (Φ f)
         map_add' := fun f g => by
           change L (Φ (f + g)) = L (Φ f) + L (Φ g)
           rw [hΦadd]
           exact hLadd _ _ (hΦprop f).1 (hΦprop f).2.1 (hΦU f) (hΦprop g).1 (hΦprop g).2.1 (hΦU g)
         map_smul' := fun c f => by
           change L (Φ (c • f)) = (RingHom.id ℝ) c • L (Φ f)
           rw [hΦsmul, RingHom.id_apply, smul_eq_mul]
           exact hLsmul c _ (hΦprop f).1 (hΦprop f).2.1 (hΦU f) }, fun f => rfl⟩
    have hLcb : MeasureTheory.IsLocallyBoundedCcFunctional Lc := by
      intro K hK
      obtain ⟨i, hi⟩ := hcov _ (hK.image continuous_subtype_val) (Subtype.coe_image_subset _ _)
      refine ⟨(X.massOn (Wx i)).toReal, ?_⟩
      rintro _ ⟨f, ⟨hf1, hfK⟩, rfl⟩
      rw [hLc]
      have h := hLbd (Wx i) (Φ f) (hWx i).1 (subset_closure.trans (hWx i).2.2) (hΦprop f).1
        (hΦprop f).2.1 ((hΦprop f).2.2.trans ((image_mono hfK).trans hi))
        (hΦnorm f 1 zero_le_one hf1)
      exact (ENNReal.ofReal_le_iff_le_toReal (hX _ (hWx i)).ne).1 h
    set μ₀ : Measure U := MeasureTheory.vectorFunctionalEnvelopeMeasure Lc hLcb with hμ₀
    let : μ₀.Regular := MeasureTheory.vectorFunctionalEnvelopeMeasure_regular Lc hLcb
    obtain ⟨Lbar, hLbar1, hLbarext⟩ :=
      MeasureTheory.riesz_representation_l1_extension Lc hLcb
    have hKc : ∀ n, IsCompact (compactCovering U n) := isCompact_compactCovering U
    have hKex : ∀ y : U, ∃ n, y ∈ compactCovering U n := fun y => by
      have hy : y ∈ ⋃ n, compactCovering U n := by rw [iUnion_compactCovering]; exact mem_univ y
      simpa using hy
    obtain ⟨ν, hνm, hνeq⟩ : ∃ ν : U → EuclideanSpace ℝ (Fin k → Fin P), Measurable ν ∧
        ∀ y, ∃ n, y ∈ compactCovering U n ∧ ν y =
          MeasureTheory.compactL1DualField μ₀ (compactCovering U n) (hKc n) Lbar hLbar1 y :=
      ⟨_, Measurable.find (p := fun n y => y ∈ compactCovering U n)
        (fun n => (MeasureTheory.compactL1DualField_stronglyMeasurable μ₀ _ (hKc n)
          Lbar hLbar1).measurable) (fun n => (hKc n).measurableSet) hKex,
        fun y => ⟨_, Nat.find_spec (hKex y), rfl⟩⟩
    have hν1 : ∀ y, ‖ν y‖ ≤ 1 := by
      intro y
      obtain ⟨n, -, hn⟩ := hνeq y
      rw [hn]
      exact MeasureTheory.compactL1DualField_norm_le_one μ₀ _ (hKc n) Lbar hLbar1 y
    have hrep : ∀ f : CompactlySupportedContinuousMap U (EuclideanSpace ℝ (Fin k → Fin P)),
        Lc f = ∫ y, inner ℝ (f y) (ν y) ∂μ₀ := by
      intro f
      rw [← hLbarext f, compactL1DualField_represents_test (μ := μ₀) Lbar hLbar1 f]
      have hae : ∀ᵐ y ∂(μ₀.restrict (tsupport f)),
          MeasureTheory.compactL1DualField μ₀ (tsupport f) f.hasCompactSupport Lbar
            hLbar1 y = ν y := by
        have h1 : ∀ n, ∀ᵐ y ∂(μ₀.restrict (tsupport f)), y ∈ compactCovering U n →
            MeasureTheory.compactL1DualField μ₀ (tsupport f) f.hasCompactSupport Lbar
              hLbar1 y =
            MeasureTheory.compactL1DualField μ₀ (compactCovering U n) (hKc n) Lbar
              hLbar1 y := by
          intro n
          have h := MeasureTheory.compactL1DualField_ae_eq_inter μ₀ (tsupport f)
            f.hasCompactSupport (compactCovering U n) (hKc n) Lbar hLbar1
          rw [inter_comm, ← Measure.restrict_restrict (hKc n).measurableSet] at h
          exact (ae_restrict_iff' (hKc n).measurableSet).1 h
        filter_upwards [ae_all_iff.2 h1] with y hy
        obtain ⟨n, hn, hνn⟩ := hνeq y
        rw [hνn]
        exact hy n hn
      calc ∫ y in tsupport f, inner ℝ (f y)
            (MeasureTheory.compactL1DualField μ₀ (tsupport f) f.hasCompactSupport Lbar
              hLbar1 y) ∂μ₀
          = ∫ y in tsupport f, inner ℝ (f y) (ν y) ∂μ₀ :=
            integral_congr_ae (hae.mono fun y hy => by simp only [hy])
        _ = ∫ y, inner ℝ (f y) (ν y) ∂μ₀ :=
            setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
              rw [image_eq_zero_of_notMem_tsupport hy, inner_zero_left]
    have hfω : ∀ ω : TestFormOn U k, ∃ f : CompactlySupportedContinuousMap U
        (EuclideanSpace ℝ (Fin k → Fin P)), ∀ y, f y = cv ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) y) := by
      intro ω
      have hc : Continuous (fun y : U => cv ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) y)) :=
        cv.continuous.comp (ω.2.1.1.continuous.comp continuous_subtype_val)
      have hpre : IsCompact (Subtype.val ⁻¹' tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) : Set U) := by
        rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 ω.2.2]
        exact ω.2.1.2
      have hcs : HasCompactSupport (fun y : U => cv ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) y)) := by
        refine hpre.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun y hy => ?_)
          ((isClosed_tsupport _).preimage continuous_subtype_val))
        change (y : EuclideanSpace ℝ (Fin P)) ∈ tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k)
        apply subset_tsupport
        intro h0
        apply hy
        simp [h0]
      exact ⟨⟨⟨_, hc⟩, hcs⟩, fun y => rfl⟩
    have hΦω : ∀ (ω : TestFormOn U k) (f : CompactlySupportedContinuousMap U
        (EuclideanSpace ℝ (Fin k → Fin P))), (∀ y, f y = cv ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) y)) →
        Φ f = (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) := by
      intro ω f hf
      funext x
      rw [hΦdef]
      by_cases hx : x ∈ U
      · rw [dite_eq_left hx, hf, hembcv]
      · rw [dite_eq_right hx, map_zero]
        exact (image_eq_zero_of_notMem_tsupport (fun h => hx (ω.2.2 h))).symm
    obtain ⟨v, hvU, hvn⟩ : ∃ v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k,
        (∀ x (hx : x ∈ U) α, v x α = inner ℝ (ν ⟨x, hx⟩) (cv α)) ∧ ∀ x, x ∉ U → v x = 0 :=
      ⟨fun x => if hx : x ∈ U then (innerSL ℝ (ν ⟨x, hx⟩)).comp cv else 0,
        fun x hx α => by simp [hx], fun x hx => by simp [hx]⟩
    have hvb : ∀ x α, |v x α| ≤ euclideanCovectorNorm α := by
      intro x α
      by_cases hx : x ∈ U
      · rw [hvU x hx]
        calc |inner ℝ (ν ⟨x, hx⟩) (cv α)| ≤ ‖ν ⟨x, hx⟩‖ * ‖cv α‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * ‖cv α‖ := mul_le_mul_of_nonneg_right (hν1 _) (norm_nonneg _)
          _ = euclideanCovectorNorm α := by rw [one_mul, hcvn]
      · rw [hvn x hx, _root_.zero_apply, abs_zero]
        exact euclideanCovectorNorm_nonneg α
    have hme : MeasurableEmbedding (Subtype.val : U → EuclideanSpace ℝ (Fin P)) :=
      MeasurableEmbedding.subtype_coe hU.measurableSet
    have hrepX : IsMeasureRepresentation X (μ₀.map Subtype.val) v := by
      intro ω
      obtain ⟨f, hf⟩ := hfω ω
      have hcomp : (fun x => v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) ∘ Subtype.val =
          fun y => inner ℝ (f y) (ν y) := by
        funext y
        simp only [Function.comp_apply]
        rw [hvU y y.2, hf, real_inner_comm]
      have hfint : Integrable (fun y => inner ℝ (f y) (ν y)) μ₀ := by
        refine Integrable.mono' (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).norm
          (f.continuous.aestronglyMeasurable.inner hνm.aestronglyMeasurable)
          (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs]
        calc |inner ℝ (f y) (ν y)| ≤ ‖f y‖ * ‖ν y‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖f y‖ * 1 := mul_le_mul_of_nonneg_left (hν1 y) (norm_nonneg _)
          _ = ‖f y‖ := mul_one _
      refine ⟨?_, ?_⟩
      · rw [hme.integrable_map_iff, hcomp]
        exact hfint
      · rw [hme.integral_map]
        calc X ω = Lc f := by rw [hLc, hΦω ω f hf, hLX]
          _ = ∫ y, inner ℝ (f y) (ν y) ∂μ₀ := hrep f
          _ = ∫ y, v (y : EuclideanSpace ℝ (Fin P)) ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) y) ∂μ₀ :=
            (congrArg (fun g => ∫ y, g y ∂μ₀) hcomp).symm
    have hfin : ∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → μ₀.map Subtype.val K < ∞ := by
      intro K hK hKU
      rw [hme.map_apply]
      have hpre : IsCompact (Subtype.val ⁻¹' K : Set U) := by
        rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hKU]
        exact hK
      exact hpre.measure_lt_top
    have hmass : IsMassMeasure X (μ₀.map Subtype.val) := by
      refine ⟨?_, fun W hW => le_antisymm ?_ ?_⟩
      · rw [hme.map_apply]
        have : (Subtype.val ⁻¹' Uᶜ : Set U) = ∅ := by
          ext y
          simp
        rw [this, measure_empty]
      · rw [hme.map_apply]
        have hWo : IsOpen (Subtype.val ⁻¹' W : Set U) := hW.1.preimage continuous_subtype_val
        rw [hWo.measure_eq_iSup_isCompact μ₀]
        refine iSup_le fun K => iSup_le fun hKW => iSup_le fun hK => ?_
        obtain ⟨g, hg1, hgc, hgW, hg01⟩ :=
          exists_continuousMap_one_of_isCompact_subset_isOpen hK hWo hKW
        let gN : CompactlySupportedContinuousMap U ℝ≥0 :=
          { toFun := fun y => Real.toNNReal (g y)
            continuous_toFun := continuous_real_toNNReal.comp g.continuous
            hasCompactSupport' := HasCompactSupport.comp_left (g := Real.toNNReal) hgc
              Real.toNNReal_zero }
        have hgN : ∀ y, (gN y : ℝ) = g y := fun y => Real.coe_toNNReal _ (hg01 y).1
        have hgi : Integrable (fun y => (gN y : ℝ)) μ₀ :=
          (NNReal.continuous_coe.comp gN.continuous).integrable_of_hasCompactSupport
            (gN.hasCompactSupport.comp_left NNReal.coe_zero)
        have h1 : μ₀ K ≤ ENNReal.ofReal (∫ y, (gN y : ℝ) ∂μ₀) := by
          rw [ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall fun y => NNReal.coe_nonneg _),
            ← lintegral_indicator_one hK.measurableSet]
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ K
          · rw [Set.indicator_of_mem hy, hgN, hg1 hy]
            simp
          · rw [Set.indicator_of_notMem hy]
            exact zero_le
        have h2 : sSup (Lc '' {f | ∀ y, ‖f y‖ ≤ (gN y : ℝ)}) ≤ (X.massOn W).toReal := by
          refine csSup_le ⟨0, 0, fun y => by simp, map_zero Lc⟩ ?_
          rintro _ ⟨f, hf, rfl⟩
          rw [hLc]
          have htsf : tsupport f ⊆ tsupport g := by
            refine closure_mono fun y hy => ?_
            intro hg0
            apply hy
            have := hf y
            rw [hgN, hg0] at this
            exact norm_le_zero_iff.1 this
          have h := hLbd W (Φ f) hW.1 (subset_closure.trans hW.2.2) (hΦprop f).1 (hΦprop f).2.1
            ((hΦprop f).2.2.trans (by rintro _ ⟨y, hy, rfl⟩; exact hgW (htsf hy)))
            (hΦnorm f 1 zero_le_one fun y => (hf y).trans (by rw [hgN]; exact (hg01 y).2))
          exact (ENNReal.ofReal_le_iff_le_toReal (hX W hW).ne).1 h
        calc μ₀ K ≤ ENNReal.ofReal (∫ y, (gN y : ℝ) ∂μ₀) := h1
          _ = ENNReal.ofReal (sSup (Lc '' {f | ∀ y, ‖f y‖ ≤ (gN y : ℝ)})) := by
            rw [MeasureTheory.riesz_representation_positive_envelope Lc hLcb gN]
          _ ≤ ENNReal.ofReal (X.massOn W).toReal := ENNReal.ofReal_le_ofReal h2
          _ = X.massOn W := ENNReal.ofReal_toReal (hX W hW).ne
      · apply sSup_le
        rintro r ⟨ω, ⟨hωW, hω1⟩, rfl⟩
        dsimp only
        rw [(hrepX ω).2]
        have hpt : ∀ x, ‖v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)‖ₑ ≤ W.indicator 1 x := by
          intro x
          by_cases hx : x ∈ W
          · rw [indicator_of_mem hx, Pi.one_apply, ← ofReal_norm, Real.norm_eq_abs]
            exact ENNReal.ofReal_le_one.2 ((hvb x _).trans (hω1 x))
          · have h0 : (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0 :=
              image_eq_zero_of_notMem_tsupport (fun h => hx (hωW h))
            simp [h0]
        calc ENNReal.ofReal (∫ x, v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ₀.map Subtype.val)
            ≤ ‖∫ x, v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ₀.map Subtype.val‖ₑ := by
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (le_abs_self _)
          _ ≤ ∫⁻ x, ‖v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)‖ₑ ∂μ₀.map Subtype.val :=
              enorm_integral_le_lintegral_enorm _
          _ ≤ ∫⁻ x, W.indicator 1 x ∂μ₀.map Subtype.val := lintegral_mono hpt
          _ = μ₀.map Subtype.val W := lintegral_indicator_one hW.1.measurableSet
    exact ⟨μ₀.map Subtype.val, v, hmass, hrepX, hfin, hvb⟩
  refine ⟨R0, R1, fun P k U hU X hX => ?_⟩
  obtain ⟨μ, v, hmass, hrep, hfin, hv⟩ := core P k U hU X hX
  refine ⟨μ, hmass, fun A hA => ?_, fun A S hres W hW hWU => ?_⟩
  · obtain ⟨S, hS⟩ := restrCur μ v (fun ω => (hrep ω).1) hfin hv A
    exact ⟨S, hA, μ, v, hrep, hS⟩
  · obtain ⟨hA, μ', v', hrep', hS⟩ := hres
    have hS2 : ∀ ω : TestFormOn U k,
        S ω = ∫ x in A, v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ :=
      fun ω => (hS ω).trans (setInt hU hrep' hrep hA ω)
    exact massEq hU hmass hrep hfin hv hA S hS2 hW hWU

theorem massOn_lt_top_of_isMeasureRepresentation :
    ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U →
      ∀ (X : CurrentOn U k) (μ : Measure (EuclideanSpace ℝ (Fin P)))
        (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k),
        IsMeasureRepresentation X μ v → ∀ W, IsCompactlyContainedOpen W U → X.massOn W < ∞ :=
  restriction_theory.1

theorem CurrentOn.IsRestriction.unique :
    ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U →
      ∀ (X : CurrentOn U k) (A : Set (EuclideanSpace ℝ (Fin P))) (S₁ S₂ : CurrentOn U k),
        IsRestriction X A S₁ → IsRestriction X A S₂ → S₁ = S₂ :=
  restriction_theory.2.1

theorem exists_isMassMeasure_and_isRestriction :
    ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ X : CurrentOn U k,
      (∀ W, IsCompactlyContainedOpen W U → X.massOn W < ∞) →
      ∃ μ : Measure (EuclideanSpace ℝ (Fin P)), IsMassMeasure X μ ∧
        (∀ A : Set (EuclideanSpace ℝ (Fin P)), MeasurableSet A →
          ∃ S : CurrentOn U k, IsRestriction X A S) ∧
        ∀ (A : Set (EuclideanSpace ℝ (Fin P))) (S : CurrentOn U k),
          IsRestriction X A S → ∀ W : Set (EuclideanSpace ℝ (Fin P)), IsOpen W → W ⊆ U →
            S.massOn W = μ (W ∩ A) :=
  restriction_theory.2.2

theorem exists_local_finite_mass_extension : (∀ (P m : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ T : CurrentOn U (m + 1),
      (∀ W, IsCompactlyContainedOpen W U → T.massOn W < ∞ ∧ T.boundary.massOn W < ∞) →
      ∀ (f : EuclideanSpace ℝ (Fin P) → ℝ) (L : ℝ≥0), LipschitzOnWith L f U →
      ∃ S : ℝ → CurrentOn U m,
        (∀ t, IsSlice T f t (S t)) ∧
        (∀ t, (S t).support ⊆ T.support ∩ {x | f x = t}) ∧
        (IsIntegerMultiplicity T → ∀ᵐ t ∂(volume : Measure ℝ), IsIntegerMultiplicity (S t)) ∧
        ∀ W, IsOpen W → W ⊆ U →
        ∀ LW : ℝ≥0, (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin P))), x ∈ W → ‖fderiv ℝ f x‖₊ ≤ LW) →
        ∀ a b : ℝ, a < b →
          ∀ R : CurrentOn U (m + 1), IsRestriction T {x | x ∈ U ∧ a < f x ∧ f x < b} R →
            ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ t ∈ Ioo a b, (S t).massOn W ≤ g t) ∧
              ∫⁻ t in Ioo a b, g t ≤ (LW : ℝ≥0∞) * R.massOn W) →
    ∀ (P m : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ T : CurrentOn U (m + 1), IsIntegerMultiplicity T → (∀ W, IsCompactlyContainedOpen W U → T.boundary.massOn W < ∞) → ∀ x₀ ∈ U, ∃ r : ℝ, 0 < r ∧ ball x₀ r ⊆ U ∧ ∃ X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1), IsIntegerMultiplicity X ∧ X.mass < ∞ ∧ X.boundary.mass < ∞ ∧ ∀ η : TestFormOn U (m + 1), tsupport (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) ⊆ ball x₀ r → X (testFormInclusion (subset_univ U) (m + 1) η) = T η := by
  intro hSlice P m U hU T hTIM hbd x₀ hx₀
  obtain ⟨M, θ, ξ, hTr, hθN, hT⟩ := hTIM
  have hRep : IsMeasureRepresentation T ((μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin P))).restrict M)
      (fun x => θ x • ξ x) := by
    intro ω
    have hcont : Continuous (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) :=
      ω.property.1.1.continuous
    have hint := (integrableOn_rectifiableCurrentIntegral P (m + 1) U M θ ξ hTr).2
      (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) hcont ω.property.1.2 ω.property.2
    refine ⟨?_, ?_⟩
    · change Integrable (fun x => (θ x • ξ x) ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) x)) _
      simp only [smul_apply, smul_eq_mul]
      exact hint
    · rw [hT ω]
      simp only [rectifiableCurrentIntegral, smul_apply, smul_eq_mul]
  have hRT := restriction_theory
  have hTloc : ∀ W, IsCompactlyContainedOpen W U → T.massOn W < ∞ := fun W hW =>
    hRT.1 P (m + 1) U hU T _ _ hRep W hW
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  set r₀ : ℝ := ε / 3 with hr₀
  have hr₀pos : 0 < r₀ := by positivity
  have hcl2 : closedBall x₀ (2 * r₀) ⊆ U :=
    (closedBall_subset_ball (by linarith)).trans hεU
  have hWU : ball x₀ (2 * r₀) ⊆ U := ball_subset_closedBall.trans hcl2
  have h2r₀ : (2 * r₀) ≠ 0 := by positivity
  have hWcc : IsCompactlyContainedOpen (ball x₀ (2 * r₀)) U := by
    refine ⟨isOpen_ball, ?_, ?_⟩
    · rw [closure_ball x₀ h2r₀]; exact isCompact_closedBall _ _
    · rw [closure_ball x₀ h2r₀]; exact hcl2
  have hfLip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin P) => dist x x₀) := LipschitzWith.dist_left x₀
  have hfmeas : Measurable (fun x : EuclideanSpace ℝ (Fin P) => dist x x₀) := hfLip.continuous.measurable
  obtain ⟨S, hS, -, -, hmass⟩ := hSlice P m U hU T (fun W hW => ⟨hTloc W hW, hbd W hW⟩)
    (fun x : EuclideanSpace ℝ (Fin P) => dist x x₀) 1 hfLip.lipschitzOnWith
  obtain ⟨μT, hμT, hexT, hformT⟩ := hRT.2.2 P (m + 1) U hU T hTloc
  have hA'meas : MeasurableSet
      {x | x ∈ U ∧ r₀ / 2 < (fun x : EuclideanSpace ℝ (Fin P) => dist x x₀) x ∧
        (fun x : EuclideanSpace ℝ (Fin P) => dist x x₀) x < r₀} :=
    hU.measurableSet.inter
      ((measurableSet_lt measurable_const hfmeas).inter (measurableSet_lt hfmeas measurable_const))
  obtain ⟨R, hR⟩ := hexT _ hA'meas
  have hRW : R.massOn (ball x₀ (2 * r₀)) < ∞ := by
    rw [hformT _ R hR _ isOpen_ball hWU]
    calc μT (ball x₀ (2 * r₀) ∩ _) ≤ μT (ball x₀ (2 * r₀)) := measure_mono inter_subset_left
      _ = T.massOn (ball x₀ (2 * r₀)) := hμT.2 _ hWcc
      _ < ∞ := hTloc _ hWcc
  have hder : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin P))), x ∈ ball x₀ (2 * r₀) →
      ‖fderiv ℝ (fun x : EuclideanSpace ℝ (Fin P) => dist x x₀) x‖₊ ≤ (1 : ℝ≥0) := by
    refine Filter.Eventually.of_forall (fun x _ => ?_)
    have h := norm_fderiv_le_of_lipschitz ℝ hfLip (x₀ := x)
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    simpa using h
  obtain ⟨g, -, hgS, hgint⟩ := hmass _ isOpen_ball hWU 1 hder (r₀ / 2) r₀ (by linarith) R hR
  have hgfin : ∫⁻ t in Ioo (r₀ / 2) r₀, g t < ∞ := by
    refine lt_of_le_of_lt hgint ?_
    simpa using hRW
  obtain ⟨r, hrI, hgr⟩ : ∃ r ∈ Ioo (r₀ / 2) r₀, g r < ∞ := by
    by_contra hcon
    push Not at hcon
    have hinf : ∫⁻ t in Ioo (r₀ / 2) r₀, g t = ∞ := by
      rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => ∞)
        (fun t ht => top_le_iff.mp (hcon t ht))]
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      exact ENNReal.top_mul (by
        rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith)
    rw [hinf] at hgfin
    exact lt_irrefl _ hgfin
  have hSr : (S r).massOn (ball x₀ (2 * r₀)) < ∞ := lt_of_le_of_lt (hgS r hrI) hgr
  have hr : 0 < r := by linarith [hrI.1]
  have hclr : closedBall x₀ r ⊆ U :=
    (closedBall_subset_closedBall (by linarith [hrI.2])).trans hcl2
  obtain ⟨A₁, B₁, hA₁, hB₁, hSlice_r⟩ := hS r
  obtain ⟨μB, hμB, -, hformB⟩ := hRT.2.2 P m U hU T.boundary hbd
  have hB₁W : B₁.massOn (ball x₀ (2 * r₀)) < ∞ := by
    rw [hformB _ B₁ hB₁ _ isOpen_ball hWU]
    calc μB (ball x₀ (2 * r₀) ∩ _) ≤ μB (ball x₀ (2 * r₀)) := measure_mono inter_subset_left
      _ = T.boundary.massOn (ball x₀ (2 * r₀)) := hμB.2 _ hWcc
      _ < ∞ := hbd _ hWcc
  have hIr : IntegrableOn θ (M ∩ closedBall x₀ r) (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin P))) :=
    hTr.integrableOn _ (isCompact_closedBall x₀ r) hclr
  have hsub : ∀ K : Set (EuclideanSpace ℝ (Fin P)), M ∩ ball x₀ r ∩ K ⊆ M ∩ closedBall x₀ r :=
    fun K x hx => ⟨hx.1.1, ball_subset_closedBall hx.1.2⟩
  have hTrB : IsRectifiableTriple (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1) (M ∩ ball x₀ r) θ ξ :=
    IsRectifiableTriple.inter_open P (m + 1) U univ (ball x₀ r) M θ ξ hTr isOpen_ball
      (subset_univ _) (fun K _ _ => hIr.mono_set (hsub K))
  obtain ⟨X, hX⟩ := exists_current_eq_rectifiableCurrentIntegral P (m + 1) univ (M ∩ ball x₀ r) θ ξ hTrB
  have hXIM : IsIntegerMultiplicity X := ⟨M ∩ ball x₀ r, θ, ξ, hTrB, fun x hx => hθN x hx.1, hX⟩
  have hXmass : X.mass < ∞ := by
    have hmf := mass_rectifiableCurrentIntegral P (m + 1) univ isOpen_univ X (M ∩ ball x₀ r) θ ξ
      hTrB hX univ isOpen_univ
    unfold CurrentOn.mass
    rw [hmf]
    calc ∫⁻ x in M ∩ ball x₀ r ∩ univ, ENNReal.ofReal (θ x) ∂(μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin P)))
        ≤ ∫⁻ x in M ∩ closedBall x₀ r, ENNReal.ofReal (θ x) ∂(μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin P))) :=
          lintegral_mono_set (hsub univ)
      _ < ∞ := hIr.lintegral_lt_top
  have hAmeas : MeasurableSet {x | x ∈ U ∧ (fun x : EuclideanSpace ℝ (Fin P) => dist x x₀) x < r} :=
    hU.measurableSet.inter (measurableSet_lt hfmeas measurable_const)
  have hS₂res : IsRestriction T {x | x ∈ U ∧ (fun x : EuclideanSpace ℝ (Fin P) => dist x x₀) x < r}
      (X.restrictDomain (subset_univ U)) := by
    refine ⟨hAmeas, _, _, hRep, fun ω => ?_⟩
    rw [CurrentOn.restrictDomain_apply, hX, testFormInclusion_coe, rectifiableCurrentIntegral,
      Measure.restrict_restrict hAmeas]
    have hset : {x | x ∈ U ∧ (fun x : EuclideanSpace ℝ (Fin P) => dist x x₀) x < r} ∩ M = M ∩ ball x₀ r := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_ball]
      constructor
      · rintro ⟨⟨-, h⟩, hM⟩; exact ⟨hM, h⟩
      · rintro ⟨hM, h⟩; exact ⟨⟨hTr.subset hM, h⟩, hM⟩
    rw [hset]
    simp only [smul_apply, smul_eq_mul]
  have hA₁eq : A₁ = X.restrictDomain (subset_univ U) :=
    hRT.2.1 P (m + 1) U hU T _ A₁ _ hA₁ hS₂res
  have hsd : (μHE[m + 1] : Measure (EuclideanSpace ℝ (Fin P))) (symmDiff M (M ∩ ball x₀ r) ∩ ball x₀ r) = 0 := by
    have : symmDiff M (M ∩ ball x₀ r) ∩ ball x₀ r = ∅ := by
      ext x
      simp only [Set.mem_symmDiff, mem_inter_iff, mem_empty_iff_false, iff_false]
      tauto
    rw [this, measure_empty]
  have hagree : ∀ η : TestFormOn U (m + 1),
      tsupport (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) ⊆ ball x₀ r →
        X (testFormInclusion (subset_univ U) (m + 1) η) = T η := by
    intro η hη
    rw [hX, testFormInclusion_coe, hT η]
    exact (rectifiableCurrentIntegral_congr_on_open P (m + 1) M (M ∩ ball x₀ r) θ θ ξ ξ (ball x₀ r)
      isOpen_ball hsd (Filter.Eventually.of_forall (fun _ => ⟨rfl, rfl⟩)) _ hη).symm
  have hcut := boundary_mass_le_massOn_of_eq_on_open P m univ U (ball x₀ (2 * r₀))
    (ball x₀ r) X A₁ isOpen_ball hWU
    (by rw [closure_ball x₀ hr.ne']; exact isCompact_closedBall _ _)
    (by rw [closure_ball x₀ hr.ne']; exact closedBall_subset_ball (by linarith [hrI.2]))
    (fun η η' hηη' => by
      rw [hA₁eq, CurrentOn.restrictDomain_apply, hX, hX, testFormInclusion_coe,
        rectifiableCurrentIntegral, rectifiableCurrentIntegral]
      refine setIntegral_congr_fun₀ hTrB.nullMeasurableSet (fun x hx => ?_)
      simp only [hηη' x hx.2])
  have hbdA : A₁.boundary.massOn (ball x₀ (2 * r₀)) < ∞ := by
    have hle : A₁.boundary.massOn (ball x₀ (2 * r₀)) ≤
        (S r).massOn (ball x₀ (2 * r₀)) + B₁.massOn (ball x₀ (2 * r₀)) := by
      apply sSup_le
      rintro _ ⟨ψ, hψ, rfl⟩
      change ENNReal.ofReal (A₁.boundary ψ) ≤ _
      have h1 : A₁.boundary ψ = S r ψ + B₁ ψ := by rw [hSlice_r ψ]; ring
      rw [h1]
      calc ENNReal.ofReal (S r ψ + B₁ ψ) ≤ ENNReal.ofReal (S r ψ) + ENNReal.ofReal (B₁ ψ) :=
            ENNReal.ofReal_add_le
        _ ≤ (S r).massOn (ball x₀ (2 * r₀)) + B₁.massOn (ball x₀ (2 * r₀)) :=
            add_le_add ((S r).le_massOn hψ) (B₁.le_massOn hψ)
    exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hSr, hB₁W⟩)
  have hXb : X.boundary.mass < ∞ := lt_of_le_of_lt hcut hbdA
  exact ⟨r, hr, ball_subset_closedBall.trans hclr, X, hXIM, hXmass, hXb, hagree⟩

end

end DifferentialGeometry.Analysis.GeometricMeasure.Currents
