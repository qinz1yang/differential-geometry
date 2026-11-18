/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.WeakLimitPositiveDensity
public import DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.Integrality
public import DifferentialGeometry.Analysis.GeometricMeasure.Slicing.MassBound
@[expose] public section
namespace DifferentialGeometry.Analysis.GeometricMeasure.Integrality
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal _root_.Topology
open DifferentialGeometry.Analysis.GeometricMeasure.Currents
open CurrentOn
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
private theorem integrableOn_indicator_iff_null {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {s t : Set α} {f : α → E}
    (hs : NullMeasurableSet s μ) :
    IntegrableOn (s.indicator f) t μ ↔ IntegrableOn f (s ∩ t) μ := by
  have h_ind : s.indicator f =ᵐ[μ.restrict t] (toMeasurable μ s).indicator f :=
    (indicator_ae_eq_of_ae_eq_set hs.toMeasurable_ae_eq).symm.filter_mono (ae_mono Measure.restrict_le_self)
  rw [integrableOn_congr_fun_ae h_ind, integrableOn_indicator_iff (measurableSet_toMeasurable μ s)]
  exact integrableOn_congr_set_ae (hs.toMeasurable_ae_eq.inter .rfl)

private theorem integrable_indicator_iff_null {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {s : Set α} {f : α → E}
    (hs : NullMeasurableSet s μ) :
    Integrable (s.indicator f) μ ↔ IntegrableOn f s μ := by
  constructor
  · intro h
    have h' : Integrable ((toMeasurable μ s).indicator f) μ :=
      h.congr (indicator_ae_eq_of_ae_eq_set hs.toMeasurable_ae_eq).symm
    exact ((integrable_indicator_iff (measurableSet_toMeasurable μ s)).1 h').congr_set_ae
      hs.toMeasurable_ae_eq.symm
  · intro h
    exact h.integrable_indicator₀ hs

private theorem covector_expansion : ∀ (P k : ℕ) (α : Covector (EuclideanSpace ℝ (Fin P)) k), α = ∑ β : IncreasingMultiIndex k P, euclideanCovectorCoordinate α β • wedgeCovectors k (fun j => EuclideanSpace.proj (β j)) := by
  intro P k α
  classical
  set e : (Fin k → Fin P) → Fin k → EuclideanSpace ℝ (Fin P) := fun v j => EuclideanSpace.single (v j) 1
  set R : Covector (EuclideanSpace ℝ (Fin P)) k := ∑ β : IncreasingMultiIndex k P,
    euclideanCovectorCoordinate α β • wedgeCovectors k (fun j => EuclideanSpace.proj (β j)) with hR
  have hK : ∀ β γ : IncreasingMultiIndex k P,
      wedgeCovectors k (fun j => EuclideanSpace.proj (β j)) (e γ) = if β = γ then 1 else 0 := by
    intro β γ
    rw [wedgeCovectors_apply_det]
    split_ifs with hβγ
    · subst hβγ
      convert Matrix.det_one (n := Fin k) (R := ℝ)
      ext i j
      simp [e, Matrix.one_apply, PiLp.single_apply, β.injective.eq_iff]
    · obtain ⟨j₀, hj₀⟩ : ∃ j₀, ∀ i, γ j₀ ≠ β i := by
        by_contra! h
        apply hβγ
        symm
        rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
        have hsub : Set.range γ ⊆ Set.range β := by
          rintro _ ⟨j, rfl⟩
          obtain ⟨i, hi⟩ := h j
          exact ⟨i, hi.symm⟩
        refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.finite_range β)
        rw [Set.ncard_range_of_injective β.injective, Set.ncard_range_of_injective γ.injective]
      exact Matrix.det_eq_zero_of_column_eq_zero j₀ fun i => by
        simp [e, PiLp.single_apply, (hj₀ i).symm]
  have h1 : ∀ γ : IncreasingMultiIndex k P, R (e γ) = α (e γ) := by
    intro γ
    rw [hR, ContinuousAlternatingMap.sum_apply]
    simp only [ContinuousAlternatingMap.smul_apply, hK, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  have h2 : ∀ v : Fin k → Fin P, Function.Injective v → R (e v) = α (e v) := by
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

private theorem integrableOn_apply : ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (μ : Measure (EuclideanSpace ℝ (Fin P))) (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k), (∀ ω : TestFormOn U k, Integrable (fun x => v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) μ) → ∀ L : Set (EuclideanSpace ℝ (Fin P)), IsCompact L → L ⊆ U → ∀ c : Covector (EuclideanSpace ℝ (Fin P)) k, IntegrableOn (fun x => v x c) L μ := by
  intro P k U hU μ v hv L hL hLU c
  obtain ⟨δ, hδ, hδU⟩ := hL.exists_cthickening_subset_open hU hLU
  obtain ⟨χ, hχ, -, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (isOpen_thickening (δ := δ) (E := L)) hL.isClosed (self_subset_thickening hδ L)
  have hχt : tsupport χ ⊆ cthickening δ L := by
    rw [tsupport, hχs]
    exact closure_thickening_subset_cthickening δ L
  let ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k := fun x => χ x • c
  have hωt : tsupport ω ⊆ tsupport χ := tsupport_smul_subset_left χ fun _ => c
  have hω : ω ∈ TestFormOn U k := by
    refine ⟨⟨hχ.smul contDiff_const, ?_⟩, hωt.trans (hχt.trans hδU)⟩
    exact hL.cthickening.of_isClosed_subset (isClosed_tsupport _) (hωt.trans hχt)
  have h4 : Integrable (fun x => χ x * v x c) μ := by
    simpa [ω, map_smul, smul_eq_mul] using hv ⟨ω, hω⟩
  refine (h4.integrableOn (s := L)).congr_fun (fun x hx => ?_) hL.isClosed.measurableSet
  simp [(hχ1 x).1 hx]

private theorem representation_unique :
    ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin P)))
      (v₁ v₂ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k),
      (∀ ω : TestFormOn U k,
        Integrable (fun x => v₁ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) μ₁) →
      (∀ ω : TestFormOn U k,
        Integrable (fun x => v₂ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) μ₂) →
      ∀ W : Set (EuclideanSpace ℝ (Fin P)), IsOpen W →
      (∀ ω : TestFormOn U k, tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ W →
        ∫ x, v₁ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ₁ =
          ∫ x, v₂ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ₂) →
      ∀ A : Set (EuclideanSpace ℝ (Fin P)), MeasurableSet A → ∀ ω : TestFormOn U k,
        tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ W →
        ∫ x in A, v₁ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ₁ =
          ∫ x in A, v₂ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ₂ := by
  intro P k U hU μ₁ μ₂ v₁ v₂ hint₁ hint₂ W hW heq A hA ω hωW
  have hωs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) :=
    ω.property.1.1
  have hωc : HasCompactSupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) := ω.property.1.2
  obtain ⟨O, hO, hωO, hOUW, hOc⟩ := exists_open_between_and_isCompact_closure hωc.isCompact
    (hU.inter hW) (subset_inter ω.property.2 hωW)
  have hOU : closure O ⊆ U := hOUW.trans inter_subset_left
  have hOW : closure O ⊆ W := hOUW.trans inter_subset_right
  have hOm : MeasurableSet (closure O) := isClosed_closure.measurableSet
  have hωz : ∀ x, x ∉ O → (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0 :=
    fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hωO h)
  let dx : IncreasingMultiIndex k P → Covector (EuclideanSpace ℝ (Fin P)) k :=
    fun β => wedgeCovectors k fun j => EuclideanSpace.proj (β j)
  let g : (EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k) → IncreasingMultiIndex k P → EuclideanSpace ℝ (Fin P) → ℝ :=
    fun v β => (closure O).indicator fun x => v x (dx β)
  have hg : ∀ (μ : Measure (EuclideanSpace ℝ (Fin P))) (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k),
      (∀ ω : TestFormOn U k,
        Integrable (fun x => v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) μ) →
      ∀ β, Integrable (g v β) μ := fun μ v hv β =>
    (integrableOn_apply P k U hU μ v hv (closure O) hOc hOU
      (dx β)).integrable_indicator hOm
  have hsmooth : ∀ β, ∀ φ : EuclideanSpace ℝ (Fin P) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ O →
      ∫ x, φ x * g v₁ β x ∂μ₁ = ∫ x, φ x * g v₂ β x ∂μ₂ := by
    intro β φ hφ hφc hφO
    have hφs : tsupport (fun x => φ x • dx β) ⊆ closure O :=
      (tsupport_smul_subset_left φ fun _ => dx β).trans (hφO.trans subset_closure)
    let η : TestFormOn U k := ⟨fun x => φ x • dx β,
      ⟨⟨hφ.smul contDiff_const, hφc.smul_right⟩, hφs.trans hOU⟩⟩
    have hη : ∀ (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k) (x : EuclideanSpace ℝ (Fin P)),
        v x ((η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) = φ x * g v β x := by
      intro v x
      change v x (φ x • dx β) = φ x * (closure O).indicator (fun x => v x (dx β)) x
      rw [map_smul, smul_eq_mul]
      by_cases hx : x ∈ closure O
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx,
          image_eq_zero_of_notMem_tsupport fun h => hx (subset_closure (hφO h)), zero_mul,
          mul_zero]
    simp_rw [← hη]
    exact heq η (hφs.trans hOW)
  have hbdd : ∀ β, ∀ h : EuclideanSpace ℝ (Fin P) → ℝ, Measurable h → (∃ C : ℝ, ∀ x, |h x| ≤ C) →
      (∀ x, x ∉ O → h x = 0) → ∫ x, h x * g v₁ β x ∂μ₁ = ∫ x, h x * g v₂ β x ∂μ₂ :=
    fun β => integral_mul_eq_of_continuous_compactSupport_eq P μ₁ μ₂ _ _ (hg μ₁ v₁ hint₁ β)
      (hg μ₂ v₂ hint₂ β) O hO
      (integral_mul_eq_of_smooth_compactSupport_eq P μ₁ μ₂ _ _ (hg μ₁ v₁ hint₁ β)
        (hg μ₂ v₂ hint₂ β) O hO (hsmooth β))
  let a : IncreasingMultiIndex k P → EuclideanSpace ℝ (Fin P) → ℝ := fun β =>
    A.indicator fun x => euclideanCovectorCoordinate ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) β
  have hac : ∀ β, Continuous fun x =>
      euclideanCovectorCoordinate ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) β := fun β =>
    hωs.continuous.eval_const _
  have ham : ∀ β, Measurable (a β) := fun β => (hac β).measurable.indicator hA
  have hab : ∀ β, ∃ C : ℝ, ∀ x, ‖a β x‖ ≤ C := by
    intro β
    obtain ⟨C, hC⟩ := (hac β).bounded_above_of_compact_support
      (hωc.comp_left (g := fun α => euclideanCovectorCoordinate α β) rfl)
    exact ⟨C, fun x => (norm_indicator_le_norm_self _ x).trans (hC x)⟩
  have ha0 : ∀ β x, x ∉ O → a β x = 0 := by
    intro β x hx
    simp [a, euclideanCovectorCoordinate, hωz x hx]
  have hpt : ∀ (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k) (x : EuclideanSpace ℝ (Fin P)),
      A.indicator (fun x => v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) x =
        ∑ β, a β x * g v β x := by
    intro v x
    by_cases hxO : x ∈ closure O
    · by_cases hxA : x ∈ A
      · simp only [a, g, indicator_of_mem hxA, indicator_of_mem hxO]
        conv_lhs => rw [covector_expansion P k
          ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)]
        simp only [map_sum, map_smul, smul_eq_mul, dx]
      · simp [a, indicator_of_notMem hxA]
    · simp [g, hxO, hωz x fun h => hxO (subset_closure h)]
  have hsum : ∀ (μ : Measure (EuclideanSpace ℝ (Fin P))) (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k),
      (∀ ω : TestFormOn U k,
        Integrable (fun x => v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) μ) →
      ∫ x in A, v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ =
        ∑ β, ∫ x, a β x * g v β x ∂μ := by
    intro μ v hv
    rw [← integral_indicator hA]
    calc ∫ x, A.indicator (fun x => v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) x ∂μ
        = ∫ x, ∑ β, a β x * g v β x ∂μ := integral_congr_ae (Eventually.of_forall (hpt v))
      _ = ∑ β, ∫ x, a β x * g v β x ∂μ := integral_finsetSum _ fun β _ => by
          obtain ⟨C, hC⟩ := hab β
          exact (hg μ v hv β).bdd_mul (ham β).aestronglyMeasurable (Eventually.of_forall hC)
  rw [hsum μ₁ v₁ hint₁, hsum μ₂ v₂ hint₂]
  refine Finset.sum_congr rfl fun β _ => hbdd β (a β) (ham β) ?_ (ha0 β)
  obtain ⟨C, hC⟩ := hab β
  exact ⟨C, fun x => (Real.norm_eq_abs (a β x)).symm.le.trans (hC x)⟩

theorem weighted_tangent_locality :
    ∀ (P n : ℕ) (M M' : Set (EuclideanSpace ℝ (Fin P))) (θ θ' : EuclideanSpace ℝ (Fin P) → ℝ) (x : EuclideanSpace ℝ (Fin P)),
      NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) →
      NullMeasurableSet M' (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) → θ x = θ' x →
      (∃ ρ : ℝ, 0 < ρ ∧ IntegrableOn θ (M ∩ closedBall x ρ) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) ∧
        IntegrableOn θ' (M' ∩ closedBall x ρ) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) →
      (∀ R : ℝ, 0 < R → Tendsto (fun r : ℝ => ENNReal.ofReal ((r ^ n)⁻¹) *
        ∫⁻ z in closedBall x (R * r), ‖M.indicator θ z - M'.indicator θ' z‖ₑ
          ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) (𝓝[>] 0) (𝓝 0)) →
      ∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin P)), HasWeightedApproximateTangentSpaceAt n M θ x Q ↔
        HasWeightedApproximateTangentSpaceAt n M' θ' x Q := by
  intro P n M M' θ θ' x hM hM' hθx ⟨ρ, hρ, hθρ, hθ'ρ⟩ hlim Q
  have hcov : ∀ r : ℝ, 0 < r → ∀ (S : Set (EuclideanSpace ℝ (Fin P))) (g : EuclideanSpace ℝ (Fin P) → ℝ),
      ∫ y in blowUp x r '' S, g y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) =
        (r ^ n)⁻¹ * ∫ z in S, g (blowUp x r z) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := by
    intro r hr S g
    let e : EuclideanSpace ℝ (Fin P) ≃ₜ EuclideanSpace ℝ (Fin P) :=
      (Homeomorph.addRight (-x)).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
    have he : (e : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)) = blowUp x r := by
      funext z
      simp [e, blowUp, sub_eq_add_neg]
    have hemb : MeasurableEmbedding (blowUp x r) := he ▸ e.measurableEmbedding
    have hmp : MeasurePreserving (blowUp x r)
        (ENNReal.ofReal ((r ^ n)⁻¹) • (μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) μHE[n] := by
      refine ⟨hemb.measurable, ?_⟩
      ext B hB
      rw [Measure.map_apply hemb.measurable hB, Measure.smul_apply]
      have hpre : blowUp x r ⁻¹' B = (fun z => x + z) '' ((fun z => r • z) '' B) := by
        ext z
        simp only [mem_preimage, mem_image, blowUp]
        constructor
        · intro hz
          exact ⟨r • r⁻¹ • (z - x), ⟨r⁻¹ • (z - x), hz, rfl⟩, by
            rw [smul_inv_smul₀ hr.ne', add_sub_cancel]⟩
        · rintro ⟨w, ⟨b, hb, rfl⟩, rfl⟩
          rwa [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
      rw [hpre, Isometry.euclideanHausdorffMeasure_image (isometry_add_left x), Set.image_smul,
        Measure.euclideanHausdorffMeasure_smul₀ n hr.ne' B, ENNReal.smul_def, smul_eq_mul,
        smul_eq_mul, ← mul_assoc]
      have hc : ENNReal.ofReal ((r ^ n)⁻¹) * ((‖r‖₊ ^ n : ℝ≥0) : ℝ≥0∞) = 1 := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), NNReal.coe_pow,
          coe_nnnorm, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ (pow_ne_zero n hr.ne'),
          ENNReal.ofReal_one]
      rw [hc, one_mul]
    rw [hmp.setIntegral_image_emb hemb g S, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hinv : ∀ r : ℝ, r ≠ 0 → ∀ z : EuclideanSpace ℝ (Fin P), x + r • blowUp x r z = z := by
    intro r hr z
    simp only [blowUp, smul_smul, mul_inv_cancel₀ hr, one_smul, add_sub_cancel]
  have hkey : ∀ f : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin P)) ℝ, Tendsto (fun r : ℝ =>
      (∫ y in blowUp x r '' M, f y * θ (x + r • y) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) -
        ∫ y in blowUp x r '' M', f y * θ' (x + r • y) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))))
      (𝓝[>] 0) (𝓝 0) := by
    intro f
    obtain ⟨R, hR, hfR⟩ := f.hasCompactSupport.exists_pos_le_norm
    obtain ⟨C, hC⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
    have hvan : ∀ r : ℝ, 0 < r → ∀ z : EuclideanSpace ℝ (Fin P), z ∉ closedBall x (R * r) →
        f (blowUp x r z) = 0 := by
      intro r hr z hz
      apply hfR
      rw [mem_closedBall, not_le, dist_eq_norm] at hz
      rw [blowUp, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_eq_div,
        le_div_iff₀ hr]
      exact hz.le
    have hint : ∀ r : ℝ, 0 < r → R * r ≤ ρ → ∀ (S : Set (EuclideanSpace ℝ (Fin P))) (ϑ : EuclideanSpace ℝ (Fin P) → ℝ),
        NullMeasurableSet S (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) →
        IntegrableOn ϑ (S ∩ closedBall x ρ) (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) →
        Integrable (fun z => f (blowUp x r z) * S.indicator ϑ z)
          (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := by
      intro r hr hRr S ϑ hS hϑ
      have hcont : Continuous fun z => f (blowUp x r z) :=
        f.continuous.comp ((continuous_const_smul _).comp (continuous_id.sub continuous_const))
      have h1 : IntegrableOn (fun z => f (blowUp x r z) * ϑ z) (S ∩ closedBall x ρ)
          (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) :=
        Integrable.bdd_mul hϑ hcont.aestronglyMeasurable (ae_of_all _ fun z => hC _)
      have h2 : IntegrableOn (fun z => f (blowUp x r z) * ϑ z) S
          (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := by
        refine h1.of_ae_sdiff_eq_zero hS (ae_of_all _ fun z hz => ?_)
        have hz' : z ∉ closedBall x (R * r) := fun h =>
          hz.2 ⟨hz.1, closedBall_subset_closedBall hRr h⟩
        rw [hvan r hr z hz', zero_mul]
      refine (h2.integrable_indicator₀ hS).congr (ae_of_all _ fun z => ?_)
      exact Set.indicator_mul_right S (fun z => f (blowUp x r z)) ϑ
    have hI : ∀ r : ℝ, 0 < r → ∀ (S : Set (EuclideanSpace ℝ (Fin P))) (ϑ : EuclideanSpace ℝ (Fin P) → ℝ),
        NullMeasurableSet S (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) →
        ∫ y in blowUp x r '' S, f y * ϑ (x + r • y) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) =
          (r ^ n)⁻¹ * ∫ z, f (blowUp x r z) * S.indicator ϑ z
            ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := by
      intro r hr S ϑ hS
      rw [hcov r hr S]
      simp only [hinv r hr.ne']
      rw [← integral_indicator₀ hS]
      congr 2
      funext z
      exact Set.indicator_mul_right S (fun z => f (blowUp x r z)) ϑ
    have hbound : ∀ r : ℝ, 0 < r → R * r ≤ ρ →
        ‖(∫ y in blowUp x r '' M, f y * θ (x + r • y) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) -
          ∫ y in blowUp x r '' M', f y * θ' (x + r • y) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))‖ₑ ≤
        ENNReal.ofReal C * (ENNReal.ofReal ((r ^ n)⁻¹) *
          ∫⁻ z in closedBall x (R * r), ‖M.indicator θ z - M'.indicator θ' z‖ₑ
            ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))) := by
      intro r hr hRr
      rw [hI r hr M θ hM, hI r hr M' θ' hM', ← mul_sub,
        ← integral_sub (hint r hr hRr M θ hM hθρ) (hint r hr hRr M' θ' hM' hθ'ρ), enorm_mul,
        Real.enorm_of_nonneg (by positivity), mul_left_comm]
      gcongr
      calc ‖∫ z, f (blowUp x r z) * M.indicator θ z - f (blowUp x r z) * M'.indicator θ' z
              ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))‖ₑ
          ≤ ∫⁻ z, ‖f (blowUp x r z) * M.indicator θ z -
              f (blowUp x r z) * M'.indicator θ' z‖ₑ ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) :=
            enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ z, (closedBall x (R * r)).indicator
              (fun z => ENNReal.ofReal C * ‖M.indicator θ z - M'.indicator θ' z‖ₑ) z
              ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := by
            refine lintegral_mono fun z => ?_
            by_cases hz : z ∈ closedBall x (R * r)
            · rw [Set.indicator_of_mem hz, ← mul_sub, enorm_mul, ← ofReal_norm]
              gcongr
              exact hC _
            · rw [hvan r hr z hz, zero_mul, zero_mul, sub_zero, enorm_zero]
              exact zero_le
        _ = ENNReal.ofReal C * ∫⁻ z in closedBall x (R * r),
              ‖M.indicator θ z - M'.indicator θ' z‖ₑ ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := by
            rw [lintegral_indicator measurableSet_closedBall,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [tendsto_zero_iff_enorm_tendsto_zero]
    have hupper : Tendsto (fun r : ℝ => ENNReal.ofReal C * (ENNReal.ofReal ((r ^ n)⁻¹) *
        ∫⁻ z in closedBall x (R * r), ‖M.indicator θ z - M'.indicator θ' z‖ₑ
          ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))))) (𝓝[>] 0) (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (hlim R hR) (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [Ioo_mem_nhdsGT (div_pos hρ hR)] with r hr
    refine hbound r hr.1 ?_
    have := hr.2
    rw [lt_div_iff₀ hR] at this
    linarith
  constructor
  · rintro ⟨hQ, hf⟩
    refine ⟨hQ, fun f => ?_⟩
    rw [← hθx]
    simpa using (hf f).sub (hkey f)
  · rintro ⟨hQ, hf⟩
    refine ⟨hQ, fun f => ?_⟩
    rw [hθx]
    simpa using (hf f).add (hkey f)
private theorem quotient_rescale_tendsto_zero :
    ∀ (k : ℕ) (F : ℝ → ℝ≥0∞), Tendsto (fun ρ : ℝ => F ρ / ENNReal.ofReal (ρ ^ k)) (𝓝[>] 0) (𝓝 0) →
      ∀ R : ℝ, 0 < R →
        Tendsto (fun r : ℝ => ENNReal.ofReal ((r ^ k)⁻¹) * F (R * r)) (𝓝[>] 0) (𝓝 0) := by
  intro k F hF R hR
  have hmap : Tendsto (fun r : ℝ => R * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun r : ℝ => R * r) (𝓝 0) (𝓝 (R * 0)) := tendsto_id.const_mul R
      rw [mul_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hR hr
  have hlim := ENNReal.Tendsto.const_mul (hF.comp hmap)
    (Or.inr (ENNReal.ofReal_ne_top : ENNReal.ofReal (R ^ k) ≠ ∞))
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : (0 : ℝ) < r := hr
  have hRk : 0 < R ^ k := pow_pos hR k
  have hrk : 0 < r ^ k := pow_pos hr' k
  have hRk0 : ENNReal.ofReal (R ^ k) ≠ 0 := by simpa using hRk
  simp only [Function.comp_apply]
  rw [mul_pow, ENNReal.ofReal_mul hRk.le, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl hRk0) (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc, ← mul_assoc,
    ENNReal.mul_inv_cancel hRk0 ENNReal.ofReal_ne_top, one_mul, ENNReal.ofReal_inv_of_pos hrk]
theorem rectifiableCurrentIntegral_isMeasureRepresentation : ∀ (P k : ℕ) (U M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k) (X : CurrentOn U k), IsRectifiableTriple U k M θ ξ → (∀ ω : TestFormOn U k, X ω = rectifiableCurrentIntegral k M θ ξ ω) → IsMeasureRepresentation X ((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) (fun x => θ x • ξ x) := by
  intro P k U M θ ξ X hT hX ω
  have hfun : (fun x => (θ x • ξ x) ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) =
      fun x => θ x * ξ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) := by
    funext x
    simp only [smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · change Integrable (fun x => (θ x • ξ x) ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) _
    rw [hfun]
    exact (DifferentialGeometry.Analysis.GeometricMeasure.Currents.integrableOn_rectifiableCurrentIntegral P k U M θ ξ hT).2 ω ω.2.1.1.continuous ω.2.1.2 ω.2.2
  · change X ω = ∫ x, (θ x • ξ x) ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂_
    rw [hfun]
    exact hX ω
private theorem density_zero_off_set : ∀ (P k : ℕ) (U S : Set (EuclideanSpace ℝ (Fin P))) (g : EuclideanSpace ℝ (Fin P) → ℝ≥0∞), IsOpen U → NullMeasurableSet S (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) → (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → ∫⁻ y in S ∩ K, g y ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) < ∞) → ∀ᵐ x ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))), x ∈ U → x ∉ S → ∀ R : ℝ, 0 < R → Tendsto (fun r : ℝ => ENNReal.ofReal ((r ^ k)⁻¹) * ∫⁻ y in S ∩ closedBall x (R * r), g y ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P)))) (𝓝[>] 0) (𝓝 0) := by
  intro P k U S g hU hS hg
  filter_upwards [DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.ae_zero_density_off_set P k U S g hU hS hg]
    with x hx hxU hxS R hR
  exact DifferentialGeometry.Analysis.GeometricMeasure.Integrality.quotient_rescale_tendsto_zero k
    (fun ρ => ∫⁻ y in S ∩ closedBall x ρ, g y ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P)))) (hx hxU hxS) R hR
private theorem isIntegerMultiplicity_of_integer_linearCombination : ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → (∀ (M₁ M₂ : Set (EuclideanSpace ℝ (Fin P))) (θ₁ θ₂ : EuclideanSpace ℝ (Fin P) → ℝ), M₁ ⊆ U → M₂ ⊆ U → NullMeasurableSet M₁ (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) → NullMeasurableSet M₂ (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) → (∀ x ∈ M₁, 1 ≤ θ₁ x) → (∀ x ∈ M₂, 1 ≤ θ₂ x) → (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → IntegrableOn θ₁ (M₁ ∩ K) (μHE[k] : Measure (EuclideanSpace ℝ (Fin P)))) → (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → IntegrableOn θ₂ (M₂ ∩ K) (μHE[k] : Measure (EuclideanSpace ℝ (Fin P)))) → ∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M₁ ∩ M₂)), ∀ Q : Submodule ℝ (EuclideanSpace ℝ (Fin P)), HasWeightedApproximateTangentSpaceAt k M₁ θ₁ x Q → HasWeightedApproximateTangentSpaceAt k M₂ θ₂ x Q) → ∀ (X Y Z : CurrentOn U k) (a b : ℤ), IsIntegerMultiplicity X → IsIntegerMultiplicity Y → (∀ ω : TestFormOn U k, Z ω = (a : ℝ) * X ω + (b : ℝ) * Y ω) → IsIntegerMultiplicity Z := by
  intro P k U hU _hT X Y Z a b hX hY hZ
  classical
  have hzero : IsIntegerMultiplicity (0 : CurrentOn U k) := by
    refine ⟨∅, fun _ => 0, fun _ => 0, ?_, ?_, ?_⟩
    · refine ⟨empty_subset _, nullMeasurableSet_empty,
        countablyRectifiable_of_measure_zero measure_empty,
        fun x hx => absurd hx (notMem_empty x),
        fun K _ _ => by rw [empty_inter]; exact integrableOn_empty,
        aestronglyMeasurable_const,
        ae_restrict_of_forall_mem MeasurableSet.empty fun x hx =>
          absurd hx (notMem_empty x)⟩
    · intro x hx
      exact absurd hx (notMem_empty x)
    · intro ω
      rw [CurrentOn.zero_apply, rectifiableCurrentIntegral, setIntegral_empty]
  have hfin : ∀ (A : CurrentOn U k), IsIntegerMultiplicity A → ∀ W, IsCompactlyContainedOpen W U → A.massOn W < ∞ := by
    intro A hA W hW
    obtain ⟨M, θ, ξ, hTri, hrep⟩ := hA
    exact massOn_lt_top_of_isMeasureRepresentation P k U hU A _ _
      (DifferentialGeometry.Analysis.GeometricMeasure.Integrality.rectifiableCurrentIntegral_isMeasureRepresentation P k U M θ ξ A hTri hrep.2) W hW
  let T : ℕ → CurrentOn U k := fun r => if r = 0 then X else if r = 1 then Y else 0
  let c : ℕ → ℤ := fun r => if r = 0 then a else if r = 1 then b else 0
  have hT0 : T 0 = X := by simp [T]
  have hT1 : T 1 = Y := by simp [T]
  have hc0 : c 0 = a := by simp [c]
  have hc1 : c 1 = b := by simp [c]
  have hTo : ∀ r, r ≠ 0 → r ≠ 1 → T r = 0 := by intro r h0 h1; simp [T, h0, h1]
  have hco : ∀ r, r ≠ 0 → r ≠ 1 → c r = 0 := by intro r h0 h1; simp [c, h0, h1]
  have hIM : ∀ r, IsIntegerMultiplicity (T r) := by
    intro r
    by_cases h0 : r = 0
    · subst h0; simpa [hT0] using hX
    by_cases h1 : r = 1
    · subst h1; simpa [hT1] using hY
    · rw [hTo r h0 h1]; exact hzero
  have hmass : ∀ W, IsCompactlyContainedOpen W U →
      (∑' r, ((c r).natAbs : ℝ≥0∞) * (T r).massOn W) < ∞ := by
    intro W hW
    rw [tsum_eq_sum (s := Finset.range 2) (fun r hr => by
      have h0 : r ≠ 0 := by intro h; subst h; simp at hr
      have h1 : r ≠ 1 := by intro h; subst h; simp at hr
      rw [hco r h0 h1]; simp)]
    have hXm := hfin X hX W hW
    have hYm := hfin Y hY W hW
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, T, c, ite_true, ite_false, one_ne_zero, zero_ne_one, zero_add]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hXm,
      ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hYm⟩
  obtain ⟨S, hSsum, -, hSint⟩ :=
    DifferentialGeometry.Analysis.GeometricMeasure.Currents.integer_multiplicity_tsum P k U hU T c hIM hmass
  have htsum : ∀ ω : TestFormOn U k, (∑' r, (c r : ℝ) * T r ω) = (a : ℝ) * X ω + (b : ℝ) * Y ω := by
    intro ω
    rw [tsum_eq_sum (s := Finset.range 2) (fun r hr => by
      have h0 : r ≠ 0 := by intro h; subst h; simp at hr
      have h1 : r ≠ 1 := by intro h; subst h; simp at hr
      rw [hco r h0 h1]; simp)]
    simp [T, c, Finset.sum_range_succ]
  have hSZ : S = Z := by
    apply CurrentOn.ext
    intro ω
    rw [← (hSsum ω).tsum_eq, htsum ω, hZ ω]
  simpa [hSZ] using hSint
private theorem normalized_lebesgue_points : ∀ (P k : ℕ) (U M : Set (EuclideanSpace ℝ (Fin P))) (f : EuclideanSpace ℝ (Fin P) → ℝ), IsOpen U → M ⊆ U → NullMeasurableSet M (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) → (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) (M ∩ K) < ∞) → (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → IntegrableOn f (M ∩ K) (μHE[k] : Measure (EuclideanSpace ℝ (Fin P)))) → ∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), ∀ R : ℝ, 0 < R → Tendsto (fun r : ℝ => ENNReal.ofReal ((r ^ k)⁻¹) * ∫⁻ y in M ∩ closedBall x (R * r), ‖f y - f x‖ₑ ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P)))) (𝓝[>] 0) (𝓝 0) := by
  intro P k U M f hU hMU hMm hfin hint
  set H : Measure (EuclideanSpace ℝ (Fin P)) := (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) with hH
  have key : ∀ p : EuclideanSpace ℝ (Fin P) × ℝ, closedBall p.1 p.2 ⊆ U →
      ∀ᵐ x ∂(H.restrict M), x ∈ ball p.1 p.2 → ∀ R : ℝ, 0 < R →
        Tendsto (fun r : ℝ => ENNReal.ofReal ((r ^ k)⁻¹) *
          ∫⁻ y in M ∩ closedBall x (R * r), ‖f y - f x‖ₑ ∂H) (𝓝[>] 0) (𝓝 0) := by
    rintro ⟨y, s⟩ hKU
    dsimp only at hKU ⊢
    have hK : IsCompact (closedBall y s) := isCompact_closedBall y s
    have hWK : ball y s ⊆ closedBall y s := ball_subset_closedBall
    set lam : Measure (EuclideanSpace ℝ (Fin P)) := H.restrict (M ∩ closedBall y s) with hlam
    have hMK : NullMeasurableSet (M ∩ closedBall y s) H :=
      hMm.inter measurableSet_closedBall.nullMeasurableSet
    have hlamfin : IsFiniteMeasure lam := isFiniteMeasure_restrict.2 (hfin _ hK hKU).ne
    have hfl : Integrable f lam := hint _ hK hKU
    have hleb : ∀ᵐ x ∂lam, Tendsto (fun ρ : ℝ =>
        (∫⁻ z in closedBall x ρ, ‖f z - f x‖ₑ ∂lam) / lam (closedBall x ρ)) (𝓝[>] 0) (𝓝 0) := by
      filter_upwards [(Besicovitch.vitaliFamily lam).ae_tendsto_lintegral_enorm_sub_div
        hfl.locallyIntegrable] with x hx
      exact hx.comp (Besicovitch.tendsto_filterAt lam x)
    have hleb' : ∀ᵐ x ∂(H.restrict M), x ∈ ball y s → Tendsto (fun ρ : ℝ =>
        (∫⁻ z in closedBall x ρ, ‖f z - f x‖ₑ ∂lam) / lam (closedBall x ρ)) (𝓝[>] 0) (𝓝 0) := by
      rw [hlam, ae_restrict_iff'₀ hMK] at hleb
      rw [ae_restrict_iff'₀ hMm]
      filter_upwards [hleb] with x hx hxM hxW
      exact hx ⟨hxM, hWK hxW⟩
    have hdens : ∀ᵐ x ∂(H.restrict M), x ∈ ball y s →
        dimensionalUpperDensity lam.toOuterMeasure (k : ℝ) (by positivity) univ x < ∞ := by
      have h0 : H {x | x ∈ ball y s ∧
          dimensionalUpperDensity lam.toOuterMeasure (k : ℝ) (by positivity) univ x = ∞} = 0 := by
        have h := DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.density_comparison P k lam
          {x | x ∈ ball y s ∧ dimensionalUpperDensity lam.toOuterMeasure (k : ℝ) (by positivity) univ x = ∞}
          (ball y s) ∞ isOpen_ball (fun x hx => hx.1) (fun x hx => hx.2.ge)
        by_contra hne
        rw [ENNReal.top_mul hne] at h
        exact measure_ne_top lam _ (top_le_iff.1 h)
      refine ae_restrict_of_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx hxW
      exact lt_top_iff_ne_top.2 fun h => hx ⟨hxW, h⟩
    filter_upwards [hleb', hdens, ae_restrict_mem₀ hMm] with x hlebx hdensx hxM hxW R hR
    obtain ⟨C, hC, hCtop⟩ := exists_between (hdensx hxW)
    set ω := MeasureTheory.realUnitBallVolume (k : ℝ) (by positivity) with hω
    have hω0 : ω ≠ 0 :=
      (MeasureTheory.realUnitBallVolume_pos (Nat.cast_nonneg k)).ne'
    have hωtop : ω ≠ ∞ := MeasureTheory.realUnitBallVolume_ne_top _ (by positivity)
    have hbound : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), lam (closedBall x ρ) ≤ C * (ω * ENNReal.ofReal ρ ^ k) := by
      filter_upwards [Filter.eventually_lt_of_limsup_lt hC, self_mem_nhdsWithin] with ρ hρ hρ0
      simp only [MeasureTheory.dimensionalDensityQuotient,
        Measure.toOuterMeasure_apply, univ_inter, ENNReal.rpow_natCast] at hρ
      have hd0 : ω * ENNReal.ofReal ρ ^ k ≠ 0 :=
        mul_ne_zero hω0 (pow_ne_zero _ (ENNReal.ofReal_pos.2 hρ0).ne')
      have hdtop : ω * ENNReal.ofReal ρ ^ k ≠ ∞ :=
        ENNReal.mul_ne_top hωtop (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      exact ((ENNReal.div_lt_iff (Or.inl hd0) (Or.inl hdtop)).1 hρ).le
    have hscale : Tendsto (fun r : ℝ => R * r) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Tendsto (fun r : ℝ => R * r) (𝓝 0) (𝓝 (R * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact mul_pos hR hr
    have hsub : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), closedBall x ρ ⊆ ball y s :=
      (eventually_closedBall_subset (isOpen_ball.mem_nhds hxW)).filter_mono nhdsWithin_le_nhds
    set a : ℝ → ℝ≥0∞ := fun ρ =>
      (∫⁻ z in closedBall x ρ, ‖f z - f x‖ₑ ∂lam) / lam (closedBall x ρ) with ha
    have hc : C * ω * ENNReal.ofReal R ^ k ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hCtop.ne hωtop)
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    have hlim := ENNReal.Tendsto.const_mul ((hlebx hxW).comp hscale) (Or.inr hc)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun r => zero_le) ?_
    filter_upwards [hscale.eventually hbound, hscale.eventually hsub, self_mem_nhdsWithin]
      with r hrb hrW hr0
    have hr0 : (0 : ℝ) < r := hr0
    have hRr : (0 : ℝ) < R * r := mul_pos hR hr0
    have hI : ∫⁻ z in M ∩ closedBall x (R * r), ‖f z - f x‖ₑ ∂H =
        lam (closedBall x (R * r)) * a (R * r) := by
      rw [ha, ENNReal.mul_div_cancel' (fun h0 => setLIntegral_measure_zero _ _ h0)
        (fun htop => absurd htop (measure_ne_top lam _)), hlam,
        Measure.restrict_restrict measurableSet_closedBall]
      congr 2
      ext z
      exact ⟨fun hz => ⟨hz.2, hz.1, hWK (hrW hz.2)⟩, fun hz => ⟨hz.2.1, hz.1⟩⟩
    have hpow : ENNReal.ofReal ((r ^ k)⁻¹) * ENNReal.ofReal (R * r) ^ k =
        ENNReal.ofReal R ^ k := by
      rw [← ENNReal.ofReal_pow hRr.le, ← ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg hr0.le k)),
        ← ENNReal.ofReal_pow hR.le, mul_pow, ← mul_assoc, mul_comm _ (R ^ k), mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero k hr0.ne'), mul_one]
    calc ENNReal.ofReal ((r ^ k)⁻¹) * ∫⁻ z in M ∩ closedBall x (R * r), ‖f z - f x‖ₑ ∂H
        = ENNReal.ofReal ((r ^ k)⁻¹) * (lam (closedBall x (R * r)) * a (R * r)) := by rw [hI]
      _ ≤ ENNReal.ofReal ((r ^ k)⁻¹) * (C * (ω * ENNReal.ofReal (R * r) ^ k) * a (R * r)) := by
        gcongr
      _ = C * ω * (ENNReal.ofReal ((r ^ k)⁻¹) * ENNReal.ofReal (R * r) ^ k) * a (R * r) := by
        ring
      _ = C * ω * ENNReal.ofReal R ^ k * a (R * r) := by rw [hpow]
  obtain ⟨T, hTI, hTc, hTU⟩ := TopologicalSpace.isOpen_biUnion_countable
    {p : EuclideanSpace ℝ (Fin P) × ℝ | closedBall p.1 p.2 ⊆ U} (fun p => ball p.1 p.2) fun p _ => isOpen_ball
  have hall : ∀ᵐ x ∂(H.restrict M), ∀ p ∈ T, x ∈ ball p.1 p.2 → ∀ R : ℝ, 0 < R →
      Tendsto (fun r : ℝ => ENNReal.ofReal ((r ^ k)⁻¹) *
        ∫⁻ y in M ∩ closedBall x (R * r), ‖f y - f x‖ₑ ∂H) (𝓝[>] 0) (𝓝 0) :=
    (ae_ball_iff hTc).2 fun p hp => key p (hTI hp)
  filter_upwards [hall, ae_restrict_mem₀ hMm] with x hx hxM
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x (hMU hxM)
  have hxT : x ∈ ⋃ p ∈ T, ball p.1 p.2 := hTU ▸ mem_iUnion₂.2
    ⟨(x, ε / 2), (closedBall_subset_ball (half_lt_self hε)).trans hεU, mem_ball_self (half_pos hε)⟩
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hxT
  exact hx p hp hxp
theorem isIntegerMultiplicity_of_isRestriction :
    ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U →
      ∀ (X : CurrentOn U k) (A : Set (EuclideanSpace ℝ (Fin P))) (S : CurrentOn U k),
        IsIntegerMultiplicity X → IsRestriction X A S → IsIntegerMultiplicity S := by
  have hT := fun (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (hU : IsOpen U)
      (M₁ M₂ : Set (EuclideanSpace ℝ (Fin P))) (θ₁ θ₂ : EuclideanSpace ℝ (Fin P) → ℝ)
      (hM₁U : M₁ ⊆ U) (hM₂U : M₂ ⊆ U)
      (hM₁ : NullMeasurableSet M₁ (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))))
      (hM₂ : NullMeasurableSet M₂ (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))))
      (hθ₁ : ∀ x ∈ M₁, 1 ≤ θ₁ x) (hθ₂ : ∀ x ∈ M₂, 1 ≤ θ₂ x)
      (hint₁ : ∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → IntegrableOn θ₁ (M₁ ∩ K) (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))))
      (hint₂ : ∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → IntegrableOn θ₂ (M₂ ∩ K) (μHE[k] : Measure (EuclideanSpace ℝ (Fin P)))) =>
    DifferentialGeometry.Analysis.GeometricMeasure.Currents.weighted_approximate_tangent_space_locality P k U hU M₁ M₂ θ₁ θ₂ hM₁U hM₂U hM₁ hM₂
      (fun x hx => lt_of_lt_of_le zero_lt_one (hθ₁ x hx)) (fun x hx => lt_of_lt_of_le zero_lt_one (hθ₂ x hx)) hint₁ hint₂
  rintro P k U hU X A S ⟨M, θ, ξ, hX, hθ, hXτ⟩ ⟨hA, μ, v, hrepr, hS⟩
  have hθ1 : ∀ x ∈ M, 1 ≤ θ x := by
    intro x hx
    obtain ⟨n, hn⟩ := hθ x hx
    have h0 : (0 : ℝ) < n := hn ▸ hX.pos x hx
    rw [hn]
    exact_mod_cast h0
  have hrepr2 := DifferentialGeometry.Analysis.GeometricMeasure.Integrality.rectifiableCurrentIntegral_isMeasureRepresentation P k U M θ ξ X hX hXτ
  have hSτ : ∀ ω : TestFormOn U k, S ω = rectifiableCurrentIntegral k (M ∩ A) θ ξ ω := by
    intro ω
    rw [hS ω, representation_unique P k U hU μ
      ((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) v (fun x => θ x • ξ x) (fun ω => (hrepr ω).1)
      (fun ω => (hrepr2 ω).1) U hU (fun ω _ => by rw [← (hrepr ω).2, ← (hrepr2 ω).2]) A hA ω
      ω.2.2, Measure.restrict_restrict hA, inter_comm A M]
    simp only [rectifiableCurrentIntegral, smul_apply, smul_eq_mul]
  have hsub : M ∩ A ⊆ U := inter_subset_left.trans hX.subset
  have hnull : NullMeasurableSet (M ∩ A) (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) :=
    hX.nullMeasurableSet.inter hA.nullMeasurableSet
  have hint : ∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U →
      IntegrableOn θ (M ∩ A ∩ K) (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) := fun K hK hKU =>
    (hX.integrableOn K hK hKU).mono_set (inter_subset_inter_left K inter_subset_left)
  have hTA := hT P k U hU M (M ∩ A) θ θ hX.subset hsub hX.nullMeasurableSet hnull hθ1
    (fun x hx => hθ1 x hx.1) hX.integrableOn hint
  rw [inter_eq_right.2 inter_subset_left] at hTA
  have hMA : IsRectifiableTriple U k (M ∩ A) θ ξ := by
    refine ⟨hsub, hnull, hX.countablyRectifiable.mono inter_subset_left,
      fun x hx => hX.pos x hx.1, hint,
      hX.aestronglyMeasurable.mono_measure (Measure.restrict_mono inter_subset_left le_rfl), ?_⟩
    filter_upwards [hTA, ae_restrict_of_ae_restrict_of_subset inter_subset_left hX.orients]
      with x hx hxo
    obtain ⟨τ, hτ, hτM, hξ⟩ := hxo
    exact ⟨τ, hτ, hx _ hτM, hξ⟩
  exact ⟨M ∩ A, θ, ξ, hMA, fun x hx => hθ x hx.1, hSτ⟩
theorem localization : ∀ (P m : ℕ), (∀ (P m : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ T : CurrentOn U (m + 1), (∀ W, IsCompactlyContainedOpen W U → T.massOn W < ∞ ∧ T.boundary.massOn W < ∞) → ∀ (f : EuclideanSpace ℝ (Fin P) → ℝ) (L : ℝ≥0), LipschitzOnWith L f U → ∃ S : ℝ → CurrentOn U m, (∀ t, IsSlice T f t (S t)) ∧ (∀ t, (S t).support ⊆ T.support ∩ {x | f x = t}) ∧ (IsIntegerMultiplicity T → ∀ᵐ t ∂(volume : Measure ℝ), IsIntegerMultiplicity (S t)) ∧ ∀ W, IsOpen W → W ⊆ U → ∀ LW : ℝ≥0, (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin P))), x ∈ W → ‖fderiv ℝ f x‖₊ ≤ LW) → ∀ a b : ℝ, a < b → ∀ R : CurrentOn U (m + 1), IsRestriction T {x | x ∈ U ∧ a < f x ∧ f x < b} R → ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ t ∈ Ioo a b, (S t).massOn W ≤ g t) ∧ ∫⁻ t in Ioo a b, g t ≤ (LW : ℝ≥0∞) * R.massOn W) → (∀ (K : Set (EuclideanSpace ℝ (Fin P))), IsCompact K → ∀ (Tj : ℕ → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)) (T : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)), (∀ j, IsIntegral (Tj j)) → (∀ j, (Tj j).support ⊆ K) → (⨆ j, ((Tj j).mass + (Tj j).boundary.mass)) < ∞ → WeaklyConvergesOn Tj T → IsIntegerMultiplicity T) → (∀ (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (Tj : ℕ → CurrentOn U (m + 1)) (T : CurrentOn U (m + 1)), (∀ j, IsIntegral (Tj j)) → (∀ W, IsCompactlyContainedOpen W U → (⨆ j, ((Tj j).massOn W + (Tj j).boundary.massOn W)) < ∞) → WeaklyConvergesOn Tj T → IsIntegerMultiplicity T) := by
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
  intro P m hSlice hCpt U hU Tj T hTj hbd hconv
  have hR2 := DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_isMassMeasure_and_isRestriction
  have hIMb := DifferentialGeometry.Analysis.GeometricMeasure.Integrality.isIntegerMultiplicity_of_isRestriction
  have hT := fun (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (hU : IsOpen U)
      (M₁ M₂ : Set (EuclideanSpace ℝ (Fin P))) (θ₁ θ₂ : EuclideanSpace ℝ (Fin P) → ℝ)
      (hM₁U : M₁ ⊆ U) (hM₂U : M₂ ⊆ U)
      (hM₁ : NullMeasurableSet M₁ (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))))
      (hM₂ : NullMeasurableSet M₂ (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))))
      (hθ₁ : ∀ x ∈ M₁, 1 ≤ θ₁ x) (hθ₂ : ∀ x ∈ M₂, 1 ≤ θ₂ x)
      (hint₁ : ∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → IntegrableOn θ₁ (M₁ ∩ K) (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))))
      (hint₂ : ∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → IntegrableOn θ₂ (M₂ ∩ K) (μHE[k] : Measure (EuclideanSpace ℝ (Fin P)))) =>
    DifferentialGeometry.Analysis.GeometricMeasure.Currents.weighted_approximate_tangent_space_locality P k U hU M₁ M₂ θ₁ θ₂ hM₁U hM₂U hM₁ hM₂
      (fun x hx => lt_of_lt_of_le zero_lt_one (hθ₁ x hx)) (fun x hx => lt_of_lt_of_le zero_lt_one (hθ₂ x hx)) hint₁ hint₂
  have hIMc := fun (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (hU : IsOpen U) (X Y Z : CurrentOn U k) (a b : ℤ)
      (hX : IsIntegerMultiplicity X) (hY : IsIntegerMultiplicity Y)
      (hZ : ∀ ω : TestFormOn U k, Z ω = (a : ℝ) * X ω + (b : ℝ) * Y ω) =>
    DifferentialGeometry.Analysis.GeometricMeasure.Integrality.isIntegerMultiplicity_of_integer_linearCombination P k U hU (hT P k U hU) X Y Z a b hX hY hZ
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

end DifferentialGeometry.Analysis.GeometricMeasure.Integrality
