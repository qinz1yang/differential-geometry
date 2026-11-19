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

end DifferentialGeometry.Analysis.GeometricMeasure.Integrality
