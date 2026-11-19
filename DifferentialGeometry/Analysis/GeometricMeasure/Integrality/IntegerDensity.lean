/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.AffinePushforward
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.BoundaryLocalization
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.IntegerSeries
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.WeakLimitPositiveDensity
public import DifferentialGeometry.Analysis.GeometricMeasure.Integrality.Localization
public import DifferentialGeometry.Analysis.GeometricMeasure.Slicing.MassBound
public import DifferentialGeometry.Analysis.GeometricMeasure.Slicing.Slicing
public import DifferentialGeometry.Geometry.TensorField.Alternating.Composition

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal _root_.Topology

local notation "Eucl " n:max => EuclideanSpace ℝ (Fin n)

namespace DifferentialGeometry.Analysis.GeometricMeasure.Integrality

open DifferentialGeometry.Analysis.GeometricMeasure.Currents
open CurrentOn
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

private theorem exists_compatible_testForm :
    ∀ (P Q j : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (V : Set (EuclideanSpace ℝ (Fin Q)))
      (A : Set (EuclideanSpace ℝ (Fin P))) (p : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q)),
      IsOpen U → A ⊆ U →
      (∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → K ⊆ V → IsCompact (p ⁻¹' K ∩ A)) →
      ∀ ω : TestFormOn V j, ∃ (η : TestFormOn U j) (N : Set (EuclideanSpace ℝ (Fin P))),
        IsOpen N ∧ A ⊆ N ∧
        (∀ x ∈ N, (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) x =
          ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) (p x)).compContinuousLinearMap p) ∧
        tsupport (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) ⊆
          p ⁻¹' tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) := by
  intro P Q j U V A p hU hAU hprop ω
  obtain ⟨⟨hωs, hωc⟩, hωV⟩ := ω.property
  have hK : IsCompact (p ⁻¹' tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) ∩ A) :=
    hprop _ hωc.isCompact hωV
  set K := p ⁻¹' tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) ∩ A
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU fun x hx => hAU hx.2
  obtain ⟨ζ, hζs, hζr, hζsupp, hζone⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_thickening (δ := δ) (E := K)) (isClosed_cthickening (δ := δ / 2) (E := K))
    (cthickening_subset_thickening' hδ (half_lt_self hδ) K)
  have hζt : tsupport ζ ⊆ cthickening δ K := by
    rw [tsupport, hζsupp]
    exact closure_thickening_subset_cthickening δ K
  set q : EuclideanForm (EuclideanSpace ℝ (Fin P)) j :=
    affinePullbackForm p 0 (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) with hq
  have hqx : ∀ x, q x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) (p x)).compContinuousLinearMap p :=
    fun x => by simp only [hq, affinePullbackForm, zero_add]
  have hqs : IsSmoothForm q := affinePullbackForm_isSmoothForm p 0 hωs
  have hqt : tsupport q ⊆ p ⁻¹' tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) := by
    simpa using tsupport_affinePullbackForm_subset p 0 (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j)
  have hq0 : ∀ x, p x ∉ tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) → q x = 0 := by
    intro x hx
    rw [hqx, image_eq_zero_of_notMem_tsupport hx,
      ← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, map_zero]
  have hηs : IsSmoothForm (fun x => ζ x • q x) := hζs.smul hqs
  have hηt : tsupport (fun x => ζ x • q x) ⊆ U :=
    (tsupport_smul_subset_left ζ q).trans (hζt.trans hδU)
  have hηc : HasCompactSupport (fun x => ζ x • q x) :=
    hK.cthickening.of_isClosed_subset (isClosed_tsupport _)
      ((tsupport_smul_subset_left ζ q).trans hζt)
  refine ⟨⟨fun x => ζ x • q x, ⟨hηs, hηc⟩, hηt⟩, thickening (δ / 2) K ∪
    p ⁻¹' (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j))ᶜ,
    isOpen_thickening.union ((isClosed_tsupport _).isOpen_compl.preimage p.continuous), ?_, ?_, ?_⟩
  · intro x hx
    by_cases hpx : p x ∈ tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j)
    · exact Or.inl (self_subset_thickening (half_pos hδ) K ⟨hpx, hx⟩)
    · exact Or.inr hpx
  · rintro x (hx | hx)
    · have h1 : ζ x = 1 := (hζone x).1 (thickening_subset_cthickening _ _ hx)
      change ζ x • q x = _
      rw [h1, one_smul, hqx]
    · change ζ x • q x = _
      rw [hq0 x hx, smul_zero, image_eq_zero_of_notMem_tsupport hx,
        ← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, map_zero]
  · refine closure_minimal ?_ ((isClosed_tsupport _).preimage p.continuous)
    intro x hx
    by_contra hpx
    exact hx (show ζ x • q x = 0 by rw [hq0 x hpx, smul_zero])

theorem support_subset_of_eq_zero : ∀ (P q : ℕ) (V K : Set (Eucl P)) (Z : CurrentOn V q), IsOpen V → IsClosed K → (∀ ω : TestFormOn V q, Disjoint (tsupport (ω : EuclideanForm (Eucl P) q)) K → Z ω = 0) → Z.support ⊆ K := by
  intro P q V K Z hV hK hZ x hx
  by_contra hxK
  obtain ⟨hxV, hxz⟩ := hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hV.sdiff hK) x ⟨hxV, hxK⟩
  apply hxz
  refine ⟨ball x (ε / 2), ⟨⟨isOpen_ball, ?_, ?_⟩, ?_⟩, mem_ball_self (half_pos hε)⟩
  · exact (isCompact_closedBall x (ε / 2)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  · exact (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (half_lt_self hε))).trans (hball.trans sdiff_subset)
  · intro ω hω
    apply hZ
    rw [Set.disjoint_left]
    intro y hy hyK
    exact (hball (ball_subset_ball (half_le_self hε.le) (hω hy))).2 hyK

theorem isIntegerMultiplicity_restrictDomain :
    ∀ (P k : ℕ) (U W : Set (Eucl P)) (hWU : W ⊆ U), IsOpen W →
      ∀ Y : CurrentOn U k, IsIntegerMultiplicity Y →
        IsIntegerMultiplicity (Y.restrictDomain hWU) := by
  rintro P k U W hWU hW Y ⟨M, θ, ξ, hM, hθ, hY⟩
  have hMW : NullMeasurableSet (M ∩ W) (μHE[k] : Measure (Eucl P)) :=
    hM.nullMeasurableSet.inter hW.measurableSet.nullMeasurableSet
  refine ⟨M ∩ W, θ, ξ,
    { subset := inter_subset_right
      nullMeasurableSet := hMW
      countablyRectifiable := hM.countablyRectifiable.mono inter_subset_left
      pos := fun x hx => hM.pos x hx.1
      integrableOn := fun K hK hKW =>
        (hM.integrableOn K hK (hKW.trans hWU)).mono_set fun y hy => ⟨hy.1.1, hy.2⟩
      aestronglyMeasurable := hM.aestronglyMeasurable.mono_set inter_subset_left
      orients := ?_ }, fun x hx => hθ x hx.1, fun ω => ?_⟩
  · have hnull : symmDiff M (M ∩ W) ∩ W = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_symmDiff, mem_empty_iff_false, iff_false]
      tauto
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hM.orients,
      ae_restrict_mem₀ hMW] with x hxM hx
    obtain ⟨τ, hτ, hTx, hξ⟩ := hxM
    exact ⟨τ, hτ, hasWeightedApproximateTangentSpaceAt_congr_on_open P k M (M ∩ W) θ θ x W hW hx.2
      (by rw [hnull, measure_empty]) (ae_of_all _ fun _ => rfl) rfl _ hTx, hξ⟩
  · have h0 : ∀ x, x ∉ W → θ x * ξ x ((ω : EuclideanForm (Eucl P) k) x) = 0 := fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (ω.property.2 h), map_zero, mul_zero]
    rw [CurrentOn.restrictDomain_apply, hY]
    simp only [rectifiableCurrentIntegral, testFormInclusion_coe]
    rw [inter_comm M W, ← Measure.restrict_restrict hW.measurableSet,
      setIntegral_eq_integral_of_forall_compl_eq_zero h0]

private theorem linear_pushforward_family :
    ∀ (P Q m : ℕ) (U : Set (Eucl P)) (V : Set (Eucl Q)) (F : Set (Eucl P))
      (p : Eucl P →L[ℝ] Eucl Q) (X : ℕ → CurrentOn U (m + 1)),
      IsOpen U → IsOpen V → ‖p‖ ≤ 1 → MapsTo p U V →
      (∀ K : Set (Eucl Q), IsCompact K → K ⊆ V → IsCompact (p ⁻¹' K ∩ F) ∧ p ⁻¹' K ∩ F ⊆ U) →
      (∀ k, IsIntegerMultiplicity (X k)) → (∀ k, (X k).support ⊆ F) →
      ∃ S : ℕ → CurrentOn V (m + 1), (∀ k, IsIntegerMultiplicity (S k)) ∧
        (∀ (k : ℕ) (ω : TestFormOn V (m + 1)) (η : TestFormOn U (m + 1)),
          (∃ N : Set (Eucl P), IsOpen N ∧ (X k).support ⊆ N ∧ ∀ x ∈ N,
            (η : EuclideanForm (Eucl P) (m + 1)) x =
              ((ω : EuclideanForm (Eucl Q) (m + 1)) (p x)).compContinuousLinearMap p) →
          S k ω = X k η) ∧
        ∀ (k : ℕ) (W : Set (Eucl Q)),
          (S k).massOn W ≤ (X k).mass ∧ (S k).boundary.massOn W ≤ (X k).boundary.mass := by
  intro P Q m U V F p X hU hV hp hpUV hprop hX hXF
  have hpd : ∀ x, fderiv ℝ p x = p := fun x => p.fderiv
  have hps : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p := p.contDiff
  have hpk : ∀ k, ∀ K : Set (Eucl Q), IsCompact K → K ⊆ V →
      IsCompact (p ⁻¹' K ∩ (X k).support) := by
    intro k K hK hKV
    obtain ⟨hKc, hKU⟩ := hprop K hK hKV
    have heq : p ⁻¹' K ∩ (X k).support = (p ⁻¹' K ∩ F) \ (X k).zeroRegion := by
      ext y
      constructor
      · rintro ⟨hy, hys⟩
        exact ⟨⟨hy, hXF k hys⟩, hys.2⟩
      · rintro ⟨hyF, hyZ⟩
        exact ⟨hyF.1, hKU hyF, hyZ⟩
    rw [heq]
    exact hKc.diff (X k).isOpen_zeroRegion
  choose S hSi hSa _ hSm using fun k => smooth_pushforward P Q m U V hU hV (X k) p (hX k) hps hpUV (hpk k)
  refine ⟨S, hSi, ?_, ?_⟩
  · rintro k ω η ⟨N, hN, hXN, hη⟩
    exact hSa k ω η ⟨N, hN, hXN, fun x hx => by rw [hpd x]; exact hη x hx⟩
  · intro k W
    obtain ⟨hm, hbm⟩ := hSm k 1 zero_le_one (fun x => by rw [hpd x]; exact hp) W
    simp only [one_pow, ENNReal.ofReal_one, one_mul] at hm hbm
    exact ⟨hm.trans ((X k).massOn_mono inter_subset_right),
      hbm.trans ((X k).boundary.massOn_mono inter_subset_right)⟩

private theorem frame_geometry :
    ∀ (P n : ℕ) (τ : Fin n → Eucl P) (p : Eucl P →L[ℝ] Eucl n) (d : Eucl P → ℝ), Orthonormal ℝ τ → (∀ y i, p y i = inner ℝ (τ i) y) → (∀ y, d y = ‖y - ∑ i, inner ℝ (τ i) y • τ i‖) → LipschitzWith 1 d ∧ (∀ y, ‖y‖ ^ 2 = ‖p y‖ ^ 2 + d y ^ 2) ∧ ‖p‖ ≤ 1 ∧ (∀ a : Eucl n, p (∑ i, a i • τ i) = a) ∧ (∀ i, p (τ i) = EuclideanSpace.single i (1 : ℝ)) ∧ (∀ z ∈ Submodule.span ℝ (Set.range τ), d z = 0) ∧ IsCompactlyContainedOpen {y : Eucl P | ‖p y‖ < 1 ∧ d y < 3 / 4} (ball (0 : Eucl P) 2) ∧ ∀ γ : ℝ, γ < 3 / 4 → ∀ K : Set (Eucl n), IsCompact K → K ⊆ ball (0 : Eucl n) 1 → IsCompact (p ⁻¹' K ∩ {y | d y ≤ γ}) ∧ p ⁻¹' K ∩ {y | d y ≤ γ} ⊆ {y : Eucl P | ‖p y‖ < 1 ∧ d y < 3 / 4} := by
  intro P n τ p d hτ hp hd
  obtain ⟨π, hπ⟩ : ∃ π : Eucl P → Eucl P, ∀ y, π y = ∑ i, inner ℝ (τ i) y • τ i :=
    ⟨_, fun _ => rfl⟩
  have hdπ : ∀ y, d y = ‖y - π y‖ := fun y => by rw [hd, hπ]
  have h1 : ∀ y j, inner ℝ (τ j) (π y) = inner ℝ (τ j) y := fun y j => by
    rw [hπ]
    exact hτ.inner_right_fintype (fun i => inner ℝ (τ i) y) j
  have hπinner : ∀ y v, inner ℝ (π y) v = ∑ i, inner ℝ (τ i) y * inner ℝ (τ i) v := by
    intro y v
    rw [hπ, sum_inner]
    simp only [real_inner_smul_left]
  have h2 : ∀ y, inner ℝ (π y) (y - π y) = 0 := by
    intro y
    rw [hπinner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [inner_sub_right, h1, sub_self, mul_zero]
  have hpπ : ∀ y, ‖p y‖ ^ 2 = ‖π y‖ ^ 2 := by
    intro y
    rw [EuclideanSpace.real_norm_sq_eq, ← real_inner_self_eq_norm_sq, hπinner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1, hp, sq]
  have hb : ∀ y, ‖y‖ ^ 2 = ‖p y‖ ^ 2 + d y ^ 2 := by
    intro y
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real (h2 y)
    rw [add_sub_cancel] at h
    rw [hpπ, hdπ, sq, sq, sq, h]
  have hd0 : ∀ y, 0 ≤ d y := fun y => by rw [hdπ]; exact norm_nonneg _
  have hdle : ∀ y, d y ≤ ‖y‖ := by
    intro y
    have := hb y
    nlinarith [hd0 y, norm_nonneg y, sq_nonneg ‖p y‖]
  have hple : ∀ y, ‖p y‖ ≤ ‖y‖ := by
    intro y
    have := hb y
    nlinarith [norm_nonneg (p y), norm_nonneg y, sq_nonneg (d y)]
  have hπsub : ∀ x y, π (x - y) = π x - π y := by
    intro x y
    simp only [hπ, inner_sub_right, sub_smul, Finset.sum_sub_distrib]
  have hLip : LipschitzWith 1 d := by
    refine LipschitzWith.of_le_add fun x y => ?_
    have e : x - π x = (y - π y) + ((x - y) - π (x - y)) := by rw [hπsub]; abel
    calc d x = ‖(y - π y) + ((x - y) - π (x - y))‖ := by rw [hdπ, e]
      _ ≤ ‖y - π y‖ + ‖(x - y) - π (x - y)‖ := norm_add_le _ _
      _ = d y + d (x - y) := by rw [hdπ, hdπ]
      _ ≤ d y + ‖x - y‖ := by gcongr; exact hdle _
      _ = d y + dist x y := by rw [dist_eq_norm]
  have hball : ∀ y, ‖p y‖ ≤ 1 → d y ≤ 3 / 4 → y ∈ closedBall (0 : Eucl P) (5 / 4) := by
    intro y hpy hdy
    rw [mem_closedBall_zero_iff]
    have h := hb y
    have hp0 := norm_nonneg (p y)
    have hd0' := hd0 y
    nlinarith [norm_nonneg y]
  refine ⟨hLip, hb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact p.opNorm_le_bound zero_le_one fun y => by rw [one_mul]; exact hple y
  · intro a
    ext j
    rw [hp]
    exact hτ.inner_right_fintype (fun i => a i) j
  · intro i
    ext j
    rw [hp, PiLp.single_apply, orthonormal_iff_ite.mp hτ j i]
  · intro z hz
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
    have hc : ∀ i, inner ℝ (τ i) (∑ j, c j • τ j) = c i := fun i => hτ.inner_right_fintype c i
    rw [hd]
    simp only [hc, sub_self, norm_zero]
  · have hcl : closure {y : Eucl P | ‖p y‖ < 1 ∧ d y < 3 / 4} ⊆ closedBall (0 : Eucl P) (5 / 4) := by
      refine (closure_minimal (t := {y : Eucl P | ‖p y‖ ≤ 1 ∧ d y ≤ 3 / 4})
        (fun y hy => ⟨hy.1.le, hy.2.le⟩) ?_).trans fun y hy => hball y hy.1 hy.2
      exact (isClosed_le p.continuous.norm continuous_const).inter
        (isClosed_le hLip.continuous continuous_const)
    refine ⟨?_, ?_, ?_⟩
    · exact (isOpen_lt p.continuous.norm continuous_const).inter
        (isOpen_lt hLip.continuous continuous_const)
    · exact (isCompact_closedBall (0 : Eucl P) (5 / 4)).of_isClosed_subset isClosed_closure hcl
    · exact hcl.trans (closedBall_subset_ball (by norm_num))
  · intro γ hγ K hK hKB
    have hsub : p ⁻¹' K ∩ {y | d y ≤ γ} ⊆ {y : Eucl P | ‖p y‖ < 1 ∧ d y < 3 / 4} := by
      intro y hy
      exact ⟨mem_ball_zero_iff.mp (hKB hy.1), lt_of_le_of_lt hy.2 hγ⟩
    refine ⟨?_, hsub⟩
    refine (isCompact_closedBall (0 : Eucl P) (5 / 4)).of_isClosed_subset ?_
      fun y hy => hball y (hsub hy).1.le (hsub hy).2.le
    exact (hK.isClosed.preimage p.continuous).inter (isClosed_le hLip.continuous continuous_const)

private theorem span_integral :
    ∀ (P n : ℕ) (τ : Fin n → Eucl P), Orthonormal ℝ τ → (∀ h : Eucl P → ℝ, ∫ z in (Submodule.span ℝ (Set.range τ) : Set (Eucl P)), h z ∂(μHE[n] : Measure (Eucl P)) = ∫ a : Eucl n, h (∑ i, a i • τ i)) ∧ ∀ K : Set (Eucl P), IsCompact K → ((μHE[n] : Measure (Eucl P)).restrict (Submodule.span ℝ (Set.range τ) : Set (Eucl P))) K < ∞ := by
  intro P n τ hτ
  let ι : Eucl n →ₗ[ℝ] Eucl P :=
    { toFun := fun a => ∑ i, a i • τ i
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [Finset.smul_sum, smul_smul] }
  have hι : ∀ a : Eucl n, ι a = ∑ i, a i • τ i := fun a => rfl
  have hiso : Isometry ι := by
    refine AddMonoidHomClass.isometry_of_norm ι fun a => ?_
    have hsq : ‖ι a‖ ^ 2 = ‖a‖ ^ 2 := by
      rw [hι, ← real_inner_self_eq_norm_sq, hτ.inner_sum, EuclideanSpace.real_norm_sq_eq]
      simp [sq]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq
  have hrange : Set.range ι = (Submodule.span ℝ (Set.range τ) : Set (Eucl P)) := by
    ext z
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨fun i => a i, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨WithLp.toLp 2 c, by simp [hι]⟩
  have hemb : MeasurableEmbedding ι := hiso.isClosedEmbedding.measurableEmbedding
  have hmap : (volume : Measure (Eucl n)).map ι =
      (μHE[n] : Measure (Eucl P)).restrict (Submodule.span ℝ (Set.range τ) : Set (Eucl P)) := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume n, hiso.map_euclideanHausdorffMeasure,
      hrange]
  refine ⟨fun h => ?_, fun K hK => ?_⟩
  · rw [← hmap, hemb.integral_map]
    rfl
  · rw [← hmap, hemb.map_apply]
    exact (hiso.isClosedEmbedding.isCompact_preimage hK).measure_lt_top

private theorem exists_constant_vector_current :
    ∀ (P n : ℕ) (U : Set (Eucl P)) (μ : Measure (Eucl P)) (w : NVector (Eucl P) n),
      (∀ K : Set (Eucl P), IsCompact K → μ K < ∞) →
      ∃ T : CurrentOn U n, IsMeasureRepresentation T μ (fun _ => w) := by
  intro P n U μ w hμ
  have : IsFiniteMeasureOnCompacts μ := ⟨fun K hK => hμ K hK⟩
  have hint : ∀ ω : TestFormOn U n,
      Integrable (fun x => w ((ω : EuclideanForm (Eucl P) n) x)) μ := fun ω =>
    (w.continuous.comp ω.property.1.1.continuous).integrable_of_hasCompactSupport
      (ω.property.1.2.comp_left (map_zero w))
  let L : AlgebraicCurrentOn U n :=
    { toFun := fun ω => ∫ x, w ((ω : EuclideanForm (Eucl P) n) x) ∂μ
      map_add' := fun ω η => by
        simp only [Submodule.coe_add, Pi.add_apply, map_add]
        exact integral_add (hint ω) (hint η)
      map_smul' := fun c ω => by
        simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul c _ }
  refine ⟨⟨L, fun ωs hωs => ?_⟩, fun ω => ⟨hint ω, rfl⟩⟩
  obtain ⟨K, hK, -, hsupp, -, hderiv⟩ := hωs
  have hunif := Metric.tendstoUniformlyOn_iff.1 (hderiv 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hm : 0 ≤ μ.real K := measureReal_nonneg
  have hC : 0 < ‖w‖ * μ.real K + 1 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hunif (ε / (‖w‖ * μ.real K + 1)) (div_pos hε hC))
  refine ⟨N, fun j hj => ?_⟩
  rw [dist_zero_right]
  change ‖∫ x, w ((ωs j : EuclideanForm (Eucl P) n) x) ∂μ‖ < ε
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (hsupp j h), map_zero]]
  have hbound : ∀ x ∈ K, ‖w ((ωs j : EuclideanForm (Eucl P) n) x)‖ ≤
      ‖w‖ * (ε / (‖w‖ * μ.real K + 1)) := by
    intro x hx
    have h := (hN j hj x hx).le
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      Function.comp_apply, LinearIsometryEquiv.dist_map, ZeroMemClass.coe_zero, Pi.zero_apply,
      dist_zero_left] at h
    exact (w.le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg w))
  refine (norm_setIntegral_le_of_norm_le_const (hμ K hK) hbound).trans_lt ?_
  rw [show ‖w‖ * (ε / (‖w‖ * μ.real K + 1)) * μ.real K =
      ε * (‖w‖ * μ.real K / (‖w‖ * μ.real K + 1)) by ring]
  exact mul_lt_of_lt_one_right hε ((div_lt_one hC).2 (lt_add_one _))

private theorem isIntegerMultiplicity_of_isRestriction_of_isOpen :
    ∀ (P k : ℕ) (U A : Set (Eucl P)) (X R : CurrentOn U k), IsOpen U → IsOpen A →
      IsIntegerMultiplicity X → IsRestriction X A R → IsIntegerMultiplicity R := by
  intro P k U A X R hU hA hX hR
  obtain ⟨M, θ, ξ, hT, hθN, hXτ⟩ := hX
  obtain ⟨hAm, μ, v, hrep, hRv⟩ := hR
  have hunit : ∀ᵐ x ∂((μHE[k] : Measure (Eucl P)).restrict M),
      ∀ α : Covector (Eucl P) k, ‖ξ x α‖ ≤ ‖α‖ := by
    filter_upwards [hT.orients] with x hx α
    obtain ⟨τ, hτ, -, hξ⟩ := hx
    have hs : ‖simpleNVector τ α‖ ≤ ‖α‖ :=
      calc ‖simpleNVector τ α‖ = ‖α τ‖ := rfl
        _ ≤ ‖α‖ * ∏ i, ‖τ i‖ := α.le_opNorm τ
        _ = ‖α‖ := by simp [hτ.norm_eq_one]
    rcases hξ with h | h
    · rw [h]; exact hs
    · rw [h, neg_apply, norm_neg]; exact hs
  have hint : ∀ ω : TestFormOn U k, IntegrableOn
      (fun x => θ x * ξ x ((ω : EuclideanForm (Eucl P) k) x)) M
      (μHE[k] : Measure (Eucl P)) := by
    intro ω
    have hωc : Continuous (ω : EuclideanForm (Eucl P) k) := ContDiff.continuous ω.2.1.1
    have hωs : HasCompactSupport (ω : EuclideanForm (Eucl P) k) := ω.2.1.2
    obtain ⟨C, hC⟩ := hωc.bounded_above_of_compact_support hωs
    have hle : (μHE[k] : Measure (Eucl P)).restrict
        (M ∩ tsupport (ω : EuclideanForm (Eucl P) k)) ≤
        (μHE[k] : Measure (Eucl P)).restrict M :=
      Measure.restrict_mono Set.inter_subset_left le_rfl
    have hmeas : AEStronglyMeasurable (fun x => ξ x ((ω : EuclideanForm (Eucl P) k) x))
        ((μHE[k] : Measure (Eucl P)).restrict M) :=
      (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hT.aestronglyMeasurable.prodMk hωc.aestronglyMeasurable)
    have hK : IntegrableOn (fun x => θ x * ξ x ((ω : EuclideanForm (Eucl P) k) x))
        (M ∩ tsupport (ω : EuclideanForm (Eucl P) k)) (μHE[k] : Measure (Eucl P)) := by
      refine (hT.integrableOn _ hωs ω.2.2).mul_bdd (c := C) (hmeas.mono_measure hle) ?_
      filter_upwards [ae_mono hle hunit] with x hx
      exact (hx _).trans (hC x)
    refine hK.of_ae_sdiff_eq_zero hT.nullMeasurableSet
      (Filter.Eventually.of_forall fun x hx => ?_)
    have hx' : x ∉ tsupport (ω : EuclideanForm (Eucl P) k) := fun h => hx.2 ⟨hx.1, h⟩
    rw [image_eq_zero_of_notMem_tsupport hx', map_zero, mul_zero]
  obtain ⟨φ, hφs, hφb, hφlim⟩ : ∃ φ : ℕ → Eucl P → ℝ,
      (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (φ j)) ∧
      (∀ j x, ‖φ j x‖ ≤ 1) ∧ ∀ (g : Eucl P → ℝ) (x : Eucl P),
        Tendsto (fun j => φ j x * g x) atTop (𝓝 (A.indicator g x)) := by
    obtain ⟨f, hfA, hfs, hfr⟩ := hA.exists_contDiff_support_eq (n := ⊤)
    refine ⟨fun j x => Real.smoothTransition (j * f x), fun j =>
      Real.smoothTransition.contDiff.comp (contDiff_const.mul hfs), fun j x => ?_, fun g x => ?_⟩
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    by_cases hx : x ∈ A
    · have hfx : 0 < f x := by
        have hne : f x ≠ 0 := by rw [← Function.mem_support, hfA]; exact hx
        exact lt_of_le_of_ne (hfr ⟨x, rfl⟩).1 (Ne.symm hne)
      rw [Set.indicator_of_mem hx]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ⌈(f x)⁻¹⌉₊] with j hj
      rw [Real.smoothTransition.one_of_one_le, one_mul]
      calc (1 : ℝ) = (f x)⁻¹ * f x := (inv_mul_cancel₀ hfx.ne').symm
        _ ≤ j * f x :=
          mul_le_mul_of_nonneg_right ((Nat.le_ceil _).trans (by exact_mod_cast hj)) hfx.le
    · have hfx : f x = 0 := by rw [← Function.notMem_support, hfA]; exact hx
      rw [Set.indicator_of_notMem hx]
      simp only [hfx, mul_zero, Real.smoothTransition.zero, zero_mul]
      exact tendsto_const_nhds
  have hRτ : ∀ ω : TestFormOn U k, R ω = rectifiableCurrentIntegral k (M ∩ A) θ ξ ω := by
    intro ω
    have hωsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ω : EuclideanForm (Eucl P) k) := ω.2.1.1
    have hωcs : HasCompactSupport (ω : EuclideanForm (Eucl P) k) := ω.2.1.2
    have hωU : tsupport (ω : EuclideanForm (Eucl P) k) ⊆ U := ω.2.2
    have hcut : ∀ j : ℕ, ∃ ω' : TestFormOn U k, (ω' : EuclideanForm (Eucl P) k) =
        fun x => φ j x • (ω : EuclideanForm (Eucl P) k) x := by
      intro j
      have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun x => φ j x • (ω : EuclideanForm (Eucl P) k) x) := (hφs j).smul hωsm
      have hcs : HasCompactSupport (fun x => φ j x • (ω : EuclideanForm (Eucl P) k) x) :=
        hωcs.mono fun x hx h0 => hx (by simp only [h0, smul_zero])
      have hsU : tsupport (fun x => φ j x • (ω : EuclideanForm (Eucl P) k) x) ⊆ U :=
        (tsupport_smul_subset_right _ _).trans hωU
      exact ⟨⟨_, ⟨⟨hsm, hcs⟩, hsU⟩⟩, rfl⟩
    choose ωj hωj using hcut
    have hval : ∀ j x, (ωj j : EuclideanForm (Eucl P) k) x =
        φ j x • (ω : EuclideanForm (Eucl P) k) x := fun j x => congrFun (hωj j) x
    have h1 : Tendsto (fun j => X (ωj j)) atTop (𝓝 (R ω)) := by
      rw [hRv ω, ← integral_indicator hAm]
      have hX1 : (fun j => X (ωj j)) =
          fun j => ∫ x, v x ((ωj j : EuclideanForm (Eucl P) k) x) ∂μ :=
        funext fun j => (hrep (ωj j)).2
      rw [hX1]
      refine tendsto_integral_of_dominated_convergence
        (fun x => ‖v x ((ω : EuclideanForm (Eucl P) k) x)‖)
        (fun j => (hrep (ωj j)).1.aestronglyMeasurable) (hrep ω).1.norm
        (fun j => Filter.Eventually.of_forall fun x => ?_)
        (Filter.Eventually.of_forall fun x => ?_)
      · rw [hval, map_smul, smul_eq_mul, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hφb j x)
      · refine (hφlim (fun x => v x ((ω : EuclideanForm (Eucl P) k) x)) x).congr
          (fun j => ?_)
        rw [hval, map_smul, smul_eq_mul]
    have h2 : Tendsto (fun j => X (ωj j)) atTop (𝓝 (rectifiableCurrentIntegral k (M ∩ A) θ ξ ω)) := by
      have hX2 : (fun j => X (ωj j)) = fun j => ∫ x in M,
          θ x * ξ x ((ωj j : EuclideanForm (Eucl P) k) x) ∂(μHE[k] : Measure (Eucl P)) :=
        funext fun j => hXτ (ωj j)
      rw [hX2, rectifiableCurrentIntegral, ← setIntegral_indicator hAm]
      refine tendsto_integral_of_dominated_convergence
        (fun x => ‖θ x * ξ x ((ω : EuclideanForm (Eucl P) k) x)‖)
        (fun j => (hint (ωj j)).aestronglyMeasurable) (hint ω).norm
        (fun j => Filter.Eventually.of_forall fun x => ?_)
        (Filter.Eventually.of_forall fun x => ?_)
      · rw [hval, map_smul, smul_eq_mul, mul_left_comm, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hφb j x)
      · refine (hφlim (fun x => θ x * ξ x ((ω : EuclideanForm (Eucl P) k) x)) x).congr
          (fun j => ?_)
        rw [hval, map_smul, smul_eq_mul, mul_left_comm]
    exact tendsto_nhds_unique h1 h2
  have htan : ∀ x ∈ A, ∀ L : Submodule ℝ (Eucl P),
      HasWeightedApproximateTangentSpaceAt k M θ x L →
        HasWeightedApproximateTangentSpaceAt k (M ∩ A) θ x L := by
    intro x hxA L hL
    refine ⟨hL.1, fun g => (hL.2 g).congr' ?_⟩
    obtain ⟨ρ, hρ, hgρ⟩ := g.hasCompactSupport.exists_pos_le_norm
    obtain ⟨δ, hδ, hδA⟩ := Metric.isOpen_iff.mp hA x hxA
    filter_upwards [Ioo_mem_nhdsGT (div_pos hδ hρ)] with r hr
    obtain ⟨hr0, hrρ⟩ := hr
    have hcont : Continuous fun y : Eucl P => x + r • y :=
      continuous_const.add (continuous_const_smul r)
    set W : Set (Eucl P) := (fun y => x + r • y) ⁻¹' A with hW
    have hWm : MeasurableSet W := (hA.preimage hcont).measurableSet
    have hvan : ∀ y, y ∉ W → g y * θ (x + r • y) = 0 := by
      intro y hy
      have hgy : g y = 0 := by
        apply hgρ
        have h1 : x + r • y ∉ ball x δ := fun h => hy (hδA h)
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hr0, not_lt] at h1
        rw [lt_div_iff₀ hρ] at hrρ
        exact le_of_lt (lt_of_mul_lt_mul_left (hrρ.trans_le h1) hr0.le)
      rw [hgy, zero_mul]
    have hcutW : ∀ S : Set (Eucl P),
        ∫ y in blowUp x r '' S, g y * θ (x + r • y) ∂(μHE[k] : Measure (Eucl P)) =
          ∫ y in W ∩ blowUp x r '' S, g y * θ (x + r • y) ∂(μHE[k] : Measure (Eucl P)) := by
      intro S
      rw [← Measure.restrict_restrict hWm, setIntegral_eq_integral_of_forall_compl_eq_zero hvan]
    have hset : W ∩ blowUp x r '' M = W ∩ blowUp x r '' (M ∩ A) := by
      ext y
      constructor
      · rintro ⟨hyW, z, hzM, rfl⟩
        refine ⟨hyW, z, ⟨hzM, ?_⟩, rfl⟩
        have hz : x + r • blowUp x r z = z := by
          simp only [blowUp, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, add_sub_cancel]
        have hzW : x + r • blowUp x r z ∈ A := hyW
        rwa [hz] at hzW
      · rintro ⟨hyW, z, ⟨hzM, -⟩, rfl⟩
        exact ⟨hyW, z, hzM, rfl⟩
    rw [hcutW M, hcutW (M ∩ A), hset]
  refine ⟨M ∩ A, θ, ξ, ⟨Set.inter_subset_left.trans hT.subset,
    hT.nullMeasurableSet.inter hAm.nullMeasurableSet,
    hT.countablyRectifiable.mono Set.inter_subset_left,
    fun x hx => hT.pos x hx.1,
    fun K hK hKU => (hT.integrableOn K hK hKU).mono_set
      (Set.inter_subset_inter_left K Set.inter_subset_left),
    hT.aestronglyMeasurable.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl),
    ?_⟩, fun x hx => hθN x hx.1, hRτ⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hT.orients,
    ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right (ae_restrict_mem hAm)]
    with x hx hxA
  obtain ⟨τ, hτ, hτL, hξ⟩ := hx
  exact ⟨τ, hτ, htan x hxA _ hτL, hξ⟩

private theorem exists_restriction_boundary_eq_of_isSlice : ∀ (P m : ℕ) (U : Set (Eucl P)) (T : CurrentOn U (m + 1)) (f : Eucl P → ℝ) (t : ℝ) (S : CurrentOn U m), IsOpen U → T.boundary = 0 → IsSlice T f t S → ∃ A : CurrentOn U (m + 1), IsRestriction T {x | x ∈ U ∧ f x < t} A ∧ A.boundary = S := by
  intro P m U T f t S hU hT hSl
  obtain ⟨A, B, hA, ⟨hmeas, μ, v, hrep, hB⟩, hS⟩ := hSl
  have hB0 : ∀ ω : TestFormOn U m, B ω = 0 := by
    intro ω
    have hae : ∀ᵐ x ∂μ, x ∈ U → v x ((ω : EuclideanForm (Eucl P) m) x) = 0 := by
      refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        ((hrep ω).1.locallyIntegrable.locallyIntegrableOn U) (fun g hg hgc hgU => ?_)
      let gω : TestFormOn U m := ⟨fun x => g x • (ω : EuclideanForm (Eucl P) m) x,
        ⟨hg.smul ω.property.1.1, hgc.smul_right⟩,
        (tsupport_smul_subset_left _ _).trans hgU⟩
      calc ∫ x, g x • v x ((ω : EuclideanForm (Eucl P) m) x) ∂μ
          = ∫ x, v x ((gω : EuclideanForm (Eucl P) m) x) ∂μ := by
            congr 1
            funext x
            exact (map_smul (v x) (g x) _).symm
        _ = T.boundary gω := ((hrep gω).2).symm
        _ = 0 := by rw [hT, CurrentOn.zero_apply]
    rw [hB ω]
    exact integral_eq_zero_of_ae
      ((ae_restrict_iff' hmeas).2 (hae.mono fun x hx hxA => hx hxA.1))
  refine ⟨A, hA, CurrentOn.ext fun ω => ?_⟩
  rw [hS ω, hB0 ω, sub_zero]

private theorem massOn_le_of_isRestriction : ∀ (P k : ℕ) (U W A : Set (Eucl P)) (X S : CurrentOn U k), IsOpen U → IsCompactlyContainedOpen W U → IsRestriction X A S → S.massOn W ≤ X.massOn W := by
  intro P k U W A X S _ _ hR
  obtain ⟨hA, μ, v, hrep, hS⟩ := hR
  have hsmul : ∀ (t : ℝ) (α : Covector (Eucl P) k),
      euclideanCovectorNorm (t • α) = |t| * euclideanCovectorNorm α := by
    intro t α
    unfold euclideanCovectorNorm
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg t), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs
    · simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_pow]
    · simp
  apply sSup_le
  rintro r ⟨ω, hω, rfl⟩
  set f : Eucl P → ℝ := fun x => v x ((ω : EuclideanForm (Eucl P) k) x)
  have hfi : Integrable f μ := (hrep ω).1
  set ν : Measure (Eucl P) := μ.withDensity (fun x => ‖f x‖ₑ) with hν_def
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity hfi.2.ne
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (ε : ℝ≥0∞) / 2 ≠ 0 := by simp [hε.ne']
  obtain ⟨F, hFA, hFc, hνF⟩ := hA.exists_isClosed_sdiff_lt (μ := ν) (measure_ne_top ν A) hε2
  obtain ⟨G, hAG, hGo, -, hνG⟩ := hA.exists_isOpen_sdiff_lt (μ := ν) (measure_ne_top ν A) hε2
  obtain ⟨ψ, hψs, hψr, hψsupp, hψ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hGo hFc (hFA.trans hAG)
  have hω_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ω : EuclideanForm (Eucl P) k) :=
    ω.2.1.1
  have hω_cpt : HasCompactSupport (ω : EuclideanForm (Eucl P) k) := ω.2.1.2
  let ω' : TestFormOn U k := ⟨fun x => ψ x • (ω : EuclideanForm (Eucl P) k) x,
    ⟨hψs.smul hω_smooth, HasCompactSupport.smul_left (f := ψ) hω_cpt⟩,
    (tsupport_smul_subset_right _ _).trans ω.2.2⟩
  have hω' : ω' ∈ massAdmissibleOn U k W := by
    refine ⟨(tsupport_smul_subset_right _ _).trans hω.1, fun x => ?_⟩
    change euclideanCovectorNorm (ψ x • (ω : EuclideanForm (Eucl P) k) x) ≤ 1
    have h0 := hψr ⟨x, rfl⟩
    rw [hsmul, abs_of_nonneg h0.1]
    calc ψ x * euclideanCovectorNorm ((ω : EuclideanForm (Eucl P) k) x) ≤ 1 * 1 :=
          mul_le_mul h0.2 (hω.2 x) (euclideanCovectorNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hω'f : ∀ x, v x ((ω' : EuclideanForm (Eucl P) k) x) = ψ x * f x := by
    intro x
    change v x (ψ x • (ω : EuclideanForm (Eucl P) k) x) = ψ x * f x
    rw [map_smul, smul_eq_mul]
  have hψf : Integrable (fun x => ψ x * f x) μ := by
    simpa only [hω'f] using (hrep ω').1
  have hXω' : X ω' = ∫ x, ψ x * f x ∂μ := by
    simpa only [hω'f] using (hrep ω').2
  have hGF : MeasurableSet (G \ F) := hGo.measurableSet.diff hFc.measurableSet
  have hpt : ∀ x, A.indicator f x - ψ x * f x ≤ (G \ F).indicator (fun x => |f x|) x := by
    intro x
    have h0 := hψr ⟨x, rfl⟩
    have hnn : 0 ≤ (G \ F).indicator (fun x => |f x|) x :=
      Set.indicator_nonneg (fun _ _ => abs_nonneg _) x
    by_cases hxF : x ∈ F
    · rw [Set.indicator_of_mem (hFA hxF), (hψ1 x).1 hxF, one_mul, sub_self]
      exact hnn
    · by_cases hxG : x ∈ G
      · rw [Set.indicator_of_mem (show x ∈ G \ F from ⟨hxG, hxF⟩)]
        by_cases hxA : x ∈ A
        · rw [Set.indicator_of_mem hxA]
          nlinarith [le_abs_self (f x), abs_nonneg (f x), h0.1, h0.2]
        · rw [Set.indicator_of_notMem hxA]
          nlinarith [neg_abs_le (f x), abs_nonneg (f x), h0.1, h0.2]
      · have hψ0 : ψ x = 0 := by
          by_contra h
          exact hxG (hψsupp ▸ (Function.mem_support.mpr h))
        rw [Set.indicator_of_notMem (fun h => hxG (hAG h)), hψ0, zero_mul, sub_zero]
        exact hnn
  have hνGF : ν (G \ F) < ε := by
    calc ν (G \ F) ≤ ν ((G \ A) ∪ (A \ F)) := measure_mono fun x hx => by
          by_cases hxA : x ∈ A
          · exact Or.inr ⟨hxA, hx.2⟩
          · exact Or.inl ⟨hx.1, hxA⟩
      _ ≤ ν (G \ A) + ν (A \ F) := measure_union_le _ _
      _ < (ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2 := ENNReal.add_lt_add hνG hνF
      _ = ε := ENNReal.add_halves _
  have hint : ∫ x in G \ F, |f x| ∂μ ≤ ε := by
    have h1 : ∫ x in G \ F, |f x| ∂μ = (ν (G \ F)).toReal := by
      rw [hν_def, withDensity_apply _ hGF]
      simp_rw [← Real.norm_eq_abs]
      exact integral_norm_eq_lintegral_enorm hfi.aestronglyMeasurable.restrict
    rw [h1]
    simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hνGF.le
  have hest : S ω ≤ X ω' + ε := by
    have hdiff : S ω - X ω' = ∫ x, (A.indicator f x - ψ x * f x) ∂μ := by
      rw [hS ω, hXω', integral_sub (hfi.indicator hA) hψf, integral_indicator hA]
    have hle : ∫ x, (A.indicator f x - ψ x * f x) ∂μ ≤
        ∫ x, (G \ F).indicator (fun x => |f x|) x ∂μ :=
      integral_mono ((hfi.indicator hA).sub hψf) (hfi.abs.indicator hGF) hpt
    rw [integral_indicator hGF] at hle
    linarith
  calc ENNReal.ofReal (S ω) ≤ ENNReal.ofReal (X ω' + ε) := ENNReal.ofReal_le_ofReal hest
    _ ≤ ENNReal.ofReal (X ω') + ENNReal.ofReal ε := ENNReal.ofReal_add_le
    _ = ENNReal.ofReal (X ω') + ε := by rw [ENNReal.ofReal_coe_nnreal]
    _ ≤ X.massOn W + ε := by gcongr; exact X.le_massOn hω'

private theorem massMeasure_ball : ∀ (P n : ℕ) (T : CurrentOn (univ : Set (Eucl P)) n) (μ : Measure (Eucl P)), IsMassMeasure T μ → μ univ ≤ T.mass ∧ ∀ (x : Eucl P) (r : ℝ), μ (ball x r) = T.massOn (ball x r) := by
  intro P n T μ hμ
  have hball : ∀ (x : Eucl P) (r : ℝ), μ (ball x r) = T.massOn (ball x r) := fun x r =>
    hμ.2 _ ⟨isOpen_ball, (isCompact_closedBall x r).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall, subset_univ _⟩
  refine ⟨?_, hball⟩
  calc μ univ = μ (⋃ k : ℕ, ball (0 : Eucl P) k) := by rw [iUnion_ball_nat]
    _ = ⨆ k : ℕ, μ (ball (0 : Eucl P) k) :=
      Monotone.measure_iUnion fun _ _ hk => ball_subset_ball (Nat.cast_le.2 hk)
    _ ≤ T.mass := iSup_le fun k => (hball 0 k).trans_le (T.massOn_mono (subset_univ _))

private theorem exists_measure_ball_eq_massOn : ∀ (P n : ℕ) (T : CurrentOn (univ : Set (Eucl P)) n), T.mass < ∞ → ∃ μ : Measure (Eucl P), μ univ ≤ T.mass ∧ ∀ (x : Eucl P) (r : ℝ), μ (ball x r) = T.massOn (ball x r) := by
  intro P n T hT
  have hloc : ∀ W, IsCompactlyContainedOpen W (univ : Set (Eucl P)) → T.massOn W < ∞ :=
    fun W _ => (T.massOn_mono (subset_univ W)).trans_lt hT
  obtain ⟨μ, hμ, -, -⟩ := exists_isMassMeasure_and_isRestriction P n univ isOpen_univ T hloc
  exact ⟨μ, massMeasure_ball P n T μ hμ⟩

private theorem exists_weakly_converging_subseq_closedBall : ∀ (P R : ℕ) (μ : ℕ → Measure (Eucl P)), (⨆ j, μ j univ) < ∞ → ∃ (χ : ℕ → ℕ) (ν : Measure (Eucl P)), StrictMono χ ∧ ν univ < ∞ ∧ ∀ F : Set (Eucl P), IsClosed F → F ⊆ closedBall 0 (R : ℝ) → limsup (fun i => μ (χ i) F) atTop ≤ ν F := by
  intro P R μ hμ
  obtain ⟨uf, huf⟩ : ∃ uf : Ultrafilter ℕ, (uf : Filter ℕ) ≤ atTop :=
    ⟨Ultrafilter.of atTop, Ultrafilter.of_le atTop⟩
  have hex : ∀ A : Set (Eucl P), ∃ a : ℝ≥0∞, Tendsto (fun j => μ j A) uf (𝓝 a) := by
    intro A
    obtain ⟨a, -, ha⟩ := isCompact_univ.ultrafilter_le_nhds (uf.map fun j => μ j A) (by simp)
    exact ⟨a, by rwa [Ultrafilter.coe_map] at ha⟩
  choose lam hlam using hex
  have hle : ∀ A, lam A ≤ ⨆ j, μ j univ := fun A =>
    le_of_tendsto' (hlam A) fun j =>
      (measure_mono (subset_univ A)).trans (le_iSup (fun j => μ j univ) j)
  have hne : ∀ A, lam A ≠ ∞ := fun A => ((hle A).trans_lt hμ).ne
  have hmono : ∀ A B : Set (Eucl P), A ⊆ B → lam A ≤ lam B := fun A B h =>
    le_of_tendsto_of_tendsto' (hlam A) (hlam B) fun j => measure_mono h
  obtain ⟨c, hc⟩ : ∃ c : Content (Eucl P), ∀ K : TopologicalSpace.Compacts (Eucl P),
      c K = lam K := by
    refine ⟨{ toFun := fun K => (lam K).toNNReal
              mono' := fun K₁ K₂ h => ENNReal.toNNReal_mono (hne _) (hmono _ _ h)
              sup_disjoint' := fun K₁ K₂ hd _ h₂ => ?_
              sup_le' := fun K₁ K₂ => ?_ }, fun K => ENNReal.coe_toNNReal (hne _)⟩
    · have h := tendsto_nhds_unique (hlam ((K₁ : Set (Eucl P)) ∪ K₂))
        (((hlam K₁).add (hlam K₂)).congr fun j => (measure_union hd h₂.measurableSet).symm)
      change (lam ↑(K₁ ⊔ K₂)).toNNReal = (lam K₁).toNNReal + (lam K₂).toNNReal
      rw [TopologicalSpace.Compacts.coe_sup, h, ENNReal.toNNReal_add (hne _) (hne _)]
    · rw [TopologicalSpace.Compacts.coe_sup, ← ENNReal.toNNReal_add (hne _) (hne _)]
      exact ENNReal.toNNReal_mono (ENNReal.add_ne_top.2 ⟨hne _, hne _⟩)
        (le_of_tendsto_of_tendsto' (hlam _) ((hlam K₁).add (hlam K₂)) fun j =>
          measure_union_le _ _)
  have hν : c.measure univ ≤ ⨆ j, μ j univ := by
    rw [c.measure_apply MeasurableSet.univ, c.outerMeasure_of_isOpen univ isOpen_univ]
    exact iSup₂_le fun K _ => (hc K).trans_le (hle K)
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Eucl P)
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset (ℕ × ℕ))
  obtain ⟨C, hC⟩ : ∃ C : ℕ → Set (Eucl P),
      ∀ k, C k = ⋃ p ∈ e k, closedBall (d p.1) (1 / ((p.2 : ℝ) + 1)) := ⟨_, fun _ => rfl⟩
  have hCc : ∀ k, IsCompact (C k) := fun k => by
    rw [hC]
    exact (e k).isCompact_biUnion fun p _ => isCompact_closedBall _ _
  have hfreq : ∀ n : ℕ, ∃ᶠ j in atTop,
      ∀ k ∈ Finset.range (n + 1), μ j (C k) < lam (C k) + (n : ℝ≥0∞)⁻¹ := by
    intro n
    refine (Filter.Eventually.frequently ?_).filter_mono huf
    refine (Filter.eventually_all_finset _).2 fun k _ => (hlam (C k)).eventually_lt_const ?_
    exact ENNReal.lt_add_right (hne _) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
  obtain ⟨χ, hχ, hχC⟩ := Filter.extraction_forall_of_frequently hfreq
  have hlimC : ∀ k, limsup (fun i => μ (χ i) (C k)) atTop ≤ lam (C k) := by
    intro k
    have h1 : Tendsto (fun n : ℕ => lam (C k) + (n : ℝ≥0∞)⁻¹) atTop (𝓝 (lam (C k))) := by
      simpa only [add_zero] using
        (tendsto_const_nhds (x := lam (C k))).add ENNReal.tendsto_inv_nat_nhds_zero
    calc limsup (fun i => μ (χ i) (C k)) atTop
        ≤ limsup (fun n : ℕ => lam (C k) + (n : ℝ≥0∞)⁻¹) atTop :=
          limsup_le_limsup (eventually_atTop.2 ⟨k, fun n hn =>
            (hχC n k (Finset.mem_range.2 (Nat.lt_succ_of_le hn))).le⟩)
      _ = lam (C k) := h1.limsup_eq
  refine ⟨χ, c.measure, hχ, hν.trans_lt hμ, fun F hF hFK => ?_⟩
  have hFc : IsCompact F := (isCompact_closedBall 0 (R : ℝ)).of_isClosed_subset hF hFK
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hFfin => ?_
  obtain ⟨G, hFG, hGo, hGν⟩ := Set.exists_isOpen_lt_of_lt F (c.measure F + ε)
    (ENNReal.lt_add_right hFfin.ne (ENNReal.coe_ne_zero.2 hε.ne'))
  obtain ⟨k, hFC, hCG⟩ : ∃ k, F ⊆ C k ∧ C k ⊆ G := by
    have hcov : F ⊆ ⋃ p ∈ {p : ℕ × ℕ | closedBall (d p.1) (1 / ((p.2 : ℝ) + 1)) ⊆ G},
        ball (d p.1) (1 / ((p.2 : ℝ) + 1)) := by
      intro x hx
      obtain ⟨r, hr, hrG⟩ := Metric.isOpen_iff.1 hGo x (hFG hx)
      obtain ⟨b, hb⟩ := exists_nat_one_div_lt (half_pos hr)
      obtain ⟨a, ha⟩ := hd.exists_dist_lt x (Nat.one_div_pos_of_nat (n := b))
      refine mem_iUnion₂.2 ⟨(a, b), fun y hy => hrG ?_, ha⟩
      have hy' : dist y (d a) ≤ 1 / ((b : ℝ) + 1) := hy
      have h3 := dist_triangle y (d a) x
      rw [dist_comm (d a) x] at h3
      rw [mem_ball]
      linarith
    obtain ⟨T, hTsub, hTfin, hFT⟩ := hFc.elim_finite_subcover_image (fun p _ => isOpen_ball) hcov
    obtain ⟨k, hk⟩ := he hTfin.toFinset
    refine ⟨k, fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨p, hpT, hxp⟩ := mem_iUnion₂.1 (hFT hx)
      rw [hC, hk]
      exact mem_iUnion₂.2 ⟨p, hTfin.mem_toFinset.2 hpT, ball_subset_closedBall hxp⟩
    · rw [hC, hk] at hy
      obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy
      exact hTsub (hTfin.mem_toFinset.1 hp) hyp
  calc limsup (fun i => μ (χ i) F) atTop ≤ limsup (fun i => μ (χ i) (C k)) atTop :=
        limsup_le_limsup (Eventually.of_forall fun i => measure_mono hFC)
    _ ≤ lam (C k) := hlimC k
    _ = c ⟨C k, hCc k⟩ := (hc ⟨C k, hCc k⟩).symm
    _ ≤ c.outerMeasure (C k) := c.le_outerMeasure_compacts ⟨C k, hCc k⟩
    _ = c.measure (C k) := (c.measure_apply (hCc k).measurableSet).symm
    _ ≤ c.measure G := measure_mono hCG
    _ ≤ c.measure F + ε := hGν.le

private theorem exists_diagonal_weakly_converging_subseq : ∀ (P : ℕ) (μ : ℕ → Measure (Eucl P)), (⨆ j, μ j univ) < ∞ → ∃ (φ : ℕ → ℕ) (ν : ℕ → Measure (Eucl P)), StrictMono φ ∧ (∀ R, ν R univ < ∞) ∧ ∀ (R : ℕ) (F : Set (Eucl P)), IsClosed F → F ⊆ closedBall 0 (R : ℝ) → limsup (fun j => μ (φ j) F) atTop ≤ ν R F := by
  intro P μ hμ
  have hb : ∀ ψ : ℕ → ℕ, (⨆ i, μ (ψ i) univ) < ∞ := fun ψ =>
    lt_of_le_of_lt (iSup_le fun i => le_iSup (fun j => μ j univ) (ψ i)) hμ
  choose χ ν hχ hνfin hν using fun (R : ℕ) (ψ : ℕ → ℕ) =>
    exists_weakly_converging_subseq_closedBall P R (fun i => μ (ψ i)) (hb ψ)
  obtain ⟨p, hp0, hpS⟩ : ∃ p : ℕ → ℕ → ℕ, p 0 = id ∧ ∀ R, p (R + 1) = p R ∘ χ R (p R) :=
    ⟨fun R => Nat.rec (motive := fun _ => ℕ → ℕ) id (fun R q => q ∘ χ R q) R, rfl, fun _ => rfl⟩
  have hp : ∀ R, StrictMono (p R) := by
    intro R
    induction R with
    | zero => rw [hp0]; exact strictMono_id
    | succ R ih => rw [hpS]; exact ih.comp (hχ R (p R))
  have htail : ∀ R d, ∃ g : ℕ → ℕ, StrictMono g ∧ p (R + 1 + d) = p (R + 1) ∘ g := by
    intro R d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨g, hg, hpg⟩ := ih
      refine ⟨g ∘ χ (R + 1 + d) (p (R + 1 + d)), hg.comp (hχ _ _), ?_⟩
      rw [← add_assoc, hpS, hpg, Function.comp_assoc]
  have hφ : StrictMono fun j => p (j + 1) j := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    change p (j + 1) j < p (j + 1 + 1) (j + 1)
    rw [hpS (j + 1)]
    exact hp (j + 1) ((Nat.lt_add_one j).trans_le ((hχ (j + 1) (p (j + 1))).id_le (j + 1)))
  have hsub : ∀ R j, R ≤ j → ∃ i, j ≤ i ∧ p (j + 1) j = p (R + 1) i := by
    intro R j hRj
    obtain ⟨g, hg, hpg⟩ := htail R (j - R)
    rw [show R + 1 + (j - R) = j + 1 by omega] at hpg
    exact ⟨g j, hg.id_le j, congrFun hpg j⟩
  refine ⟨fun j => p (j + 1) j, fun R => ν R (p R), hφ, fun R => hνfin R (p R),
    fun R F hF hFR => ?_⟩
  calc limsup (fun j => μ (p (j + 1) j) F) atTop
      ≤ limsup (fun i => μ (p (R + 1) i) F) atTop := by
        rw [limsup_eq_iInf_iSup_of_nat, limsup_eq_iInf_iSup_of_nat]
        refine le_iInf fun N => iInf_le_of_le (max N R) (iSup₂_le fun j hj => ?_)
        obtain ⟨i, hji, hi⟩ := hsub R j (le_of_max_le_right hj)
        rw [hi]
        exact le_iSup₂_of_le i ((le_of_max_le_left hj).trans hji) le_rfl
    _ ≤ ν R (p R) F := by
        rw [hpS]
        exact hν R (p R) F hF hFR

private theorem ae_closedBall_growth : ∀ (P n : ℕ) (ν : Measure (Eucl P)), ν univ < ∞ → ∀ᵐ x ∂(μHE[n] : Measure (Eucl P)), ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Ioo (0 : ℝ) r₀, ν (closedBall x r) < ENNReal.ofReal (C * r ^ n) := by
  intro P n ν hν
  obtain ⟨ω, hω⟩ : ∃ ω, realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) = ω := ⟨_, rfl⟩
  have hω0 : ω ≠ 0 :=
    hω ▸ (realUnitBallVolume_pos (Nat.cast_nonneg n)).ne'
  have hωtop : ω ≠ ∞ := hω ▸ realUnitBallVolume_ne_top _ _
  obtain ⟨A, hA⟩ : ∃ A : Set (Eucl P),
      A = {x | ¬dimensionalUpperDensity ν.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x < ∞} := ⟨_, rfl⟩
  have hH : (μH[(n : ℝ)] : Measure (Eucl P)) A = 0 := by
    by_contra hne
    obtain ⟨M, hM⟩ := ENNReal.exists_nat_mul_gt (mul_ne_zero hω0 hne)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hν.ne :
        (10 : ℝ≥0∞) ^ n * ν univ ≠ ∞)
    refine (not_le.mpr hM) ?_
    rcases Nat.eq_zero_or_pos M with rfl | hM0
    · simp
    have hHA : (μH[(n : ℝ)] : Measure (Eucl P)) A = ⨆ (δ : ℝ≥0∞) (_ : 0 < δ),
        OuterMeasure.mkMetric'.pre (fun s : Set (Eucl P) => ediam s ^ (n : ℝ)) δ A := by
      rw [← Measure.toOuterMeasure_apply, Measure.hausdorffMeasure,
        Measure.mkMetric_toOuterMeasure, OuterMeasure.mkMetric, OuterMeasure.mkMetric',
        OuterMeasure.iSup_apply]
      simp only [OuterMeasure.iSup_apply]
    rw [hHA, ENNReal.mul_iSup, ENNReal.mul_iSup]
    refine iSup_le fun δ => ?_
    rw [ENNReal.mul_iSup, ENNReal.mul_iSup]
    refine iSup_le fun hδ => ?_
    obtain ⟨R, -, hR0, hRδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
    have hR : 0 < R := ENNReal.ofReal_pos.mp hR0
    let B : Set (Eucl P × ℝ) := {b | b.1 ∈ A ∧ 0 < b.2 ∧ b.2 < R / 10 ∧
      (M : ℝ≥0∞) * (ω * ENNReal.ofReal b.2 ^ (n : ℝ)) ≤ ν (closedBall b.1 b.2)}
    have hfine : ∀ x ∈ A, ∃ r, (x, r) ∈ B := by
      intro x hx
      have hMx : (M : ℝ≥0∞) < dimensionalUpperDensity ν.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x := by
        rw [hA, mem_ofPred_eq, not_lt_top_iff] at hx
        rw [hx]
        exact ENNReal.natCast_lt_top M
      obtain ⟨r, hqr, hr⟩ := ((frequently_lt_of_lt_limsup (by isBoundedDefault) hMx).and_eventually
        (Ioo_mem_nhdsGT (show (0 : ℝ) < R / 10 by positivity))).exists
      have hnorm0 : ω * ENNReal.ofReal r ^ (n : ℝ) ≠ 0 :=
        mul_ne_zero hω0 (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hr.1) ENNReal.ofReal_ne_top).ne'
      have hnormtop : ω * ENNReal.ofReal r ^ (n : ℝ) ≠ ∞ :=
        ENNReal.mul_ne_top hωtop
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      rw [dimensionalDensityQuotient, hω, univ_inter,
        Measure.toOuterMeasure_apply] at hqr
      exact ⟨r, hx, hr.1, hr.2,
        ((ENNReal.lt_div_iff_mul_lt (Or.inl hnorm0) (Or.inl hnormtop)).mp hqr).le⟩
    obtain ⟨D, hDB, hdisj, hcover⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall B Prod.fst Prod.snd
        (R / 10) (fun b hb => hb.2.2.1.le) 5 (by norm_num)
    have hdisj' : Pairwise (fun i j : D =>
        Disjoint (closedBall i.val.1 i.val.2) (closedBall j.val.1 j.val.2)) :=
      fun i j hij => hdisj i.property j.property (Subtype.coe_ne_coe.mpr hij)
    have hpos : ∀ b : D, 0 < ν (closedBall b.val.1 b.val.2) := by
      intro b
      have hb := hDB b.property
      exact (pos_iff_ne_zero.mpr (mul_ne_zero (by exact_mod_cast hM0.ne') (mul_ne_zero hω0
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hb.2.1) ENNReal.ofReal_ne_top).ne'))).trans_le
        hb.2.2.2
    have hcount := ν.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top
      (fun b : D => measurableSet_closedBall) hdisj'
      (ne_top_of_le_ne_top hν.ne (measure_mono (subset_univ _)))
    have hDc : Countable D := countable_univ_iff.mp (by simpa only [hpos, ofPred_true] using hcount)
    have hsum : (M : ℝ≥0∞) * ∑' b : D, ω * ENNReal.ofReal b.val.2 ^ (n : ℝ) ≤ ν univ := by
      rw [← ENNReal.tsum_mul_left]
      calc
        ∑' b : D, (M : ℝ≥0∞) * (ω * ENNReal.ofReal b.val.2 ^ (n : ℝ)) ≤
            ∑' b : D, ν (closedBall b.val.1 b.val.2) :=
          ENNReal.tsum_le_tsum fun b => (hDB b.property).2.2.2
        _ = ν (⋃ b : D, closedBall b.val.1 b.val.2) :=
          (measure_iUnion hdisj' (fun _ => measurableSet_closedBall)).symm
        _ ≤ ν univ := measure_mono (subset_univ _)
    have hAcov : A ⊆ ⋃ b : D, closedBall b.val.1 (5 * b.val.2) := by
      intro x hx
      obtain ⟨r, hr⟩ := hfine x hx
      obtain ⟨b, hbD, hsub⟩ := hcover (x, r) hr
      exact mem_iUnion.mpr ⟨⟨b, hbD⟩, hsub (mem_closedBall_self hr.2.1.le)⟩
    set η := OuterMeasure.mkMetric'.pre (fun s : Set (Eucl P) => ediam s ^ (n : ℝ)) δ
    have hlarge : ∀ b : D, η (closedBall b.val.1 (5 * b.val.2)) ≤
        10 ^ n * ENNReal.ofReal b.val.2 ^ (n : ℝ) := by
      intro b
      have hb := hDB b.property
      have hdiam : ediam (closedBall b.val.1 (5 * b.val.2)) ≤ ENNReal.ofReal (10 * b.val.2) :=
        ediam_le_of_forall_dist_le fun y hy z hz => by
          have hy' := mem_closedBall.mp hy
          have hz' := mem_closedBall.mp hz
          linarith [dist_triangle_right y z b.val.1]
      calc
        η (closedBall b.val.1 (5 * b.val.2)) ≤
            ediam (closedBall b.val.1 (5 * b.val.2)) ^ (n : ℝ) :=
          OuterMeasure.mkMetric'.pre_le (hdiam.trans
            ((ENNReal.ofReal_le_ofReal (by linarith [hb.2.2.1])).trans hRδ.le))
        _ ≤ ENNReal.ofReal (10 * b.val.2) ^ (n : ℝ) := by gcongr
        _ = 10 ^ n * ENNReal.ofReal b.val.2 ^ (n : ℝ) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.rpow_natCast, ENNReal.ofReal_ofNat]
    calc
      (M : ℝ≥0∞) * (ω * η A) ≤
          (M : ℝ≥0∞) * (ω * ∑' b : D, 10 ^ n * ENNReal.ofReal b.val.2 ^ (n : ℝ)) := by
        gcongr
        calc
          η A ≤ η (⋃ b : D, closedBall b.val.1 (5 * b.val.2)) := measure_mono hAcov
          _ ≤ ∑' b : D, η (closedBall b.val.1 (5 * b.val.2)) := measure_iUnion_le _
          _ ≤ _ := ENNReal.tsum_le_tsum hlarge
      _ = 10 ^ n * ((M : ℝ≥0∞) * ∑' b : D, ω * ENNReal.ofReal b.val.2 ^ (n : ℝ)) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        ring
      _ ≤ 10 ^ n * ν univ := by gcongr
  have hHE : (μHE[n] : Measure (Eucl P)) A = 0 := by
    rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, hH, smul_zero]
  have hae : ∀ᵐ x ∂(μHE[n] : Measure (Eucl P)),
      dimensionalUpperDensity ν.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x < ∞ := by
    rw [ae_iff, ← hA]
    exact hHE
  filter_upwards [hae] with x hx
  set b : ℝ≥0∞ := dimensionalUpperDensity ν.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x + 1 with hb
  have hb_top : b ≠ ∞ := ENNReal.add_ne_top.2 ⟨hx.ne, ENNReal.one_ne_top⟩
  have hΘb : dimensionalUpperDensity ν.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x < b :=
    ENNReal.lt_add_right hx.ne one_ne_zero
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      dimensionalDensityQuotient ν.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x r
        < b :=
    eventually_lt_of_limsup_lt hΘb
  obtain ⟨r₀, hr₀, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  refine ⟨b.toReal * ω.toReal, r₀, hr₀, ?_⟩
  intro r hr
  have hq := hsub hr
  simp only [mem_ofPred_eq, dimensionalDensityQuotient, univ_inter,
    Measure.coe_toOuterMeasure, hω] at hq
  rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow hr.1.le] at hq
  have hd0 : ω * ENNReal.ofReal (r ^ n) ≠ 0 :=
    mul_ne_zero hω0 (ENNReal.ofReal_pos.2 (pow_pos hr.1 n)).ne'
  have hdtop : ω * ENNReal.ofReal (r ^ n) ≠ ∞ := ENNReal.mul_ne_top hωtop ENNReal.ofReal_ne_top
  rw [ENNReal.div_lt_iff (Or.inl hd0) (Or.inl hdtop)] at hq
  rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hb_top,
    ENNReal.ofReal_toReal hωtop, mul_assoc]
  exact hq

private theorem exists_subseq_ae_massOn_ball_le : ∀ (P n : ℕ) (Tj : ℕ → CurrentOn (univ : Set (Eucl P)) n), (⨆ j, (Tj j).mass) < ∞ → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂(μHE[n] : Measure (Eucl P)), ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Ioo (0 : ℝ) r₀, ∀ᶠ j in atTop, (Tj (φ j)).massOn (ball x r) ≤ ENNReal.ofReal (C * r ^ n) := by
  intro P n Tj hTj
  choose μ hμ_univ hμ_ball using fun j => exists_measure_ball_eq_massOn P n (Tj j)
    ((le_iSup (fun j => (Tj j).mass) j).trans_lt hTj)
  obtain ⟨φ, ν, hφ, hν_fin, hν⟩ :=
    exists_diagonal_weakly_converging_subseq P μ ((iSup_mono hμ_univ).trans_lt hTj)
  refine ⟨φ, hφ, ?_⟩
  have hgrowth : ∀ᵐ x ∂(μHE[n] : Measure (Eucl P)), ∀ R : ℕ, ∃ C r₀ : ℝ, 0 < r₀ ∧
      ∀ r ∈ Ioo (0 : ℝ) r₀, ν R (closedBall x r) < ENNReal.ofReal (C * r ^ n) :=
    ae_all_iff.2 fun R => ae_closedBall_growth P n (ν R) (hν_fin R)
  filter_upwards [hgrowth] with x hx
  obtain ⟨C, r₁, hr₁, hC⟩ := hx (⌈‖x‖⌉₊ + 1)
  refine ⟨C, min r₁ 1, lt_min hr₁ one_pos, fun r hr => ?_⟩
  have hsub : closedBall x r ⊆ closedBall (0 : Eucl P) ((⌈‖x‖⌉₊ + 1 : ℕ) : ℝ) := by
    refine closedBall_subset_closedBall' ?_
    have hx_le : ‖x‖ ≤ ⌈‖x‖⌉₊ := Nat.le_ceil ‖x‖
    have hr_lt : r < 1 := hr.2.trans_le (min_le_right r₁ 1)
    rw [dist_zero_right]
    push_cast
    linarith
  have hlt : limsup (fun j => μ (φ j) (closedBall x r)) atTop < ENNReal.ofReal (C * r ^ n) :=
    (hν _ _ isClosed_closedBall hsub).trans_lt (hC r ⟨hr.1, hr.2.trans_le (min_le_left r₁ 1)⟩)
  filter_upwards [eventually_lt_of_limsup_lt hlt] with j hj
  rw [← hμ_ball]
  exact (measure_mono ball_subset_closedBall).trans hj.le

private theorem rescaled_integral_tendsto :
    ∀ (P n : ℕ) (M : Set (Eucl P)) (θ : Eucl P → ℝ) (x : Eucl P) (Q : Submodule ℝ (Eucl P)) (f : Eucl P → ℝ), HasWeightedApproximateTangentSpaceAt n M θ x Q → Continuous f → HasCompactSupport f → Tendsto (fun r : ℝ => (r ^ n)⁻¹ * ∫ y in M, θ y * f (r⁻¹ • (y - x)) ∂(μHE[n] : Measure (Eucl P))) (𝓝[>] 0) (𝓝 (θ x * ∫ z in (Q : Set (Eucl P)), f z ∂(μHE[n] : Measure (Eucl P)))) := by
  intro P n M θ x Q f hQ hf hfc
  refine (hQ.2 ⟨⟨f, hf⟩, hfc⟩).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0 < r := hr
  let e : Eucl P ≃ₜ Eucl P :=
    (Homeomorph.addRight (-x)).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
  have he : (e : Eucl P → Eucl P) = Rectifiable.blowUp x r := by
    funext y
    simp [e, Rectifiable.blowUp, sub_eq_add_neg]
  have hemb : MeasurableEmbedding (Rectifiable.blowUp x r) :=
    he ▸ e.measurableEmbedding
  have hmp : MeasurePreserving (Rectifiable.blowUp x r)
      (ENNReal.ofReal ((r ^ n)⁻¹) • (μHE[n] : Measure (Eucl P))) μHE[n] := by
    refine ⟨hemb.measurable, ?_⟩
    ext B hB
    rw [Measure.map_apply hemb.measurable hB, Measure.smul_apply]
    have hpre : Rectifiable.blowUp x r ⁻¹' B =
        (fun z => x + z) '' ((fun z => r • z) '' B) := by
      ext y
      simp only [mem_preimage, mem_image, Rectifiable.blowUp]
      constructor
      · intro hy
        exact ⟨r • r⁻¹ • (y - x), ⟨r⁻¹ • (y - x), hy, rfl⟩, by
          rw [smul_inv_smul₀ hr.ne', add_sub_cancel]⟩
      · rintro ⟨z, ⟨b, hb, rfl⟩, rfl⟩
        rwa [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
    rw [hpre, Isometry.euclideanHausdorffMeasure_image (isometry_add_left x), Set.image_smul,
      Measure.euclideanHausdorffMeasure_smul₀ n hr.ne' B, ENNReal.smul_def, smul_eq_mul,
      smul_eq_mul, ← mul_assoc]
    have hc : ENNReal.ofReal ((r ^ n)⁻¹) * ((‖r‖₊ ^ n : ℝ≥0) : ℝ≥0∞) = 1 := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), NNReal.coe_pow,
        coe_nnnorm, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ (pow_ne_zero n hr.ne'),
        ENNReal.ofReal_one]
    rw [hc, one_mul]
  rw [hmp.setIntegral_image_emb hemb _ M, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hy : x + r • Rectifiable.blowUp x r y = y := by
    rw [Rectifiable.blowUp, smul_inv_smul₀ hr.ne', add_sub_cancel]
  simp only [hy]
  exact mul_comm _ _

theorem blowUp_measurePreserving :
    ∀ (P n : ℕ) (x : Eucl P) (r : ℝ), 0 < r →
      MeasurableEmbedding (fun y : Eucl P => r⁻¹ • (y - x)) ∧
        MeasurePreserving (fun y : Eucl P => r⁻¹ • (y - x))
          (ENNReal.ofReal ((r ^ n)⁻¹) • (μHE[n] : Measure (Eucl P)))
          (μHE[n] : Measure (Eucl P)) := by
  intro P n x r hr
  let e : Eucl P ≃ₜ Eucl P :=
    (Homeomorph.addRight (-x)).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
  have he : (e : Eucl P → Eucl P) = fun y : Eucl P => r⁻¹ • (y - x) := by
    funext y
    simp [e, sub_eq_add_neg]
  have hemb : MeasurableEmbedding (fun y : Eucl P => r⁻¹ • (y - x)) :=
    he ▸ e.measurableEmbedding
  refine ⟨hemb, hemb.measurable, ?_⟩
  ext B hB
  rw [Measure.map_apply hemb.measurable hB, Measure.smul_apply]
  have hpre : (fun y : Eucl P => r⁻¹ • (y - x)) ⁻¹' B =
      (fun z => x + z) '' ((fun z => r • z) '' B) := by
    ext y
    simp only [mem_preimage, mem_image]
    constructor
    · intro hy
      exact ⟨r • r⁻¹ • (y - x), ⟨r⁻¹ • (y - x), hy, rfl⟩, by
        rw [smul_inv_smul₀ hr.ne', add_sub_cancel]⟩
    · rintro ⟨z, ⟨b, hb, rfl⟩, rfl⟩
      rwa [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
  rw [hpre, Isometry.euclideanHausdorffMeasure_image (isometry_add_left x), Set.image_smul,
    Measure.euclideanHausdorffMeasure_smul₀ n hr.ne' B, ENNReal.smul_def, smul_eq_mul,
    smul_eq_mul, ← mul_assoc]
  have hc : ENNReal.ofReal ((r ^ n)⁻¹) * ((‖r‖₊ ^ n : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), NNReal.coe_pow,
      coe_nnnorm, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ (pow_ne_zero n hr.ne'),
      ENNReal.ofReal_one]
  rw [hc, one_mul]

theorem rectifiableCurrentIntegral_blowUp :
    ∀ (P n : ℕ) (M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) n)
      (x : Eucl P) (r : ℝ) (ω : EuclideanForm (Eucl P) n), 0 < r →
      rectifiableCurrentIntegral n M θ ξ (fun y => (r ^ n)⁻¹ • ω (r⁻¹ • (y - x))) =
        rectifiableCurrentIntegral n ((fun y => r⁻¹ • (y - x)) '' M) (fun z => θ (x + r • z))
          (fun z => ξ (x + r • z)) ω := by
  intro P n M θ ξ x r ω hr
  let e : Eucl P ≃ₜ Eucl P :=
    (Homeomorph.addRight (-x)).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
  have he : (e : Eucl P → Eucl P) = fun y : Eucl P => r⁻¹ • (y - x) := by
    funext y
    simp [e, sub_eq_add_neg]
  have hemb : MeasurableEmbedding (fun y : Eucl P => r⁻¹ • (y - x)) :=
    he ▸ e.measurableEmbedding
  have hmp : MeasurePreserving (fun y : Eucl P => r⁻¹ • (y - x))
      (ENNReal.ofReal ((r ^ n)⁻¹) • (μHE[n] : Measure (Eucl P))) (μHE[n] : Measure (Eucl P)) := by
    refine ⟨hemb.measurable, ?_⟩
    ext B hB
    rw [Measure.map_apply hemb.measurable hB, Measure.smul_apply]
    have hpre : (fun y : Eucl P => r⁻¹ • (y - x)) ⁻¹' B =
        (fun z => x + z) '' ((fun z => r • z) '' B) := by
      ext y
      simp only [mem_preimage, mem_image]
      constructor
      · intro hy
        exact ⟨r • r⁻¹ • (y - x), ⟨r⁻¹ • (y - x), hy, rfl⟩, by
          rw [smul_inv_smul₀ hr.ne', add_sub_cancel]⟩
      · rintro ⟨z, ⟨b, hb, rfl⟩, rfl⟩
        rwa [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
    rw [hpre, Isometry.euclideanHausdorffMeasure_image (isometry_add_left x), Set.image_smul,
      Measure.euclideanHausdorffMeasure_smul₀ n hr.ne' B, ENNReal.smul_def, smul_eq_mul,
      smul_eq_mul, ← mul_assoc]
    have hc : ENNReal.ofReal ((r ^ n)⁻¹) * ((‖r‖₊ ^ n : ℝ≥0) : ℝ≥0∞) = 1 := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), NNReal.coe_pow,
        coe_nnnorm, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ (pow_ne_zero n hr.ne'),
        ENNReal.ofReal_one]
    rw [hc, one_mul]
  simp only [rectifiableCurrentIntegral]
  rw [hmp.setIntegral_image_emb hemb (fun z => θ (x + r • z) * ξ (x + r • z) (ω z)) M,
    Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, ← integral_const_mul]
  congr 1
  funext y
  simp only [smul_inv_smul₀ hr.ne', add_sub_cancel, map_smul, smul_eq_mul]
  ring

private theorem weighted_closedBall_growth :
    ∀ (P n : ℕ) (M : Set (Eucl P)) (θ : Eucl P → ℝ) (x : Eucl P) (Q : Submodule ℝ (Eucl P)),
      NullMeasurableSet M (μHE[n] : Measure (Eucl P)) → (∀ y ∈ M, 0 ≤ θ y) →
      (∀ K : Set (Eucl P), IsCompact K → IntegrableOn θ (M ∩ K) (μHE[n] : Measure (Eucl P))) →
      HasWeightedApproximateTangentSpaceAt n M θ x Q →
      ∃ C : ℝ≥0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
        ∫⁻ y in M ∩ closedBall x s, ENNReal.ofReal (θ y) ∂(μHE[n] : Measure (Eucl P)) ≤
          C * ENNReal.ofReal (s ^ n) := by
  intro P n M θ x Q hM hθ hint hQ
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : Eucl P → ℝ, f₀ = fun z => max 0 (min 1 (2 - ‖z‖)) := ⟨_, rfl⟩
  have hf₀c : Continuous f₀ := by
    rw [hf₀]
    exact continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hf₀nn : ∀ z, 0 ≤ f₀ z := fun z => by rw [hf₀]; exact le_max_left _ _
  have hf₀le : ∀ z, f₀ z ≤ 1 := fun z => by
    rw [hf₀]; exact max_le zero_le_one (min_le_left _ _)
  have hf₀one : ∀ z : Eucl P, ‖z‖ ≤ 1 → f₀ z = 1 := by
    intro z hz
    rw [hf₀]
    simp only
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hf₀zero : ∀ z : Eucl P, 2 < ‖z‖ → f₀ z = 0 := by
    intro z hz
    rw [hf₀]
    simp only
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hf₀cs : HasCompactSupport f₀ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Eucl P) 2) (fun z hz => ?_)
    rw [mem_closedBall, dist_zero_right, not_le] at hz
    exact hf₀zero z hz
  have hlim := rescaled_integral_tendsto P n M θ x Q f₀ hQ hf₀c hf₀cs
  obtain ⟨L, hL⟩ : ∃ L : ℝ,
      L = θ x * ∫ z in (Q : Set (Eucl P)), f₀ z ∂(μHE[n] : Measure (Eucl P)) := ⟨_, rfl⟩
  rw [← hL] at hlim
  have hev := hlim.eventually (ge_mem_nhds (lt_add_one L))
  refine ⟨Real.toNNReal (L + 1), ?_⟩
  filter_upwards [hev, self_mem_nhdsWithin] with s hs hspos
  have hs0 : 0 < s := hspos
  have hgint : IntegrableOn (fun y => θ y * f₀ (s⁻¹ • (y - x))) M (μHE[n] : Measure (Eucl P)) := by
    have h1 : IntegrableOn (fun y => θ y * f₀ (s⁻¹ • (y - x))) (M ∩ closedBall x (2 * s))
        (μHE[n] : Measure (Eucl P)) := by
      refine Integrable.mul_bdd (c := 1) (hint _ (isCompact_closedBall x (2 * s))) ?_ ?_
      · exact (hf₀c.comp
          (by fun_prop : Continuous fun y : Eucl P => s⁻¹ • (y - x))).aestronglyMeasurable
      · exact Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (hf₀nn _)]; exact hf₀le _
    refine h1.of_ae_sdiff_eq_zero hM (Eventually.of_forall fun y hy => ?_)
    have hy2 : y ∉ closedBall x (2 * s) := fun h => hy.2 ⟨hy.1, h⟩
    rw [mem_closedBall, not_le, dist_eq_norm] at hy2
    have h2 : 2 < ‖s⁻¹ • (y - x)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs0.le), lt_inv_mul_iff₀ hs0]
      linarith
    change θ y * f₀ (s⁻¹ • (y - x)) = 0
    rw [hf₀zero _ h2, mul_zero]
  have hgnn : 0 ≤ᵐ[(μHE[n] : Measure (Eucl P)).restrict M] fun y => θ y * f₀ (s⁻¹ • (y - x)) := by
    filter_upwards [ae_restrict_mem₀ hM] with y hy
    exact mul_nonneg (hθ y hy) (hf₀nn _)
  have hball : ∀ᵐ y ∂((μHE[n] : Measure (Eucl P)).restrict (M ∩ closedBall x s)),
      y ∈ closedBall x s :=
    ae_mono (Measure.restrict_mono inter_subset_right le_rfl)
      (ae_restrict_mem measurableSet_closedBall)
  calc ∫⁻ y in M ∩ closedBall x s, ENNReal.ofReal (θ y) ∂(μHE[n] : Measure (Eucl P))
      = ∫⁻ y in M ∩ closedBall x s, ENNReal.ofReal (θ y * f₀ (s⁻¹ • (y - x)))
          ∂(μHE[n] : Measure (Eucl P)) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hball] with y hy
        rw [mem_closedBall, dist_eq_norm] at hy
        have h1 : ‖s⁻¹ • (y - x)‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs0.le), inv_mul_le_iff₀ hs0]
          linarith
        rw [hf₀one _ h1, mul_one]
    _ ≤ ∫⁻ y in M, ENNReal.ofReal (θ y * f₀ (s⁻¹ • (y - x))) ∂(μHE[n] : Measure (Eucl P)) :=
        lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl
    _ = ENNReal.ofReal (∫ y in M, θ y * f₀ (s⁻¹ • (y - x)) ∂(μHE[n] : Measure (Eucl P))) :=
        (ofReal_integral_eq_lintegral_ofReal hgint hgnn).symm
    _ ≤ ENNReal.ofReal (s ^ n * (L + 1)) :=
        ENNReal.ofReal_le_ofReal ((inv_mul_le_iff₀ (pow_pos hs0 n)).1 hs)
    _ = (Real.toNNReal (L + 1) : ℝ≥0∞) * ENNReal.ofReal (s ^ n) := by
        rw [ENNReal.ofReal_mul (pow_nonneg hs0.le n), mul_comm]
        rfl

theorem abs_apply_le_norm : ∀ (P n : ℕ) (τ : Fin n → Eucl P) (w : NVector (Eucl P) n), Orthonormal ℝ τ → (w = simpleNVector τ ∨ w = -simpleNVector τ) → ∀ α : Covector (Eucl P) n, |w α| ≤ ‖α‖ := by
  intro P n τ w hτ hw α
  have h1 : |simpleNVector τ α| ≤ ‖α‖ := by
    rw [simpleNVector_apply, ← Real.norm_eq_abs]
    calc ‖α τ‖ ≤ ‖α‖ * ∏ i, ‖τ i‖ := α.le_opNorm τ
      _ = ‖α‖ := by simp [hτ.1]
  rcases hw with rfl | rfl
  · exact h1
  · simpa [abs_neg] using h1

private theorem ae_weighted_lebesgue_point :
    ∀ (P n : ℕ) (M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) n), IsRectifiableTriple (univ : Set (Eucl P)) n M θ ξ → ∀ᵐ x ∂((μHE[n] : Measure (Eucl P)).restrict M), Tendsto (fun s : ℝ => (∫⁻ y in M ∩ closedBall x s, ENNReal.ofReal (θ y) * ‖ξ y - ξ x‖ₑ ∂(μHE[n] : Measure (Eucl P))) / (∫⁻ y in M ∩ closedBall x s, ENNReal.ofReal (θ y) ∂(μHE[n] : Measure (Eucl P)))) (𝓝[>] 0) (𝓝 0) := by
  intro P n M θ ξ h
  have hunit : ∀ᵐ y ∂((μHE[n] : Measure (Eucl P)).restrict M), ‖ξ y‖ ≤ 1 := by
    filter_upwards [h.orients] with y hy
    obtain ⟨τ, hτ, -, hξ⟩ := hy
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun α => ?_)
    rw [one_mul, Real.norm_eq_abs]
    exact abs_apply_le_norm P n τ (ξ y) hτ hξ α
  have hθm : AEStronglyMeasurable θ ((μHE[n] : Measure (Eucl P)).restrict M) := by
    have hM : M = ⋃ k : ℕ, M ∩ closedBall (0 : Eucl P) k := by
      ext y
      simp only [mem_iUnion, mem_inter_iff, mem_closedBall, dist_zero_right]
      constructor
      · intro hy
        obtain ⟨k, hk⟩ := exists_nat_ge ‖y‖
        exact ⟨k, hy, hk⟩
      · rintro ⟨k, hy, -⟩
        exact hy
    rw [hM, aestronglyMeasurable_iUnion_iff]
    intro k
    exact (h.integrableOn _ (isCompact_closedBall 0 k) (subset_univ _)).aestronglyMeasurable
  have hwm : AEMeasurable (fun y => ENNReal.ofReal (θ y)) ((μHE[n] : Measure (Eucl P)).restrict M) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hθm.aemeasurable
  obtain ⟨lam, hlam⟩ : ∃ lam : Measure (Eucl P),
      lam = ((μHE[n] : Measure (Eucl P)).restrict M).withDensity (fun y => ENNReal.ofReal (θ y)) :=
    ⟨_, rfl⟩
  have hball : ∀ (z : Eucl P) (s : ℝ), lam (closedBall z s) =
      ∫⁻ y in M ∩ closedBall z s, ENNReal.ofReal (θ y) ∂(μHE[n] : Measure (Eucl P)) := by
    intro z s
    rw [hlam, withDensity_apply _ measurableSet_closedBall,
      Measure.restrict_restrict measurableSet_closedBall, inter_comm]
  have hfin : ∀ (z : Eucl P) (s : ℝ), lam (closedBall z s) < ⊤ := by
    intro z s
    rw [hball]
    exact (h.integrableOn _ (isCompact_closedBall z s) (subset_univ _)).lintegral_lt_top
  have : IsLocallyFiniteMeasure lam :=
    ⟨fun z => ⟨closedBall z 1, closedBall_mem_nhds z one_pos, hfin z 1⟩⟩
  have hac1 : lam ≪ (μHE[n] : Measure (Eucl P)).restrict M := by
    rw [hlam]; exact withDensity_absolutelyContinuous _ _
  have hac2 : (μHE[n] : Measure (Eucl P)).restrict M ≪ lam := by
    rw [hlam]
    refine withDensity_absolutelyContinuous' hwm ?_
    filter_upwards [ae_restrict_mem₀ h.nullMeasurableSet] with y hy
    exact (ENNReal.ofReal_pos.2 (h.pos y hy)).ne'
  have hdiff := VitaliFamily.ae_tendsto_lintegral_enorm_sub_div (E := NVector (Eucl P) n)
    (Besicovitch.vitaliFamily lam) (f := ξ) (by
      intro z
      refine ⟨closedBall z 1, closedBall_mem_nhds z one_pos, ?_⟩
      refine Measure.integrableOn_of_bounded (M := 1) (hfin z 1).ne ?_ ?_
      · exact h.aestronglyMeasurable.mono_ac hac1
      · exact ae_restrict_of_ae (hac1.ae_le hunit))
  filter_upwards [hac2.ae_le hdiff] with x hx
  have hx' := hx.comp (Besicovitch.tendsto_filterAt lam x)
  refine hx'.congr (fun s => ?_)
  simp only [Function.comp]
  rw [hball x s]
  congr 1
  rw [hlam, setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ _ hwm.restrict _
      measurableSet_closedBall (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    Measure.restrict_restrict measurableSet_closedBall, inter_comm]
  rfl

private theorem orientation_error_tendsto_zero :
    ∀ (P n : ℕ) (M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) n) (x : Eucl P) (ω : Eucl P → Covector (Eucl P) n), NullMeasurableSet M (μHE[n] : Measure (Eucl P)) → (∀ y ∈ M, 0 ≤ θ y) → Continuous ω → HasCompactSupport ω → (∃ C : ℝ≥0, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∫⁻ y in M ∩ closedBall x s, ENNReal.ofReal (θ y) ∂(μHE[n] : Measure (Eucl P)) ≤ C * ENNReal.ofReal (s ^ n)) → Tendsto (fun s : ℝ => (∫⁻ y in M ∩ closedBall x s, ENNReal.ofReal (θ y) * ‖ξ y - ξ x‖ₑ ∂(μHE[n] : Measure (Eucl P))) / (∫⁻ y in M ∩ closedBall x s, ENNReal.ofReal (θ y) ∂(μHE[n] : Measure (Eucl P)))) (𝓝[>] 0) (𝓝 0) → Tendsto (fun r : ℝ => ∫ y in M, θ y * (ξ y - ξ x) ((r ^ n)⁻¹ • ω (r⁻¹ • (y - x))) ∂(μHE[n] : Measure (Eucl P))) (𝓝[>] 0) (𝓝 0) := by
  intro P n M θ ξ x ω hM hθ hω hωc hgrowth hratio
  obtain ⟨C, hC⟩ := hgrowth
  have key : ∀ (a b d : ℝ≥0∞) (c : ℝ≥0), d ≠ 0 → d ≠ ⊤ → b ≤ c * d → a / b < 1 →
      a / d ≤ c * (a / b) := by
    intro a b d c hd0 hdtop hbd hab
    rw [ENNReal.div_le_iff hd0 hdtop]
    by_cases hb0 : b = 0
    · have ha0 : a = 0 := by
        by_contra hne
        rw [hb0, ENNReal.div_zero hne] at hab
        exact absurd hab (not_lt.2 le_top)
      rw [ha0]; exact zero_le
    · have hbtop : b ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hdtop) hbd
      calc a = (a / b) * b := (ENNReal.div_mul_cancel hb0 hbtop).symm
        _ ≤ (a / b) * ((c : ℝ≥0∞) * d) := by gcongr
        _ = (c : ℝ≥0∞) * (a / b) * d := by ring
  have hε : Tendsto (fun s : ℝ => (∫⁻ y in M ∩ closedBall x s,
      ENNReal.ofReal (θ y) * ‖ξ y - ξ x‖ₑ ∂(μHE[n] : Measure (Eucl P))) / ENNReal.ofReal (s ^ n))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (∫⁻ y in M ∩ closedBall x s,
        ENNReal.ofReal (θ y) * ‖ξ y - ξ x‖ₑ ∂(μHE[n] : Measure (Eucl P))) /
          ENNReal.ofReal (s ^ n) ≤
        (C : ℝ≥0∞) * ((∫⁻ y in M ∩ closedBall x s,
          ENNReal.ofReal (θ y) * ‖ξ y - ξ x‖ₑ ∂(μHE[n] : Measure (Eucl P))) /
            (∫⁻ y in M ∩ closedBall x s, ENNReal.ofReal (θ y) ∂(μHE[n] : Measure (Eucl P)))) := by
      filter_upwards [hC, hratio.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 from zero_lt_one)),
        self_mem_nhdsWithin] with s hbs hrs hs
      have hs' : (0 : ℝ) < s := hs
      exact key _ _ _ C (ENNReal.ofReal_pos.2 (pow_pos hs' n)).ne' ENNReal.ofReal_ne_top hbs hrs
    have h2 := ENNReal.Tendsto.const_mul hratio (Or.inr (ENNReal.coe_ne_top (r := C)))
    rw [mul_zero] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun _ => zero_le) h1
  obtain ⟨R₀, hR₀⟩ := (hωc.isCompact.isBounded).subset_closedBall (0 : Eucl P)
  obtain ⟨R, hRpos, hRsub⟩ : ∃ R : ℝ, 0 < R ∧ tsupport ω ⊆ closedBall (0 : Eucl P) R :=
    ⟨max R₀ 1, lt_max_of_lt_right one_pos,
      hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  obtain ⟨B, hB⟩ := hωc.exists_bound_of_continuous hω
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hbound : ∀ r : ℝ, 0 < r →
      ‖∫ y in M, θ y * (ξ y - ξ x) ((r ^ n)⁻¹ • ω (r⁻¹ • (y - x))) ∂(μHE[n] : Measure (Eucl P))‖ₑ ≤
        ENNReal.ofReal ((r ^ n)⁻¹ * B) *
          ∫⁻ y in M ∩ closedBall x (R * r), ENNReal.ofReal (θ y) * ‖ξ y - ξ x‖ₑ
            ∂(μHE[n] : Measure (Eucl P)) := by
    intro r hr
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hpt : ∀ᵐ y ∂((μHE[n] : Measure (Eucl P)).restrict M),
        ‖θ y * (ξ y - ξ x) ((r ^ n)⁻¹ • ω (r⁻¹ • (y - x)))‖ₑ ≤
          (closedBall x (R * r)).indicator
            (fun y => ENNReal.ofReal ((r ^ n)⁻¹ * B) * (ENNReal.ofReal (θ y) * ‖ξ y - ξ x‖ₑ)) y := by
      filter_upwards [ae_restrict_mem₀ hM] with y hy
      by_cases hyB : y ∈ closedBall x (R * r)
      · rw [indicator_of_mem hyB]
        have hcn : 0 ≤ (r ^ n)⁻¹ := inv_nonneg.2 (pow_nonneg hr.le n)
        have hreal : ‖θ y * (ξ y - ξ x) ((r ^ n)⁻¹ • ω (r⁻¹ • (y - x)))‖ ≤
            ((r ^ n)⁻¹ * B) * (θ y * ‖ξ y - ξ x‖) := by
          rw [norm_mul, Real.norm_of_nonneg (hθ y hy)]
          have hθy := hθ y hy
          calc θ y * ‖(ξ y - ξ x) ((r ^ n)⁻¹ • ω (r⁻¹ • (y - x)))‖
              ≤ θ y * (‖ξ y - ξ x‖ * ‖(r ^ n)⁻¹ • ω (r⁻¹ • (y - x))‖) := by
                gcongr
                exact (ξ y - ξ x).le_opNorm _
            _ ≤ θ y * (‖ξ y - ξ x‖ * ((r ^ n)⁻¹ * B)) := by
                gcongr
                rw [norm_smul, Real.norm_of_nonneg hcn]
                gcongr
                exact hB _
            _ = ((r ^ n)⁻¹ * B) * (θ y * ‖ξ y - ξ x‖) := by ring
        calc ‖θ y * (ξ y - ξ x) ((r ^ n)⁻¹ • ω (r⁻¹ • (y - x)))‖ₑ
            = ENNReal.ofReal ‖θ y * (ξ y - ξ x) ((r ^ n)⁻¹ • ω (r⁻¹ • (y - x)))‖ :=
              (ofReal_norm _).symm
          _ ≤ ENNReal.ofReal (((r ^ n)⁻¹ * B) * (θ y * ‖ξ y - ξ x‖)) := ENNReal.ofReal_le_ofReal hreal
          _ = ENNReal.ofReal ((r ^ n)⁻¹ * B) * (ENNReal.ofReal (θ y) * ‖ξ y - ξ x‖ₑ) := by
              have he : ENNReal.ofReal ‖ξ y - ξ x‖ = ‖ξ y - ξ x‖ₑ :=
                ofReal_norm (E := NVector (Eucl P) n) _
              rw [ENNReal.ofReal_mul (mul_nonneg hcn hB0), ENNReal.ofReal_mul (hθ y hy), he]
      · rw [indicator_of_notMem hyB]
        have hω0 : ω (r⁻¹ • (y - x)) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hmem
          apply hyB
          have h1 := hRsub hmem
          rw [mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_le_iff₀ hr] at h1
          rw [mem_closedBall, dist_eq_norm]
          linarith
        simp [hω0]
    calc ∫⁻ y in M, ‖θ y * (ξ y - ξ x) ((r ^ n)⁻¹ • ω (r⁻¹ • (y - x)))‖ₑ
          ∂(μHE[n] : Measure (Eucl P))
        ≤ ∫⁻ y in M, (closedBall x (R * r)).indicator
            (fun y => ENNReal.ofReal ((r ^ n)⁻¹ * B) * (ENNReal.ofReal (θ y) * ‖ξ y - ξ x‖ₑ)) y
            ∂(μHE[n] : Measure (Eucl P)) := lintegral_mono_ae hpt
      _ = ∫⁻ y in M ∩ closedBall x (R * r),
            ENNReal.ofReal ((r ^ n)⁻¹ * B) * (ENNReal.ofReal (θ y) * ‖ξ y - ξ x‖ₑ)
            ∂(μHE[n] : Measure (Eucl P)) := by
          rw [lintegral_indicator measurableSet_closedBall,
            Measure.restrict_restrict measurableSet_closedBall, inter_comm]
      _ = ENNReal.ofReal ((r ^ n)⁻¹ * B) * ∫⁻ y in M ∩ closedBall x (R * r),
            ENNReal.ofReal (θ y) * ‖ξ y - ξ x‖ₑ ∂(μHE[n] : Measure (Eucl P)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hbound2 : ∀ r : ℝ, 0 < r →
      ‖∫ y in M, θ y * (ξ y - ξ x) ((r ^ n)⁻¹ • ω (r⁻¹ • (y - x))) ∂(μHE[n] : Measure (Eucl P))‖ₑ ≤
        ENNReal.ofReal (B * R ^ n) * ((∫⁻ y in M ∩ closedBall x (R * r),
          ENNReal.ofReal (θ y) * ‖ξ y - ξ x‖ₑ ∂(μHE[n] : Measure (Eucl P))) /
            ENNReal.ofReal ((R * r) ^ n)) := by
    intro r hr
    refine (hbound r hr).trans (le_of_eq ?_)
    have hRr : 0 < R * r := mul_pos hRpos hr
    have hd0 : ENNReal.ofReal ((R * r) ^ n) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hRr n)).ne'
    have hdt : ENNReal.ofReal ((R * r) ^ n) ≠ ⊤ := ENNReal.ofReal_ne_top
    conv_lhs => rw [← ENNReal.div_mul_cancel hd0 hdt (b := ∫⁻ y in M ∩ closedBall x (R * r),
      ENNReal.ofReal (θ y) * ‖ξ y - ξ x‖ₑ ∂(μHE[n] : Measure (Eucl P)))]
    rw [mul_comm _ (ENNReal.ofReal ((R * r) ^ n)), ← mul_assoc,
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 (pow_nonneg hr.le n)) hB0)]
    congr 2
    rw [mul_pow]
    field_simp
  have hcomp : Tendsto (fun r : ℝ => R * r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 : Tendsto (fun r : ℝ => R * r) (𝓝 0) (𝓝 (R * 0)) := tendsto_const_nhds.mul tendsto_id
      rw [mul_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hRpos hr
  have hlim := ENNReal.Tendsto.const_mul (hε.comp hcomp)
    (Or.inr (ENNReal.ofReal_ne_top (r := B * R ^ n)))
  rw [mul_zero] at hlim
  rw [tendsto_zero_iff_enorm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact hbound2 r hr

private theorem ae_rectifiableCurrentIntegral_blowUp_tendsto :
    ∀ (P n : ℕ) (M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) n),
      IsRectifiableTriple (univ : Set (Eucl P)) n M θ ξ →
      ∀ᵐ x ∂((μHE[n] : Measure (Eucl P)).restrict M), ∀ Q : Submodule ℝ (Eucl P),
        HasWeightedApproximateTangentSpaceAt n M θ x Q →
        ∀ ω : Eucl P → Covector (Eucl P) n, Continuous ω → HasCompactSupport ω →
          Tendsto (fun r : ℝ => rectifiableCurrentIntegral n M θ ξ (fun y => (r ^ n)⁻¹ • ω (r⁻¹ • (y - x))))
            (𝓝[>] 0)
            (𝓝 (θ x * ∫ z in (Q : Set (Eucl P)), ξ x (ω z) ∂(μHE[n] : Measure (Eucl P)))) := by
  have htan := @rescaled_integral_tendsto
  have hgrowth := @weighted_closedBall_growth
  have hleb := @ae_weighted_lebesgue_point
  have herr := @orientation_error_tendsto_zero
  intro P n M θ ξ hT
  have hθ0 : ∀ y ∈ M, 0 ≤ θ y := fun y hy => (hT.pos y hy).le
  have hθK : ∀ K : Set (Eucl P), IsCompact K →
      IntegrableOn θ (M ∩ K) (μHE[n] : Measure (Eucl P)) :=
    fun K hK => hT.integrableOn K hK (subset_univ K)
  have hξ1 : ∀ᵐ y ∂(μHE[n] : Measure (Eucl P)).restrict M, ‖ξ y‖ ≤ 1 := by
    filter_upwards [hT.orients] with y hy
    obtain ⟨τ, hτ, -, hξy⟩ := hy
    have hs : ∀ α : Covector (Eucl P) n, ‖α τ‖ ≤ 1 * ‖α‖ := fun α => by
      rw [one_mul]
      calc ‖α τ‖ ≤ ‖α‖ * ∏ i, ‖τ i‖ := α.le_opNorm τ
        _ = ‖α‖ := by rw [Finset.prod_eq_one fun i _ => hτ.norm_eq_one i, mul_one]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun α => ?_
    rcases hξy with h | h
    · rw [h, simpleNVector_apply]
      exact hs α
    · rw [h, neg_apply, simpleNVector_apply, norm_neg]
      exact hs α
  filter_upwards [hleb P n M θ ξ hT] with x hx
  intro Q hQ ω hω hωc
  have hC := hgrowth P n M θ x Q hT.nullMeasurableSet hθ0 hθK hQ
  have hE := herr P n M θ ξ x ω hT.nullMeasurableSet hθ0 hω hωc hC hx
  have hA := htan P n M θ x Q (fun z => ξ x (ω z)) hQ ((ξ x).continuous.comp hω)
    (hωc.comp_left (map_zero (ξ x)))
  have hlim := hA.add hE
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Set.mem_Ioi] at hr
  obtain ⟨B, hB⟩ := hω.bounded_above_of_compact_support hωc
  set c : ℝ := (r ^ n)⁻¹
  set K : Set (Eucl P) := (fun z => x + r • z) '' tsupport ω
  have hK : IsCompact K := hωc.isCompact.image (by fun_prop)
  have hzero : ∀ y ∉ K, ω (r⁻¹ • (y - x)) = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun hmem =>
      hy ⟨r⁻¹ • (y - x), hmem, show x + r • r⁻¹ • (y - x) = y by
        rw [smul_inv_smul₀ hr.ne', add_sub_cancel]⟩
  have hbound : ∀ y, ‖c • ω (r⁻¹ • (y - x))‖ ≤ |c| * B := fun y => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg c)
  have hωr : Continuous fun y => c • ω (r⁻¹ • (y - x)) := by fun_prop
  have hIA : IntegrableOn (fun y => θ y * ξ x (c • ω (r⁻¹ • (y - x)))) M
      (μHE[n] : Measure (Eucl P)) := by
    refine IntegrableOn.of_ae_sdiff_eq_zero (s := M ∩ K) ?_ hT.nullMeasurableSet
      (Eventually.of_forall ?_)
    · refine (hθK K hK).mul_bdd (c := ‖ξ x‖ * (|c| * B)) ?_ (Eventually.of_forall fun y => ?_)
      · exact ((ξ x).continuous.comp hωr).aestronglyMeasurable
      · exact ((ξ x).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hbound y) (norm_nonneg _))
    · rintro y ⟨hyM, hyMK⟩
      have hyK : y ∉ K := fun h => hyMK ⟨hyM, h⟩
      simp [hzero y hyK]
  have hIE : IntegrableOn (fun y => θ y * (ξ y - ξ x) (c • ω (r⁻¹ • (y - x)))) M
      (μHE[n] : Measure (Eucl P)) := by
    refine IntegrableOn.of_ae_sdiff_eq_zero (s := M ∩ K) ?_ hT.nullMeasurableSet
      (Eventually.of_forall ?_)
    · have hξK : ∀ᵐ y ∂(μHE[n] : Measure (Eucl P)).restrict (M ∩ K), ‖ξ y‖ ≤ 1 :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_left hξ1
      have hξm : AEStronglyMeasurable (fun y => ξ y - ξ x)
          ((μHE[n] : Measure (Eucl P)).restrict (M ∩ K)) :=
        (hT.aestronglyMeasurable.mono_set inter_subset_left).sub aestronglyMeasurable_const
      refine (hθK K hK).mul_bdd (c := (1 + ‖ξ x‖) * (|c| * B)) ?_ ?_
      · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂ hξm
          hωr.aestronglyMeasurable
      · filter_upwards [hξK] with y hy
        calc ‖(ξ y - ξ x) (c • ω (r⁻¹ • (y - x)))‖
            ≤ ‖ξ y - ξ x‖ * ‖c • ω (r⁻¹ • (y - x))‖ := (ξ y - ξ x).le_opNorm _
          _ ≤ (1 + ‖ξ x‖) * (|c| * B) := by
            refine mul_le_mul ?_ (hbound y) (norm_nonneg _) (by positivity)
            calc ‖ξ y - ξ x‖ ≤ ‖ξ y‖ + ‖ξ x‖ := norm_sub_le (ξ y) (ξ x)
              _ ≤ 1 + ‖ξ x‖ := by linarith
    · rintro y ⟨hyM, hyMK⟩
      have hyK : y ∉ K := fun h => hyMK ⟨hyM, h⟩
      simp [hzero y hyK]
  have hsplit : (fun y => θ y * ξ y (c • ω (r⁻¹ • (y - x)))) = fun y =>
      θ y * ξ x (c • ω (r⁻¹ • (y - x))) + θ y * (ξ y - ξ x) (c • ω (r⁻¹ • (y - x))) := by
    funext y
    rw [sub_apply]
    ring
  simp only [rectifiableCurrentIntegral]
  rw [hsplit, integral_add hIA hIE, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [map_smul, smul_eq_mul]
  ring

theorem hasWeightedApproximateTangentSpaceAt_blowUp :
    ∀ (P n : ℕ) (M : Set (Eucl P)) (θ : Eucl P → ℝ) (x y : Eucl P) (r : ℝ)
      (Q : Submodule ℝ (Eucl P)), 0 < r → HasWeightedApproximateTangentSpaceAt n M θ y Q →
        HasWeightedApproximateTangentSpaceAt n ((fun w => r⁻¹ • (w - x)) '' M)
          (fun z => θ (x + r • z)) (r⁻¹ • (y - x)) Q := by
  intro P n M θ x y r Q hr hQ
  have hval : θ (x + r • r⁻¹ • (y - x)) = θ y := by
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  have hset : ∀ s : ℝ,
      Rectifiable.blowUp (r⁻¹ • (y - x)) s '' ((fun w => r⁻¹ • (w - x)) '' M) =
        Rectifiable.blowUp y (r * s) '' M := by
    intro s
    rw [Set.image_image]
    refine Set.image_congr fun w _ => ?_
    simp only [Rectifiable.blowUp]
    rw [← smul_sub, sub_sub_sub_cancel_right, smul_smul, mul_inv_rev]
  have hweight : ∀ (s : ℝ) (u : Eucl P),
      θ (x + r • (r⁻¹ • (y - x) + s • u)) = θ (y + (r * s) • u) := by
    intro s u
    rw [smul_add, smul_inv_smul₀ hr.ne', smul_smul, ← add_assoc, add_sub_cancel]
  have hlim : Tendsto (fun s : ℝ => r * s) (𝓝[>] 0) (𝓝[>] 0) := by
    have h0 : Tendsto (fun s : ℝ => r * s) (𝓝 0) (𝓝 (r * 0)) := (continuous_const_mul r).tendsto 0
    rw [mul_zero] at h0
    exact tendsto_nhdsWithin_iff.2 ⟨h0.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s hs => mul_pos hr hs⟩
  refine ⟨hQ.1, fun f => ?_⟩
  change Tendsto _ _ (𝓝 (θ (x + r • r⁻¹ • (y - x)) * _))
  rw [hval]
  refine ((hQ.2 f).comp hlim).congr fun s => ?_
  simp only [Function.comp_apply, hset, hweight]

theorem isRectifiableTriple_blowUp :
    ∀ (P n : ℕ) (M : Set (Eucl P)) (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) n)
      (x : Eucl P) (r : ℝ), 0 < r → IsRectifiableTriple (univ : Set (Eucl P)) n M θ ξ →
      IsRectifiableTriple (univ : Set (Eucl P)) n ((fun y => r⁻¹ • (y - x)) '' M)
        (fun z => θ (x + r • z)) (fun z => ξ (x + r • z)) := by
  intro P n M θ ξ x r hr hT
  obtain ⟨hemb, hmp⟩ := blowUp_measurePreserving P n x r hr
  set η : Eucl P → Eucl P := fun y => r⁻¹ • (y - x)
  set c : ℝ≥0∞ := ENNReal.ofReal ((r ^ n)⁻¹)
  have hinv : ∀ y, x + r • η y = y := fun y => by
    change x + r • r⁻¹ • (y - x) = y
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  have hnull : ∀ S : Set (Eucl P), (μHE[n] : Measure (Eucl P)) S = 0 →
      (μHE[n] : Measure (Eucl P)) (η '' S) = 0 := by
    intro S hS
    rw [← hmp.map_eq, hemb.map_apply, preimage_image_eq _ hemb.injective, Measure.smul_apply, hS,
      smul_zero]
  have hres : MeasurePreserving η (c • (μHE[n] : Measure (Eucl P)).restrict M)
      ((μHE[n] : Measure (Eucl P)).restrict (η '' M)) := by
    rw [← Measure.restrict_smul]
    exact hmp.restrict_image_emb hemb M
  refine ⟨subset_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hB := hT.nullMeasurableSet.toMeasurable_ae_eq
    rw [ae_eq_set] at hB
    refine (hemb.measurableSet_image.2
      (measurableSet_toMeasurable (μHE[n] : Measure (Eucl P)) M)).nullMeasurableSet.congr ?_
    rw [ae_eq_set, ← image_sdiff hemb.injective, ← image_sdiff hemb.injective]
    exact ⟨hnull _ hB.1, hnull _ hB.2⟩
  · obtain ⟨M₀, hM₀, F, hF, hMF⟩ := hT.countablyRectifiable
    have hηL : LipschitzWith ‖r⁻¹‖₊ η := LipschitzWith.of_dist_le_mul fun a b => by
      change dist (r⁻¹ • (a - x)) (r⁻¹ • (b - x)) ≤ ‖r⁻¹‖₊ * dist a b
      rw [dist_smul₀, dist_sub_right, coe_nnnorm]
    refine ⟨η '' M₀, hnull M₀ hM₀, fun j => η ∘ F j, fun j => ?_, ?_⟩
    · obtain ⟨K, hK⟩ := hF j
      exact ⟨‖r⁻¹‖₊ * K, hηL.comp hK⟩
    · rintro _ ⟨y, hy, rfl⟩
      rcases hMF hy with hy₀ | hy₁
      · exact Or.inl (mem_image_of_mem η hy₀)
      · obtain ⟨j, w, rfl⟩ := mem_iUnion.1 hy₁
        exact Or.inr (mem_iUnion.2 ⟨j, w, rfl⟩)
  · rintro _ ⟨y, hy, rfl⟩
    rw [hinv]
    exact hT.pos y hy
  · intro K hK _
    let e : Eucl P ≃ₜ Eucl P :=
      (Homeomorph.addRight (-x)).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
    have he : (e : Eucl P → Eucl P) = η := by
      funext y
      simp [e, η, sub_eq_add_neg]
    have hK' : IsCompact (η ⁻¹' K) := by
      rw [← he]
      exact e.isCompact_preimage.2 hK
    have hθ : (fun z => θ (x + r • z)) ∘ η = θ := funext fun y => by
      simp only [Function.comp_apply, hinv]
    rw [← image_inter_preimage, hmp.integrableOn_image hemb, hθ, IntegrableOn,
      Measure.restrict_smul]
    exact Integrable.smul_measure (hT.integrableOn _ hK' (subset_univ _)) ENNReal.ofReal_ne_top
  · have hξ : (fun z => ξ (x + r • z)) ∘ η = ξ := funext fun y => by
      simp only [Function.comp_apply, hinv]
    rw [← hres.map_eq, hemb.aestronglyMeasurable_map_iff, hξ]
    exact hT.aestronglyMeasurable.smul_measure c
  · rw [← hres.map_eq, hemb.ae_map_iff]
    filter_upwards [Measure.ae_smul_measure hT.orients c] with y hy
    obtain ⟨τ, hτ, htan, hξy⟩ := hy
    refine ⟨τ, hτ, hasWeightedApproximateTangentSpaceAt_blowUp P n M θ x y r _ hr htan, ?_⟩
    rw [hinv]
    exact hξy

theorem massOn_blowUp_le :
    ∀ (P n : ℕ) (X Y : CurrentOn (univ : Set (Eucl P)) n) (x : Eucl P) (r : ℝ), 0 < r →
      (∀ ω : TestFormOn (univ : Set (Eucl P)) n, ∃ η : TestFormOn (univ : Set (Eucl P)) n,
        ∀ y, (η : EuclideanForm (Eucl P) n) y =
          (r ^ n)⁻¹ • (ω : EuclideanForm (Eucl P) n) (r⁻¹ • (y - x))) →
      (∀ ω η : TestFormOn (univ : Set (Eucl P)) n,
        (∀ y, (η : EuclideanForm (Eucl P) n) y =
          (r ^ n)⁻¹ • (ω : EuclideanForm (Eucl P) n) (r⁻¹ • (y - x))) → Y ω = X η) →
      ∀ W : Set (Eucl P),
        Y.massOn W ≤ ENNReal.ofReal ((r ^ n)⁻¹) * X.massOn {y | r⁻¹ • (y - x) ∈ W} := by
  intro P n X Y x r hr hA hB W
  have hrn : r ^ n ≠ 0 := pow_ne_zero n hr.ne'
  apply sSup_le
  rintro _ ⟨ω, hω, rfl⟩
  change ENNReal.ofReal (Y ω) ≤ _
  obtain ⟨η, hη⟩ := hA ω
  have hcomp : (((r ^ n) • η : TestFormOn (univ : Set (Eucl P)) n) :
      EuclideanForm (Eucl P) n) =
        (ω : EuclideanForm (Eucl P) n) ∘ fun y : Eucl P => r⁻¹ • (y - x) := by
    funext y
    rw [Submodule.coe_smul, Pi.smul_apply, hη y, smul_smul, mul_inv_cancel₀ hrn, one_smul,
      Function.comp_apply]
  have hadm : (r ^ n) • η ∈ massAdmissibleOn univ n {y | r⁻¹ • (y - x) ∈ W} := by
    refine ⟨?_, fun y => ?_⟩
    · rw [hcomp]
      exact (tsupport_comp_subset_preimage _ (by fun_prop)).trans (preimage_mono hω.1)
    · rw [hcomp]
      exact hω.2 _
  have hY : Y ω = (r ^ n)⁻¹ * X ((r ^ n) • η) := by
    rw [hB ω η hη, map_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hrn, one_mul]
  rw [hY, ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hr.le n))]
  exact mul_le_mul_right (X.le_massOn hadm) _

private theorem exists_rescaled_current :
    ∀ (P m : ℕ) (X : CurrentOn (univ : Set (Eucl P)) (m + 1)) (x : Eucl P) (r : ℝ),
      0 < r → ∃ Y : CurrentOn (univ : Set (Eucl P)) (m + 1),
        (∀ ω : TestFormOn (univ : Set (Eucl P)) (m + 1),
          ∃ η : TestFormOn (univ : Set (Eucl P)) (m + 1), ∀ y,
            (η : EuclideanForm (Eucl P) (m + 1)) y =
              (r ^ (m + 1))⁻¹ • (ω : EuclideanForm (Eucl P) (m + 1)) (r⁻¹ • (y - x))) ∧
        (∀ ω η : TestFormOn (univ : Set (Eucl P)) (m + 1),
          (∀ y, (η : EuclideanForm (Eucl P) (m + 1)) y =
            (r ^ (m + 1))⁻¹ • (ω : EuclideanForm (Eucl P) (m + 1)) (r⁻¹ • (y - x))) →
          Y ω = X η) ∧
        (IsIntegerMultiplicity X → IsIntegerMultiplicity Y) ∧
        (X.boundary = 0 → Y.boundary = 0) ∧
        ∀ W : Set (Eucl P),
          Y.massOn W ≤ ENNReal.ofReal ((r ^ (m + 1))⁻¹) * X.massOn {y | r⁻¹ • (y - x) ∈ W} := by
  have hrect := @isRectifiableTriple_blowUp
  have htau := @rectifiableCurrentIntegral_blowUp
  have hmass := @massOn_blowUp_le
  intro P m X x r hr
  let L : Eucl P →L[ℝ] Eucl P := r⁻¹ • ContinuousLinearMap.id ℝ (Eucl P)
  let b : Eucl P := -(r⁻¹ • x)
  have hbL : ∀ y, b + L y = r⁻¹ • (y - x) := by
    intro y
    simp only [b, L, smul_apply, ContinuousLinearMap.id_apply, smul_sub]
    abel
  have hproper : IsProperMap (fun y => b + L y) := by
    have he : (fun y => b + L y) = ⇑((Homeomorph.addRight (-x)).trans
        (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))) := by
      funext y
      simp [hbL, sub_eq_add_neg]
    rw [he]
    exact Homeomorph.isProperMap _
  have hcov : ∀ α : Covector (Eucl P) (m + 1),
      α.compContinuousLinearMap L = (r ^ (m + 1))⁻¹ • α := by
    intro α
    ext v
    have hv : L ∘ v = fun i => r⁻¹ • v i := by
      funext i
      simp [L]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hv, α.map_smul_univ,
      ContinuousAlternatingMap.smul_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      inv_pow]
  have hpb : ∀ ω : TestFormOn (univ : Set (Eucl P)) (m + 1), ∀ y,
      (affinePullbackTestOn L b hproper univ (m + 1) ω : EuclideanForm (Eucl P) (m + 1)) y =
        (r ^ (m + 1))⁻¹ • (ω : EuclideanForm (Eucl P) (m + 1)) (r⁻¹ • (y - x)) := by
    intro ω y
    rw [affinePullbackTestOn_coe]
    simp only [affinePullbackForm, hbL, hcov]
  let X' : CurrentOn ((fun y => b + L y) ⁻¹' (univ : Set (Eucl P))) (m + 1) := X
  let Y : CurrentOn (univ : Set (Eucl P)) (m + 1) :=
    CurrentOn.affinePushforward L b hproper X'
  have hA : ∀ ω : TestFormOn (univ : Set (Eucl P)) (m + 1),
      ∃ η : TestFormOn (univ : Set (Eucl P)) (m + 1), ∀ y,
        (η : EuclideanForm (Eucl P) (m + 1)) y =
          (r ^ (m + 1))⁻¹ • (ω : EuclideanForm (Eucl P) (m + 1)) (r⁻¹ • (y - x)) :=
    fun ω => ⟨affinePullbackTestOn L b hproper univ (m + 1) ω, hpb ω⟩
  have hB : ∀ ω η : TestFormOn (univ : Set (Eucl P)) (m + 1),
      (∀ y, (η : EuclideanForm (Eucl P) (m + 1)) y =
        (r ^ (m + 1))⁻¹ • (ω : EuclideanForm (Eucl P) (m + 1)) (r⁻¹ • (y - x))) →
      Y ω = X η := by
    intro ω η hη
    change X (affinePullbackTestOn L b hproper univ (m + 1) ω) = X η
    congr 1
    exact Subtype.ext (funext fun y => (hpb ω y).trans (hη y).symm)
  refine ⟨Y, hA, hB, ?_, ?_, hmass P (m + 1) X Y x r hr hA hB⟩
  · rintro ⟨M, θ, ξ, hT, hθ, hX⟩
    refine ⟨(fun y => r⁻¹ • (y - x)) '' M, fun z => θ (x + r • z), fun z => ξ (x + r • z),
      hrect P (m + 1) M θ ξ x r hr hT, ?_, fun ω => ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨k, hk⟩ := hθ y hy
      exact ⟨k, by simp only [smul_inv_smul₀ hr.ne', add_sub_cancel, hk]⟩
    · obtain ⟨η, hη⟩ := hA ω
      rw [hB ω η hη, hX η, ← htau P (m + 1) M θ ξ x r ω hr]
      congr 1
      exact funext hη
  · intro hX0
    have hX0' : X'.boundary = 0 := hX0
    change (CurrentOn.affinePushforward L b hproper X').boundary = 0
    rw [CurrentOn.boundary_affinePushforward, hX0']
    ext ω
    rfl

private theorem exists_diagonal_weak_limit : ∀ (P n : ℕ) (U W : Set (Eucl P)) (X : ℕ → ℕ → CurrentOn U n) (Z : ℕ → TestFormOn U n → ℝ) (L : TestFormOn U n → ℝ) (C : ℝ), IsCompact (closure W) → (∀ (k : ℕ) (ω : TestFormOn U n), tsupport (ω : EuclideanForm (Eucl P) n) ⊆ W → Tendsto (fun j => X k j ω) atTop (𝓝 (Z k ω))) → (∀ ω : TestFormOn U n, tsupport (ω : EuclideanForm (Eucl P) n) ⊆ W → Tendsto (fun k => Z k ω) atTop (𝓝 (L ω))) → (∀ k, ∀ᶠ j in atTop, (X k j).massOn W ≤ ENNReal.ofReal C) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, (X k (φ k)).massOn W ≤ ENNReal.ofReal C) ∧ ∀ ω : TestFormOn U n, tsupport (ω : EuclideanForm (Eucl P) n) ⊆ W → Tendsto (fun k => X k (φ k) ω) atTop (𝓝 (L ω)) := by
  intro P n U W X Z L C hW hXZ hZL hmass
  classical
  have hF1 : ∀ (T : CurrentOn U n) (ω : TestFormOn U n) (B M : ℝ), 0 ≤ B →
      T.massOn W ≤ ENNReal.ofReal B → tsupport (ω : EuclideanForm (Eucl P) n) ⊆ W →
      (∀ x, euclideanCovectorNorm ((ω : EuclideanForm (Eucl P) n) x) ≤ M) →
      |T ω| ≤ B * M := by
    intro T ω B M hB hM hWω hMω
    have hsmul : ∀ (t : ℝ) (α : Covector (Eucl P) n),
        euclideanCovectorNorm (t • α) = |t| * euclideanCovectorNorm α := by
      intro t α
      unfold euclideanCovectorNorm
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg t), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun I _ => ?_
      split_ifs
      · simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_pow]
      · simp
    have hM0 : 0 ≤ M := (euclideanCovectorNorm_nonneg _).trans (hMω 0)
    have key : ∀ c, M < c → |T ω| ≤ B * c := by
      intro c hc
      have hc0 : 0 < c := hM0.trans_lt hc
      have hbound : ∀ s : ℝ, |s| = c⁻¹ → s * T ω ≤ B := by
        intro s hs
        have hadm : s • ω ∈ massAdmissibleOn U n W := by
          refine ⟨(tsupport_smul_subset_right (fun _ => s) _).trans hWω, fun x => ?_⟩
          change euclideanCovectorNorm (s • (ω : EuclideanForm (Eucl P) n) x) ≤ 1
          rw [hsmul, hs, inv_mul_le_iff₀ hc0, mul_one]
          exact (hMω x).trans hc.le
        have hle := (T.le_massOn hadm).trans hM
        rw [ENNReal.ofReal_le_ofReal_iff hB] at hle
        have hlin : T (s • ω) = s * T ω := by
          rw [map_smul, smul_eq_mul]
        rwa [hlin] at hle
      have h1 := hbound c⁻¹ (abs_of_pos (inv_pos.mpr hc0))
      have h2 := hbound (-c⁻¹) (by rw [abs_neg, abs_of_pos (inv_pos.mpr hc0)])
      have e1 : c * (c⁻¹ * T ω) = T ω := by field_simp
      have e2 : c * (-c⁻¹ * T ω) = -T ω := by field_simp
      rw [abs_le]
      constructor
      · have := mul_le_mul_of_nonneg_left h2 hc0.le
        rw [e2] at this
        linarith
      · have := mul_le_mul_of_nonneg_left h1 hc0.le
        rw [e1] at this
        linarith
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hB1 : 0 < B + 1 := by linarith
    have hδ : 0 < ε / (B + 1) := div_pos hε hB1
    have hBδ : B * (ε / (B + 1)) ≤ ε := by
      calc B * (ε / (B + 1)) ≤ (B + 1) * (ε / (B + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) hδ.le
        _ = ε := by field_simp
    have := key (M + ε / (B + 1)) (by linarith)
    calc |T ω| ≤ B * (M + ε / (B + 1)) := this
      _ = B * M + B * (ε / (B + 1)) := by ring
      _ ≤ B * M + ε := by linarith
  have hdense : ∃ E : Set (TestFormOn U n), E.Countable ∧
      (∀ η ∈ E, tsupport (η : EuclideanForm (Eucl P) n) ⊆ W) ∧
      ∀ ω : TestFormOn U n, tsupport (ω : EuclideanForm (Eucl P) n) ⊆ W → ∀ ε : ℝ, 0 < ε →
        ∃ η ∈ E, ∀ x, euclideanCovectorNorm
          ((ω : EuclideanForm (Eucl P) n) x - (η : EuclideanForm (Eucl P) n) x) ≤ ε := by
    let c : Covector (Eucl P) n → (Fin n → Fin P) → ℝ :=
      fun α I => α (fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i))
    have hc_cont : Continuous c := continuous_pi fun I => by fun_prop
    have hc_sub : ∀ α γ, c (α - γ) = c α - c γ := fun α γ => by funext I; simp [c]
    have hc_zero : c 0 = 0 := by funext I; simp [c]
    set N : ℝ := Real.sqrt (Fintype.card (Fin n → Fin P)) with hN_def
    have hN : 0 ≤ N := Real.sqrt_nonneg _
    have hcmp : ∀ α, euclideanCovectorNorm α ≤ N * ‖c α‖ := by
      intro α
      unfold euclideanCovectorNorm
      rw [hN_def, ← Real.sqrt_sq (norm_nonneg (c α)), ← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      calc ∑ I : Fin n → Fin P,
            (if StrictMono I then (α fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i)) ^ 2 else 0)
          ≤ ∑ _ : Fin n → Fin P, ‖c α‖ ^ 2 := by
            apply Finset.sum_le_sum
            intro I _
            split_ifs
            · have h : |c α I| ≤ ‖c α‖ := by
                simpa [Real.norm_eq_abs] using norm_le_pi_norm (c α) I
              calc (α fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i)) ^ 2 = |c α I| ^ 2 :=
                    (sq_abs _).symm
                _ ≤ ‖c α‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
            · positivity
        _ = (Fintype.card (Fin n → Fin P) : ℝ) * ‖c α‖ ^ 2 := by simp
    let D : Set (TestFormOn U n) := {ω | tsupport (ω : EuclideanForm (Eucl P) n) ⊆ W}
    have hzero : ∀ ω ∈ D, ∀ x ∉ closure W, (ω : EuclideanForm (Eucl P) n) x = 0 :=
      fun ω hω x hx => image_eq_zero_of_notMem_tsupport fun h => hx (subset_closure (hω h))
    have hnet : ∀ j : ℕ, ∃ t : Finset (Eucl P),
        closure W ⊆ ⋃ y ∈ t, Metric.ball y (1 / ((j : ℝ) + 1)) := by
      intro j
      obtain ⟨t, -, ht, hcov⟩ := hW.finite_cover_balls (e := 1 / ((j : ℝ) + 1)) (by positivity)
      exact ⟨ht.toFinset, by simpa using hcov⟩
    choose net hnet using hnet
    have key : ∀ m j : ℕ, ∃ E' : Set (TestFormOn U n), E'.Countable ∧ E' ⊆ D ∧
        ∀ ω ∈ D, (∀ x y, dist x y < 1 / ((j : ℝ) + 1) →
            dist (c ((ω : EuclideanForm (Eucl P) n) x)) (c ((ω : EuclideanForm (Eucl P) n) y))
              < 1 / ((m : ℝ) + 1)) →
          ∃ η ∈ E', ∀ x, ‖c ((ω : EuclideanForm (Eucl P) n) x)
            - c ((η : EuclideanForm (Eucl P) n) x)‖ ≤ 3 / ((m : ℝ) + 1) := by
      intro m j
      set r : ℝ := 1 / ((m : ℝ) + 1) with hr_def
      have hr : 0 < r := by positivity
      let Dj : Set (TestFormOn U n) := {ω | ω ∈ D ∧ ∀ x y, dist x y < 1 / ((j : ℝ) + 1) →
        dist (c ((ω : EuclideanForm (Eucl P) n) x))
          (c ((ω : EuclideanForm (Eucl P) n) y)) < r}
      let g : TestFormOn U n → (net j → (Fin n → Fin P) → ℝ) :=
        fun ω y => c ((ω : EuclideanForm (Eucl P) n) y)
      obtain ⟨S, hSA, hSc, hAS⟩ :=
        (TopologicalSpace.IsSeparable.of_separableSpace (g '' Dj)).exists_countable_dense_subset
      have hpre : ∀ s : S, ∃ ω ∈ Dj, g ω = s := fun s => hSA s.2
      choose pick hpickD hpickg using hpre
      have : Countable S := hSc.to_subtype
      refine ⟨Set.range pick, Set.countable_range pick, ?_, ?_⟩
      · rintro _ ⟨s, rfl⟩
        exact (hpickD s).1
      · intro ω hωD hωmod
        obtain ⟨s, hsS, hdist⟩ :=
          Metric.mem_closure_iff.mp (hAS ⟨ω, ⟨hωD, hωmod⟩, rfl⟩) r hr
        set η := pick ⟨s, hsS⟩ with hη_def
        have hηD : η ∈ Dj := hpickD ⟨s, hsS⟩
        have hgη : g η = s := hpickg ⟨s, hsS⟩
        refine ⟨η, ⟨⟨s, hsS⟩, rfl⟩, fun x => ?_⟩
        by_cases hx : x ∈ closure W
        · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hnet j hx)
          have h1 := hωmod x y (Metric.mem_ball.mp hxy)
          rw [← hgη] at hdist
          have h2 : dist (c ((ω : EuclideanForm (Eucl P) n) y))
              (c ((η : EuclideanForm (Eucl P) n) y)) < r :=
            (dist_le_pi_dist (g ω) (g η) ⟨y, hy⟩).trans_lt hdist
          have h3 := hηD.2 y x (by rwa [dist_comm])
          have h4 := dist_triangle4 (c ((ω : EuclideanForm (Eucl P) n) x))
            (c ((ω : EuclideanForm (Eucl P) n) y)) (c ((η : EuclideanForm (Eucl P) n) y))
            (c ((η : EuclideanForm (Eucl P) n) x))
          rw [← dist_eq_norm, show 3 / ((m : ℝ) + 1) = r + r + r by rw [hr_def]; ring]
          linarith
        · rw [hzero ω hωD x hx, hzero η hηD.1 x hx, sub_self, norm_zero]
          positivity
    choose E' hE'c hE'D hE' using key
    refine ⟨⋃ m, ⋃ j, E' m j,
      Set.countable_iUnion fun m => Set.countable_iUnion fun j => hE'c m j, ?_, ?_⟩
    · intro η hη
      obtain ⟨m, j, hη⟩ := Set.mem_iUnion₂.mp hη
      exact hE'D m j hη
    · intro ω hω ε hε
      obtain ⟨m, hm⟩ : ∃ m : ℕ, N * (3 / ((m : ℝ) + 1)) ≤ ε := by
        obtain ⟨m, hm⟩ := exists_nat_gt (3 * N / ε)
        refine ⟨m, ?_⟩
        rw [div_lt_iff₀ hε] at hm
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      have huc : UniformContinuous (c ∘ (ω : EuclideanForm (Eucl P) n)) :=
        (ω.property.1.2.comp_left hc_zero).uniformContinuous_of_continuous
          (hc_cont.comp ω.property.1.1.continuous)
      obtain ⟨δ, hδ, hδ'⟩ :=
        Metric.uniformContinuous_iff.mp huc (1 / ((m : ℝ) + 1)) (by positivity)
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
      obtain ⟨η, hηE, hη⟩ := hE' m j ω hω fun x y hxy => hδ' (hxy.trans hj)
      refine ⟨η, Set.mem_iUnion.2 ⟨m, Set.mem_iUnion.2 ⟨j, hηE⟩⟩, fun x => ?_⟩
      calc euclideanCovectorNorm
            ((ω : EuclideanForm (Eucl P) n) x - (η : EuclideanForm (Eucl P) n) x)
          ≤ N * ‖c ((ω : EuclideanForm (Eucl P) n) x
              - (η : EuclideanForm (Eucl P) n) x)‖ := hcmp _
        _ = N * ‖c ((ω : EuclideanForm (Eucl P) n) x)
              - c ((η : EuclideanForm (Eucl P) n) x)‖ := by rw [hc_sub]
        _ ≤ N * (3 / ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left (hη x) hN
        _ ≤ ε := hm
  obtain ⟨E, hEc, hEW, hEdense⟩ := hdense
  have hEne : E.Nonempty := by
    obtain ⟨η, hη, -⟩ := hEdense 0 (by simp) 1 one_pos
    exact ⟨η, hη⟩
  obtain ⟨e, rfl⟩ := hEc.exists_eq_range hEne
  have heW : ∀ i, tsupport (e i : EuclideanForm (Eucl P) n) ⊆ W := fun i => hEW _ ⟨i, rfl⟩
  set C' : ℝ := max C 0
  have hC'0 : 0 ≤ C' := le_max_right C 0
  have hCC' : ENNReal.ofReal C ≤ ENNReal.ofReal C' := ENNReal.ofReal_le_ofReal (le_max_left C 0)
  have hdiff : ∀ (T : CurrentOn U n) (ω ω' : TestFormOn U n) (ε : ℝ),
      T.massOn W ≤ ENNReal.ofReal C → tsupport (ω : EuclideanForm (Eucl P) n) ⊆ W →
      tsupport (ω' : EuclideanForm (Eucl P) n) ⊆ W →
      (∀ x, euclideanCovectorNorm
        ((ω : EuclideanForm (Eucl P) n) x - (ω' : EuclideanForm (Eucl P) n) x) ≤ ε) →
      |T ω - T ω'| ≤ C' * ε := by
    intro T ω ω' ε hT hω hω' hε
    have hsupp : tsupport ((ω - ω' : TestFormOn U n) : EuclideanForm (Eucl P) n) ⊆ W :=
      (tsupport_sub _ _).trans (union_subset hω hω')
    have h := hF1 T (ω - ω') C' ε hC'0 (hT.trans hCC') hsupp hε
    have hlin : T (ω - ω') = T ω - T ω' := map_sub T.toAlgebraicCurrent ω ω'
    rwa [hlin] at h
  have hLlip : ∀ (ω ω' : TestFormOn U n) (ε : ℝ), tsupport (ω : EuclideanForm (Eucl P) n) ⊆ W →
      tsupport (ω' : EuclideanForm (Eucl P) n) ⊆ W →
      (∀ x, euclideanCovectorNorm
        ((ω : EuclideanForm (Eucl P) n) x - (ω' : EuclideanForm (Eucl P) n) x) ≤ ε) →
      |L ω - L ω'| ≤ C' * ε := by
    intro ω ω' ε hω hω' hε
    have hZ : ∀ k, |Z k ω - Z k ω'| ≤ C' * ε := fun k =>
      le_of_tendsto ((hXZ k ω hω).sub (hXZ k ω' hω')).abs
        ((hmass k).mono fun j hj => hdiff (X k j) ω ω' ε hj hω hω' hε)
    exact le_of_tendsto ((hZL ω hω).sub (hZL ω' hω')).abs (Eventually.of_forall hZ)
  have hev : ∀ k, ∀ᶠ j in atTop, (X k j).massOn W ≤ ENNReal.ofReal C ∧
      ∀ i : Fin (k + 1), |X k j (e i) - Z k (e i)| < 1 / ((k : ℝ) + 1) := by
    intro k
    refine (hmass k).and (Filter.eventually_all.2 fun i => ?_)
    exact (Metric.tendsto_nhds.1 (hXZ k (e i) (heW i)) (1 / ((k : ℝ) + 1)) (by positivity)).mono
      fun j hj => by rwa [Real.dist_eq] at hj
  obtain ⟨φ, hφmono, hφ⟩ := Filter.extraction_forall_of_eventually hev
  refine ⟨φ, hφmono, fun k => (hφ k).1, fun ω hω => ?_⟩
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set ε : ℝ := δ / (4 * (C' + 1)) with hε_def
  have hC1 : 0 < C' + 1 := by linarith
  have hε : 0 < ε := by positivity
  have hCε : C' * ε < δ / 4 := by
    have h : (C' + 1) * ε = δ / 4 := by
      rw [hε_def]
      field_simp
    nlinarith
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hEdense ω hω ε hε
  have hL := hLlip ω (e i) ε hω (heW i) hi
  filter_upwards [Filter.eventually_ge_atTop i,
    Metric.tendsto_nhds.1 (hZL (e i) (heW i)) (δ / 4) (by positivity),
    (tendsto_order.1 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).2 (δ / 4)
      (by positivity)] with k hik hZk hk
  obtain ⟨hmk, happ⟩ := hφ k
  have h1 := hdiff (X k (φ k)) ω (e i) ε hmk hω (heW i) hi
  have h2 : |X k (φ k) (e i) - Z k (e i)| < 1 / ((k : ℝ) + 1) :=
    happ ⟨i, Nat.lt_succ_of_le hik⟩
  rw [Real.dist_eq] at hZk ⊢
  have h1' := abs_le.1 h1
  have h2' := abs_lt.1 h2
  have h3' := abs_lt.1 hZk
  have h4' := abs_le.1 hL
  rw [abs_lt]
  constructor <;> linarith

private theorem exists_cycle_slice_family : ∀ (P m : ℕ) (U W : Set (Eucl P)) (X : CurrentOn U (m + 1)) (d : Eucl P → ℝ) (L : ℝ≥0) (a b : ℝ), IsOpen U → IsCompactlyContainedOpen W U → LipschitzWith L d → a < b → X.boundary = 0 → (∀ V, IsCompactlyContainedOpen V U → X.massOn V < ∞) → ∃ (A : ℝ → CurrentOn U (m + 1)) (g : ℝ → ℝ≥0∞), Measurable g ∧ (∀ t, IsRestriction X {x | x ∈ U ∧ d x < t} (A t)) ∧ (∀ t ∈ Ioo a b, (A t).boundary.massOn W ≤ g t) ∧ ∫⁻ t in Ioo a b, g t ≤ (L : ℝ≥0∞) * X.massOn W := by
  intro P m U W X d L a b hU hW hd hab hX0 hXfin
  have hfin : ∀ V, IsCompactlyContainedOpen V U →
      X.massOn V < ∞ ∧ X.boundary.massOn V < ∞ := by
    intro V hV
    have h0 : (0 : CurrentOn U m).massOn V = 0 := by
      refine le_antisymm (sSup_le ?_) zero_le
      rintro r ⟨ω, -, rfl⟩
      simp
    rw [hX0, h0]
    exact ⟨hXfin V hV, ENNReal.zero_lt_top⟩
  choose S hS using Slicing.exists_slice P m U hU X hfin d L hd.lipschitzOnWith
  choose A hAres hAbd using fun t =>
    exists_restriction_boundary_eq_of_isSlice P m U X d t (S t) hU hX0 (hS t)
  have hc : LipschitzWith L fun x => |d x - (a + b) / 2| := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    calc dist |d x - (a + b) / 2| |d y - (a + b) / 2|
        = |(|d x - (a + b) / 2| - |d y - (a + b) / 2|)| := Real.dist_eq _ _
      _ ≤ |(d x - (a + b) / 2) - (d y - (a + b) / 2)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = dist (d x) (d y) := by rw [sub_sub_sub_cancel_right, Real.dist_eq]
      _ ≤ L * dist x y := hd.dist_le_mul x y
  choose S' hS' using Slicing.exists_slice P m U hU X hfin (fun x => |d x - (a + b) / 2|) L hc.lipschitzOnWith
  obtain ⟨R, hR, -⟩ := exists_restriction_boundary_eq_of_isSlice P m U X
    (fun x => |d x - (a + b) / 2|) ((b - a) / 2) (S' ((b - a) / 2)) hU hX0 (hS' _)
  have hRband : IsRestriction X {x | x ∈ U ∧ a < d x ∧ d x < b} R := by
    have hband : {x | x ∈ U ∧ a < d x ∧ d x < b} =
        {x | x ∈ U ∧ |d x - (a + b) / 2| < (b - a) / 2} := by
      ext x
      simp only [mem_ofPred_eq, abs_sub_lt_iff]
      constructor
      · rintro ⟨hx, h₁, h₂⟩
        exact ⟨hx, by linarith, by linarith⟩
      · rintro ⟨hx, h₁, h₂⟩
        exact ⟨hx, by linarith, by linarith⟩
    rw [hband]
    exact hR
  have hDd : ∀ᵐ x ∂(volume : Measure (Eucl P)), x ∈ W → ‖fderiv ℝ d x‖₊ ≤ L :=
    ae_of_all _ fun x _ => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact norm_fderiv_le_of_lipschitz ℝ hd
  obtain ⟨g, hg, hgS, hgint⟩ :=
    Slicing.mass_bound P m U hU X hfin d L hd.lipschitzOnWith S hS W hW.1 (subset_closure.trans hW.2.2) L hDd a b hab R hRband
  refine ⟨A, g, hg, hAres, fun t ht => ?_, ?_⟩
  · rw [hAbd t]
    exact hgS t ht
  · calc ∫⁻ t in Ioo a b, g t ≤ (L : ℝ≥0∞) * R.massOn W := hgint
      _ ≤ (L : ℝ≥0∞) * X.massOn W := by
        gcongr
        exact massOn_le_of_isRestriction P (m + 1) U W _ X R hU hW hRband

private theorem exists_fatou_level :
    ∀ (g : ℕ → ℝ → ℝ≥0∞) (a b : ℝ) (C : ℝ≥0∞) (E : Set ℝ), a < b → (∀ k, Measurable (g k)) →
      C < ∞ → (∀ k, ∫⁻ t in Ioo a b, g k t ≤ C) → E.Countable →
      ∃ (γ : ℝ) (σ : ℕ → ℕ) (G : ℝ≥0∞), γ ∈ Ioo a b ∧ γ ∉ E ∧ StrictMono σ ∧ G < ∞ ∧
        ∀ k, g (σ k) γ ≤ G := by
  intro g a b C E hab hg hC hgC hE
  have hF : Measurable fun t => liminf (fun k => g k t) atTop := Measurable.liminf hg
  have hFC : ∫⁻ t in Ioo a b, liminf (fun k => g k t) atTop ≤ C :=
    (lintegral_liminf_le hg).trans (liminf_le_of_frequently_le' (Frequently.of_forall hgC))
  have h₁ : ∀ᵐ t ∂(volume.restrict (Ioo a b)), liminf (fun k => g k t) atTop < ∞ :=
    ae_lt_top hF (hFC.trans_lt hC).ne
  have h₂ : ∀ᵐ t ∂(volume.restrict (Ioo a b)), t ∉ E :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (hE.measure_zero volume))
  have h₃ : ∀ᵐ t ∂(volume.restrict (Ioo a b)), t ∈ Ioo a b := ae_restrict_mem measurableSet_Ioo
  have hne : (ae (volume.restrict (Ioo a b))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
    exact sub_pos.2 hab
  obtain ⟨γ, hγF, hγE, hγ⟩ := (h₁.and (h₂.and h₃)).exists
  have hG : liminf (fun k => g k γ) atTop < liminf (fun k => g k γ) atTop + 1 :=
    ENNReal.lt_add_right hγF.ne one_ne_zero
  obtain ⟨σ, hσ, hσG⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (h := hG))
  exact ⟨γ, σ, _, hγ, hγE, hσ, ENNReal.add_lt_top.2 ⟨hγF, ENNReal.one_lt_top⟩,
    fun k => (hσG k).le⟩

private theorem exists_good_slice :
    ∀ (P m : ℕ) (U W : Set (Eucl P)) (Xk : ℕ → CurrentOn U (m + 1))
      (X : CurrentOn U (m + 1)) (d : Eucl P → ℝ) (L : ℝ≥0) (a b : ℝ),
      IsOpen U → IsCompactlyContainedOpen W U → LipschitzWith L d → a < b →
      (∀ k, (Xk k).boundary = 0) →
      (∀ k V, IsCompactlyContainedOpen V U → (Xk k).massOn V < ∞) →
      (⨆ k, (Xk k).massOn W) < ∞ → WeaklyConvergesOn Xk X →
      ∃ (γ : ℝ) (κ : ℕ → ℕ) (Rk : ℕ → CurrentOn U (m + 1)) (G : ℝ≥0∞),
        γ ∈ Ioo a b ∧ StrictMono κ ∧ G < ∞ ∧
        (∀ k, IsRestriction (Xk (κ k)) {x | x ∈ U ∧ d x < γ} (Rk k)) ∧
        (∀ k, (Rk k).massOn W ≤ (Xk (κ k)).massOn W) ∧
        (∀ k, (Rk k).boundary.massOn W ≤ G) ∧
        ∀ R : CurrentOn U (m + 1), IsRestriction X {x | x ∈ U ∧ d x < γ} R →
          ∀ ω : TestFormOn U (m + 1), tsupport (ω : EuclideanForm (Eucl P) (m + 1)) ⊆ W →
            Tendsto (fun k => Rk k ω) atTop (𝓝 (R ω)) := by
  intro P m U W Xk X d L a b hU hW hd hab hcycle hmass hsup hconv
  choose A g hg hA hAg hgi using fun k =>
    exists_cycle_slice_family P m U W (Xk k) d L a b hU hW hd hab
      (hcycle k) (hmass k)
  obtain ⟨ψ, E, hψ, hE, hlim⟩ := Currents.restriction_weak_limit P (m + 1) U hU Xk X W d hconv hW.1
    (subset_closure.trans hW.2.2) hsup hd.continuous.continuousOn
  have hgψ : ∀ k, ∫⁻ t in Ioo a b, g (ψ k) t ≤ (L : ℝ≥0∞) * ⨆ j, (Xk j).massOn W := fun k =>
    (hgi (ψ k)).trans (mul_le_mul_right (le_iSup (fun j => (Xk j).massOn W) (ψ k)) _)
  obtain ⟨γ, σ, G, hγ, hγE, hσ, hG, hgG⟩ :=
    exists_fatou_level (fun k => g (ψ k)) a b
      ((L : ℝ≥0∞) * ⨆ j, (Xk j).massOn W) E hab (fun k => hg (ψ k))
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hsup) hgψ hE
  refine ⟨γ, ψ ∘ σ, fun k => A (ψ (σ k)) γ, G, hγ, hψ.comp hσ, hG, fun k => hA (ψ (σ k)) γ,
    fun k => massOn_le_of_isRestriction P (m + 1) U W _ _ _ hU hW
      (hA (ψ (σ k)) γ), fun k => (hAg (ψ (σ k)) γ hγ).trans (hgG k), fun R hR ω hω => ?_⟩
  exact ((hlim γ hγE (fun j => A (ψ j) γ) R (fun j => hA (ψ j) γ) hR).1 ω hω).comp
    hσ.tendsto_atTop

private theorem exists_localized_cycles :
    ∀ (P m : ℕ) (τ : Fin (m + 1) → Eucl P) (c : ℝ) (Y : ℕ → CurrentOn (univ : Set (Eucl P)) (m + 1)) (p : Eucl P →L[ℝ] Eucl (m + 1)) (d : Eucl P → ℝ), Orthonormal ℝ τ → (∀ y i, p y i = inner ℝ (τ i) y) → (∀ y, d y = ‖y - ∑ i, inner ℝ (τ i) y • τ i‖) → (∀ k, IsIntegerMultiplicity (Y k)) → (∀ k, (Y k).boundary = 0) → (⨆ k, (Y k).massOn (ball (0 : Eucl P) 2)) < ∞ → (∀ ω : TestFormOn (univ : Set (Eucl P)) (m + 1), tsupport (ω : EuclideanForm (Eucl P) (m + 1)) ⊆ ball (0 : Eucl P) 2 → Tendsto (fun k => Y k ω) atTop (𝓝 (c * ∫ z in (Submodule.span ℝ (Set.range τ) : Set (Eucl P)), (ω : EuclideanForm (Eucl P) (m + 1)) z τ ∂(μHE[m + 1] : Measure (Eucl P))))) → ∃ (γ : ℝ) (Z : ℕ → CurrentOn {y : Eucl P | ‖p y‖ < 1 ∧ d y < 3 / 4} (m + 1)), 0 ≤ γ ∧ γ < 3 / 4 ∧ (∀ k, IsIntegerMultiplicity (Z k)) ∧ (∀ k, (Z k).support ⊆ {y | d y ≤ γ}) ∧ (⨆ k, ((Z k).mass + (Z k).boundary.mass)) < ∞ ∧ ∀ ω : TestFormOn {y : Eucl P | ‖p y‖ < 1 ∧ d y < 3 / 4} (m + 1), Tendsto (fun k => Z k ω) atTop (𝓝 (c * ∫ z in (Submodule.span ℝ (Set.range τ) : Set (Eucl P)), (ω : EuclideanForm (Eucl P) (m + 1)) z τ ∂(μHE[m + 1] : Measure (Eucl P)))) := by
  intro P m τ c Y p d hτ hp hd hYim hYb hYmass hYlim
  obtain ⟨hLip, -, -, -, -, hdQ, hW', -⟩ :=
    frame_geometry P (m + 1) τ p d hτ hp hd
  obtain ⟨-, hQfin⟩ := span_integral P (m + 1) τ hτ
  set B : Set (Eucl P) := ball (0 : Eucl P) 2
  set W' : Set (Eucl P) := {y : Eucl P | ‖p y‖ < 1 ∧ d y < 3 / 4}
  set Q : Set (Eucl P) := (Submodule.span ℝ (Set.range τ) : Set (Eucl P))
  have hW'B : W' ⊆ B := subset_closure.trans hW'.2.2
  have hQmeas : MeasurableSet Q := (Submodule.closed_of_finiteDimensional _).measurableSet
  obtain ⟨X, hX⟩ := exists_constant_vector_current P (m + 1) B
    ((μHE[m + 1] : Measure (Eucl P)).restrict Q) (c • simpleNVector τ) hQfin
  have hXω : ∀ ω : TestFormOn B (m + 1), X ω = c * ∫ z in Q,
      (ω : EuclideanForm (Eucl P) (m + 1)) z τ ∂(μHE[m + 1] : Measure (Eucl P)) := by
    intro ω
    rw [(hX ω).2, ← integral_const_mul]
    rfl
  have hmassRD : ∀ {k : ℕ} {U₁ U₂ : Set (Eucl P)} (T : CurrentOn U₂ k) (h : U₁ ⊆ U₂)
      (V : Set (Eucl P)), (T.restrictDomain h).massOn V ≤ T.massOn V := by
    intro k U₁ U₂ T h V
    refine sSup_le ?_
    rintro r ⟨ω, hω, rfl⟩
    exact T.le_massOn (omega := testFormInclusion h k ω) hω
  have hbdRD : ∀ {k : ℕ} {U₁ U₂ : Set (Eucl P)} (T : CurrentOn U₂ (k + 1))
      (h : U₁ ⊆ U₂), (T.restrictDomain h).boundary = T.boundary.restrictDomain h :=
    fun _ _ => CurrentOn.ext fun _ => rfl
  set Xk : ℕ → CurrentOn B (m + 1) := fun k => (Y k).restrictDomain (subset_univ B)
  have hXim : ∀ k, IsIntegerMultiplicity (Xk k) := fun k =>
    isIntegerMultiplicity_restrictDomain P (m + 1) univ B (subset_univ B)
      isOpen_ball (Y k) (hYim k)
  have hXb : ∀ k, (Xk k).boundary = 0 := fun k => CurrentOn.ext fun ω => by
    change (Y k).boundary (testFormInclusion (subset_univ B) m ω) = 0
    rw [hYb k]
    rfl
  have hXmass : ∀ k (V : Set (Eucl P)), V ⊆ B → (Xk k).massOn V ≤ ⨆ j, (Y j).massOn B :=
    fun k V hV => ((hmassRD (Y k) (subset_univ B) V).trans ((Y k).massOn_mono hV)).trans
      (le_iSup (fun j => (Y j).massOn B) k)
  have hXloc : ∀ k V, IsCompactlyContainedOpen V B → (Xk k).massOn V < ∞ :=
    fun k V hV => (hXmass k V (subset_closure.trans hV.2.2)).trans_lt hYmass
  have hXsup : (⨆ k, (Xk k).massOn W') < ∞ :=
    (iSup_le fun k => hXmass k W' hW'B).trans_lt hYmass
  have hXlim : WeaklyConvergesOn Xk X := fun ω => by
    rw [hXω]
    exact hYlim (testFormInclusion (subset_univ B) (m + 1) ω) ω.property.2
  obtain ⟨γ, κ, Rk, G, hγ, -, hG, hRres, hRmass, hRbd, hRlim⟩ :=
    exists_good_slice P m B W' Xk X d 1 (1 / 4) (1 / 2)
      isOpen_ball hW' hLip (by norm_num) hXb hXloc hXsup hXlim
  have hγ0 : 0 < γ := lt_trans (by norm_num) hγ.1
  have hA : IsOpen {x | x ∈ B ∧ d x < γ} := by
    have h : IsOpen (B ∩ {x | d x < γ}) :=
      isOpen_ball.inter (isOpen_lt hLip.continuous continuous_const)
    exact h
  have hXX : IsRestriction X {x | x ∈ B ∧ d x < γ} X := by
    refine ⟨hA.measurableSet, _, _, hX, fun ω => ?_⟩
    rw [(hX ω).2]
    refine (setIntegral_eq_integral_of_ae_compl_eq_zero
      (ae_restrict_of_forall_mem hQmeas fun x hxQ hxA => ?_)).symm
    have hxB : x ∉ B := fun hxB => hxA ⟨hxB, by rw [hdQ x hxQ]; exact hγ0⟩
    rw [image_eq_zero_of_notMem_tsupport fun h => hxB (ω.property.2 h)]
    exact map_zero _
  have hRim : ∀ k, IsIntegerMultiplicity (Rk k) := fun k =>
    isIntegerMultiplicity_of_isRestriction_of_isOpen P (m + 1) B {x | x ∈ B ∧ d x < γ} (Xk (κ k)) (Rk k)
      isOpen_ball hA (hXim (κ k)) (hRres k)
  refine ⟨γ, fun k => (Rk k).restrictDomain hW'B, hγ0.le, hγ.2.trans (by norm_num),
    fun k => isIntegerMultiplicity_restrictDomain P (m + 1) B W' hW'B hW'.1 (Rk k)
      (hRim k), fun k => ?_, ?_, fun ω => ?_⟩
  · refine support_subset_of_eq_zero P (m + 1) W' {y | d y ≤ γ} _ hW'.1
      (isClosed_le hLip.continuous continuous_const) fun ω hω => ?_
    obtain ⟨-, μ, v, -, hRv⟩ := hRres k
    change Rk k (testFormInclusion hW'B (m + 1) ω) = 0
    rw [hRv]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hxω : x ∉ tsupport (ω : EuclideanForm (Eucl P) (m + 1)) :=
      fun h => Set.disjoint_left.mp hω h (le_of_lt hx.2)
    rw [testFormInclusion_coe, image_eq_zero_of_notMem_tsupport hxω]
    exact map_zero _
  · have hbound : ∀ k, ((Rk k).restrictDomain hW'B).mass +
        ((Rk k).restrictDomain hW'B).boundary.mass ≤ (⨆ j, (Y j).massOn B) + G := by
      intro k
      refine add_le_add ?_ ?_
      · exact ((hmassRD (Rk k) hW'B W').trans (hRmass k)).trans (hXmass (κ k) W' hW'B)
      · rw [hbdRD]
        exact (hmassRD (Rk k).boundary hW'B W').trans (hRbd k)
    exact (iSup_le hbound).trans_lt (ENNReal.add_lt_top.2 ⟨hYmass, hG⟩)
  · have h := hRlim X hXX (testFormInclusion hW'B (m + 1) ω) ω.property.2
    rw [hXω] at h
    exact h

private theorem exists_projected_limit :
    ∀ (P m : ℕ) (τ : Fin (m + 1) → Eucl P) (c γ : ℝ) (p : Eucl P →L[ℝ] Eucl (m + 1)) (d : Eucl P → ℝ) (Z : ℕ → CurrentOn {y : Eucl P | ‖p y‖ < 1 ∧ d y < 3 / 4} (m + 1)) (S : CurrentOn (ball (0 : Eucl (m + 1)) 1) (m + 1)), Orthonormal ℝ τ → (∀ y i, p y i = inner ℝ (τ i) y) → (∀ y, d y = ‖y - ∑ i, inner ℝ (τ i) y • τ i‖) → 0 ≤ γ → γ < 3 / 4 → (∀ k, IsIntegerMultiplicity (Z k)) → (∀ k, (Z k).support ⊆ {y | d y ≤ γ}) → (⨆ k, ((Z k).mass + (Z k).boundary.mass)) < ∞ → (∀ ω : TestFormOn {y : Eucl P | ‖p y‖ < 1 ∧ d y < 3 / 4} (m + 1), Tendsto (fun k => Z k ω) atTop (𝓝 (c * ∫ z in (Submodule.span ℝ (Set.range τ) : Set (Eucl P)), (ω : EuclideanForm (Eucl P) (m + 1)) z τ ∂(μHE[m + 1] : Measure (Eucl P))))) → (∀ ω : TestFormOn (ball (0 : Eucl (m + 1)) 1) (m + 1), S ω = c * ∫ x in ball (0 : Eucl (m + 1)) 1, (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x (fun i => EuclideanSpace.single i (1 : ℝ)) ∂volume) → ∃ S' : ℕ → CurrentOn (ball (0 : Eucl (m + 1)) 1) (m + 1), (∀ k, IsIntegerMultiplicity (S' k)) ∧ (∀ W, IsCompactlyContainedOpen W (ball (0 : Eucl (m + 1)) 1) → (⨆ k, ((S' k).massOn W + (S' k).boundary.massOn W)) < ∞) ∧ WeaklyConvergesOn S' S := by
  intro P m τ c γ p d Z S hτ hp hd hγ0 hγ hZim hZspt hZmass hZlim hS
  obtain ⟨-, -, hpn, hpι, hpτ, hdQ, hW', hprop⟩ :=
    frame_geometry P (m + 1) τ p d hτ hp hd
  obtain ⟨S', hS'im, hS'act, hS'mass⟩ :=
    linear_pushforward_family P (m + 1) m _
      (ball (0 : Eucl (m + 1)) 1) {y | d y ≤ γ} p Z hW'.1 isOpen_ball hpn
      (fun y hy => mem_ball_zero_iff.mpr hy.1) (hprop γ hγ) hZim hZspt
  refine ⟨S', hS'im, fun W _ => lt_of_le_of_lt (iSup_mono fun k =>
    add_le_add (hS'mass k W).1 (hS'mass k W).2) hZmass, fun ω => ?_⟩
  obtain ⟨-, hωV⟩ := ω.property
  obtain ⟨η, N, hN, hAN, hηN, hηt⟩ :=
    exists_compatible_testForm P (m + 1) (m + 1) _ (ball (0 : Eucl (m + 1)) 1)
      ({y : Eucl P | ‖p y‖ < 1 ∧ d y < 3 / 4} ∩ {y | d y ≤ γ}) p hW'.1 inter_subset_left
      (fun K hK hKV => by
        obtain ⟨hKc, hKW⟩ := hprop γ hγ K hK hKV
        rwa [inter_left_comm, inter_eq_right.mpr hKW]) ω
  have hact : ∀ k, S' k ω = Z k η := fun k => hS'act k ω η ⟨N, hN,
    fun y hy => hAN ⟨(Z k).support_subset_domain hy, hZspt k hy⟩,
    fun x hx => hηN x hx⟩
  have hηQ : ∀ a : Eucl (m + 1), (η : EuclideanForm (Eucl P) (m + 1)) (∑ i, a i • τ i) τ =
      (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) a
        (fun i => EuclideanSpace.single i (1 : ℝ)) := by
    intro a
    by_cases ha : a ∈ tsupport (ω : EuclideanForm (Eucl (m + 1)) (m + 1))
    · have hdz : d (∑ i, a i • τ i) = 0 :=
        hdQ _ ((Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨fun i => a i, rfl⟩)
      have hz : ∑ i, a i • τ i ∈ {y : Eucl P | ‖p y‖ < 1 ∧ d y < 3 / 4} ∩ {y | d y ≤ γ} := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [hpι]
          exact mem_ball_zero_iff.mp (hωV ha)
        · rw [hdz]
          norm_num
        · change d (∑ i, a i • τ i) ≤ γ
          rw [hdz]
          exact hγ0
      rw [hηN _ (hAN hz), ContinuousAlternatingMap.compContinuousLinearMap_apply, hpι]
      congr 1
      funext i
      exact hpτ i
    · have hz : ∑ i, a i • τ i ∉ tsupport (η : EuclideanForm (Eucl P) (m + 1)) := fun hz =>
        ha (by simpa only [mem_preimage, hpι] using hηt hz)
      simp only [image_eq_zero_of_notMem_tsupport hz, image_eq_zero_of_notMem_tsupport ha,
        ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  have hV : ∫ x in ball (0 : Eucl (m + 1)) 1, (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x
      (fun i => EuclideanSpace.single i (1 : ℝ)) =
      ∫ x, (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x
        (fun i => EuclideanSpace.single i (1 : ℝ)) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hx' : x ∉ tsupport (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) := fun h => hx (hωV h)
    simp only [image_eq_zero_of_notMem_tsupport hx', ContinuousAlternatingMap.coe_zero,
      Pi.zero_apply]
  have hlim : c * ∫ z in (Submodule.span ℝ (Set.range τ) : Set (Eucl P)),
      (η : EuclideanForm (Eucl P) (m + 1)) z τ ∂(μHE[m + 1] : Measure (Eucl P)) = S ω := by
    rw [hS ω, hV, (span_integral P (m + 1) τ hτ).1]
    simp only [hηQ]
  have h := hZlim η
  rw [hlim] at h
  exact h.congr fun k => (hact k).symm

private theorem simpleNVector_orthonormal_eq_or_eq_neg :
    ∀ (n : ℕ) (τ : Fin n → Eucl n), Orthonormal ℝ τ →
      simpleNVector τ = simpleNVector (fun i => EuclideanSpace.single i (1 : ℝ)) ∨
        simpleNVector τ = -simpleNVector (fun i => EuclideanSpace.single i (1 : ℝ)) := by
  intro n τ hτ
  have hspan : Submodule.span ℝ (range τ) = ⊤ :=
    hτ.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  have hfun : ⇑(EuclideanSpace.basisFun (Fin n) ℝ) =
      fun i : Fin n => (EuclideanSpace.single i (1 : ℝ) : Eucl n) :=
    funext fun i => by simp
  have hstd : Orthonormal ℝ (fun i : Fin n => (EuclideanSpace.single i (1 : ℝ) : Eucl n)) :=
    hfun ▸ (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal
  have hstdspan : Submodule.span ℝ (range fun i : Fin n => (EuclideanSpace.single i (1 : ℝ) : Eucl n)) = ⊤ := by
    rw [← hfun, ← OrthonormalBasis.coe_toBasis]
    exact (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.span_eq
  exact simpleNVector_orthonormal_basis_eq_abs n n _ τ hstd hτ (hstdspan.trans hspan.symm)

private theorem ae_eq_of_integral_testForm_eq :
    ∀ (m : ℕ) (U : Set (Eucl (m + 1))) (u v : Eucl (m + 1) → ℝ), IsOpen U →
      (∀ K : Set (Eucl (m + 1)), IsCompact K → K ⊆ U → IntegrableOn u K volume) →
      (∀ K : Set (Eucl (m + 1)), IsCompact K → K ⊆ U → IntegrableOn v K volume) →
      (∀ ω : TestFormOn U (m + 1),
        ∫ x in U, u x * (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x
          (fun i => EuclideanSpace.single i (1 : ℝ)) ∂volume =
        ∫ x in U, v x * (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x
          (fun i => EuclideanSpace.single i (1 : ℝ)) ∂volume) →
      ∀ᵐ x ∂(volume : Measure (Eucl (m + 1))), x ∈ U → u x = v x := by
  intro m U u v hU hu hv h
  obtain ⟨vol, hvol⟩ : ∃ vol : Covector (Eucl (m + 1)) (m + 1),
      vol (fun i => EuclideanSpace.single i (1 : ℝ)) = 1 := by
    refine ⟨wedgeCovectors (m + 1) (fun j => EuclideanSpace.proj j), ?_⟩
    rw [wedgeCovectors_apply_det]
    have hI : (Matrix.of fun i j =>
        (EuclideanSpace.proj i : Eucl (m + 1) →L[ℝ] ℝ) (EuclideanSpace.single j (1 : ℝ))) = 1 := by
      ext i j
      simp [Matrix.one_apply]
    rw [hI, Matrix.det_one]
  have hloc : LocallyIntegrableOn (fun x => u x - v x) U volume := by
    rw [locallyIntegrableOn_iff hU.isLocallyClosed]
    intro K hKU hK
    exact (hu K hK hKU).sub (hv K hK hKU)
  have key : ∀ᵐ x ∂(volume : Measure (Eucl (m + 1))), x ∈ U → u x - v x = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun a ha ha_cs ha_sub => ?_
    let ω : TestFormOn U (m + 1) :=
      ⟨fun x => a x • vol,
        ⟨⟨ha.smul contDiff_const, ha_cs.smul_right⟩,
          (tsupport_smul_subset_left _ _).trans ha_sub⟩⟩
    have hω : ∀ x, (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x
        (fun i => EuclideanSpace.single i (1 : ℝ)) = a x := by
      intro x
      simp [ω, hvol]
    have hua := h ω
    simp only [hω] at hua
    have hK : IsCompact (tsupport a) := ha_cs
    have hint : ∀ w : Eucl (m + 1) → ℝ,
        (∀ K : Set (Eucl (m + 1)), IsCompact K → K ⊆ U → IntegrableOn w K volume) →
        IntegrableOn (fun x => w x * a x) U volume := by
      intro w hw
      have h1 : IntegrableOn (fun x => w x * a x) (tsupport a) volume :=
        (hw _ hK ha_sub).mul_continuousOn ha.continuous.continuousOn hK
      have h2 : Integrable (fun x => w x * a x) volume := by
        rw [← integrableOn_iff_integrable_of_support_subset]
        · exact h1
        · intro x hx
          apply subset_tsupport
          intro hax
          apply hx
          simp [hax]
      exact h2.integrableOn
    have hzero : ∀ x, x ∉ U → a x • (u x - v x) = 0 := by
      intro x hx
      have : a x = 0 := image_eq_zero_of_notMem_tsupport (fun hx' => hx (ha_sub hx'))
      simp [this]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    have hsplit : ∀ x, a x • (u x - v x) = u x * a x - v x * a x := by
      intro x
      simp only [smul_eq_mul]
      ring
    simp only [hsplit]
    rw [integral_sub (hint u hu) (hint v hv), hua, sub_self]
  filter_upwards [key] with x hx hxU
  exact sub_eq_zero.mp (hx hxU)

private theorem exists_integer_valued_density :
    ∀ (m : ℕ) (U : Set (Eucl (m + 1))) (X : CurrentOn U (m + 1)),
      IsIntegerMultiplicity X → ∃ u : Eucl (m + 1) → ℝ,
        (∀ᵐ x ∂(volume : Measure (Eucl (m + 1))), ∃ k : ℤ, u x = k) ∧
        (∀ K : Set (Eucl (m + 1)), IsCompact K → K ⊆ U → IntegrableOn u K volume) ∧
        ∀ ω : TestFormOn U (m + 1), X ω = ∫ x in U, u x *
          (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x
            (fun i => EuclideanSpace.single i (1 : ℝ)) ∂volume := by
  intro m U X hX
  obtain ⟨M, θ, ξ, hT, hθ, hXω⟩ := hX
  have hvol : (μHE[m + 1] : Measure (Eucl (m + 1))) = volume :=
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume (m + 1)
  have hM : NullMeasurableSet M volume := by
    simpa only [hvol] using hT.nullMeasurableSet
  have hξ : AEStronglyMeasurable ξ (volume.restrict M) := by
    simpa only [hvol] using hT.aestronglyMeasurable
  have horients := hT.orients
  rw [hvol] at horients
  set e : Fin (m + 1) → Eucl (m + 1) := fun i => EuclideanSpace.single i (1 : ℝ) with he
  set vol : Covector (Eucl (m + 1)) (m + 1) :=
    wedgeCovectors (m + 1) fun j => EuclideanSpace.proj j with hvol_def
  have hvol_e : vol e = 1 := by
    rw [hvol_def, wedgeCovectors_apply_det]
    convert Matrix.det_one (n := Fin (m + 1)) (R := ℝ)
    ext i j
    simp [he, Matrix.one_apply]
  have hsign : ∀ᵐ x ∂volume.restrict M, ξ x = simpleNVector e ∨ ξ x = -simpleNVector e := by
    filter_upwards [horients] with x hx
    obtain ⟨τ, hτ, -, hξτ⟩ := hx
    rcases simpleNVector_orthonormal_eq_or_eq_neg (m + 1) τ hτ with h | h <;>
      rcases hξτ with hξτ | hξτ
    · exact Or.inl (hξτ.trans h)
    · exact Or.inr (by rw [hξτ, h])
    · exact Or.inr (hξτ.trans h)
    · refine Or.inl (ContinuousLinearMap.ext fun α => ?_)
      rw [hξτ, _root_.neg_apply, h, _root_.neg_apply, neg_neg]
  set σ : Eucl (m + 1) → ℝ := fun x => ξ x vol
  have hσm : AEStronglyMeasurable σ (volume.restrict M) :=
    (continuous_eval_const vol).comp_aestronglyMeasurable hξ
  have hσ : ∀ᵐ x ∂volume.restrict M, (σ x = 1 ∨ σ x = -1) ∧
      ∀ α : Covector (Eucl (m + 1)) (m + 1), ξ x α = σ x * α e := by
    filter_upwards [hsign] with x hx
    rcases hx with hx | hx
    · have h1 : σ x = 1 := by
        change ξ x vol = 1
        rw [hx, simpleNVector_apply, hvol_e]
      exact ⟨Or.inl h1, fun α => by rw [h1, one_mul, hx, simpleNVector_apply]⟩
    · have h1 : σ x = -1 := by
        change ξ x vol = -1
        rw [hx, _root_.neg_apply, simpleNVector_apply, hvol_e]
      exact ⟨Or.inr h1, fun α => by
        rw [h1, neg_one_mul, hx, _root_.neg_apply, simpleNVector_apply]⟩
  refine ⟨M.indicator fun x => θ x * σ x, ?_, ?_, ?_⟩
  · filter_upwards [(ae_restrict_iff'₀ hM).1 hσ] with x hx
    by_cases hxM : x ∈ M
    · obtain ⟨k, hk⟩ := hθ x hxM
      rcases (hx hxM).1 with h1 | h1
      · exact ⟨k, by simp [Set.indicator_of_mem hxM, hk, h1]⟩
      · exact ⟨-k, by simp [Set.indicator_of_mem hxM, hk, h1]⟩
    · exact ⟨0, by simp [Set.indicator_of_notMem hxM]⟩
  · intro K hK hKU
    have hMK : NullMeasurableSet M (volume.restrict K) := hM.mono Measure.restrict_le_self
    refine IntegrableOn.integrable_indicator₀ ?_ hMK
    rw [IntegrableOn, Measure.restrict_restrict₀ hMK]
    have hθK : IntegrableOn θ (M ∩ K) volume := by
      simpa only [hvol] using hT.integrableOn K hK hKU
    refine Integrable.mul_bdd (c := 1) hθK
      (hσm.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.inter_subset_left : M ∩ K ⊆ M) hσ] with x hx
    rcases hx.1 with h1 | h1 <;> simp [h1]
  · intro ω
    have hMU : NullMeasurableSet M (volume.restrict U) := hM.mono Measure.restrict_le_self
    rw [hXω ω, rectifiableCurrentIntegral, hvol]
    calc ∫ x in M, θ x * ξ x ((ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x) ∂volume
        = ∫ x in M, θ x * σ x * (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x e ∂volume := by
          refine integral_congr_ae ?_
          filter_upwards [hσ] with x hx
          rw [hx.2]
          ring
      _ = ∫ x in U, M.indicator (fun x =>
            θ x * σ x * (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x e) x ∂volume := by
          rw [integral_indicator₀ hMU, Measure.restrict_restrict₀ hMU,
            Set.inter_eq_left.2 hT.subset]
      _ = ∫ x in U, M.indicator (fun x => θ x * σ x) x *
            (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x e ∂volume := by
          congr 1
          funext x
          by_cases hx : x ∈ M <;> simp [hx]

private theorem exists_int_of_integral_testForm_eq_mul :
    ∀ (m : ℕ) (U : Set (Eucl (m + 1))) (c : ℝ) (X : CurrentOn U (m + 1)), IsOpen U →
      U.Nonempty → IsIntegerMultiplicity X →
      (∀ ω : TestFormOn U (m + 1),
        X ω = c * ∫ x in U, (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x
          (fun i => EuclideanSpace.single i (1 : ℝ)) ∂volume) → ∃ k : ℤ, c = k := by
  intro m U c X hU hne hX hXc
  obtain ⟨u, hu_int, hu_loc, hu_rep⟩ := exists_integer_valued_density m U X hX
  have hcu : ∀ᵐ x ∂(volume : Measure (Eucl (m + 1))), x ∈ U → c = u x :=
    ae_eq_of_integral_testForm_eq m U (fun _ => c) u hU
      (fun K hK _ => integrableOn_const hK.measure_ne_top) hu_loc
      (fun ω => by rw [integral_const_mul, ← hXc]; exact hu_rep ω)
  by_contra hc
  have hnull : (volume : Measure (Eucl (m + 1))) U = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hcu, hu_int] with x hx ⟨k, hk⟩ hxU
    exact hc ⟨k, (hx hxU).trans hk⟩
  exact (hU.measure_pos volume hne).ne' hnull

private theorem isIntegerMultiplicity_of_ae_integer_multiplicity :
    ∀ (P n : ℕ) (U : Set (Eucl P)) (T : CurrentOn U n) (M : Set (Eucl P))
      (θ : Eucl P → ℝ) (ξ : Eucl P → NVector (Eucl P) n), IsRectifiableTriple U n M θ ξ →
      (∀ ω : TestFormOn U n, T ω = rectifiableCurrentIntegral n M θ ξ ω) →
      (∀ᵐ x ∂((μHE[n] : Measure (Eucl P)).restrict M), ∃ k : ℕ, θ x = k) →
      IsIntegerMultiplicity T := by
  intro P n U T M θ ξ hM hT hθ
  set M' : Set (Eucl P) := {x | x ∈ M ∧ ∃ k : ℕ, θ x = k}
  have hM'M : M' ⊆ M := fun x hx => hx.1
  have hae : M' =ᵐ[(μHE[n] : Measure (Eucl P))] M := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [(ae_restrict_iff'₀ hM.nullMeasurableSet).mp hθ] with x hx
    exact ⟨fun h => h.1, fun h => ⟨h, hx h⟩⟩
  have hrestrict : (μHE[n] : Measure (Eucl P)).restrict M' =
      (μHE[n] : Measure (Eucl P)).restrict M :=
    Measure.restrict_congr_set hae
  have hinv : ∀ (x : Eucl P) (r : ℝ), r ≠ 0 → ∀ z : Eucl P, x + r • blowUp x r z = z := by
    intro x r hr z
    simp only [blowUp, smul_smul, mul_inv_cancel₀ hr, one_smul, add_sub_cancel]
  have hnull : ∀ (x : Eucl P) (r : ℝ), r ≠ 0 → ∀ Z : Set (Eucl P),
      (μHE[n] : Measure (Eucl P)) Z = 0 → (μHE[n] : Measure (Eucl P)) (blowUp x r '' Z) = 0 := by
    open scoped Pointwise in
    intro x r hr Z hZ
    have himage : blowUp x r '' Z = r⁻¹ • (IsometryEquiv.subRight x '' Z) := by
      rw [← Set.image_smul, Set.image_image]
      rfl
    rw [himage, Measure.euclideanHausdorffMeasure_smul₀ n (inv_ne_zero hr),
      (IsometryEquiv.subRight x).isometry.euclideanHausdorffMeasure_image, hZ, smul_zero]
  have htan : ∀ (x : Eucl P) (L : Submodule ℝ (Eucl P)),
      HasWeightedApproximateTangentSpaceAt n M θ x L →
        HasWeightedApproximateTangentSpaceAt n M' θ x L := by
    intro x L hL
    refine ⟨hL.1, fun f => (hL.2 f).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hinj : Function.Injective (blowUp x r) :=
      Function.LeftInverse.injective (g := fun w => x + r • w) (hinv x r hr.ne')
    refine setIntegral_congr_set ?_
    rw [ae_eq_set, ← Set.image_sdiff hinj, ← Set.image_sdiff hinj]
    exact ⟨hnull x r hr.ne' _ (ae_eq_set.mp hae).2, hnull x r hr.ne' _ (ae_eq_set.mp hae).1⟩
  refine ⟨M', θ, ξ, ⟨hM'M.trans hM.subset, hM.nullMeasurableSet.congr hae.symm,
    hM.countablyRectifiable.mono hM'M, fun x hx => hM.pos x (hM'M hx),
    fun K hK hKU => (hM.integrableOn K hK hKU).mono_set (Set.inter_subset_inter_left K hM'M),
    ?_, ?_⟩, fun x hx => hx.2, fun ω => ?_⟩
  · rw [hrestrict]
    exact hM.aestronglyMeasurable
  · rw [hrestrict]
    filter_upwards [hM.orients] with x hx
    obtain ⟨τ, hτ, hL, hξ⟩ := hx
    exact ⟨τ, hτ, htan x _ hL, hξ⟩
  · rw [hT ω]
    unfold rectifiableCurrentIntegral
    rw [hrestrict]

theorem top_dimensional_integrality : ∀ (m : ℕ) (U : Set (Eucl (m + 1))), IsOpen U → ∀ (Tj : ℕ → CurrentOn U (m + 1)) (T : CurrentOn U (m + 1)), (∀ j, IsIntegerMultiplicity (Tj j)) → (∀ W, IsCompactlyContainedOpen W U → (⨆ j, ((Tj j).massOn W + (Tj j).boundary.massOn W)) < ∞) → WeaklyConvergesOn Tj T → IsIntegerMultiplicity T := by
  intro m
  classical
  obtain ⟨e, he⟩ : ∃ e : Fin (m+1) → Eucl (m+1), e = fun i => EuclideanSpace.single i (1:ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨dx, hdx⟩ : ∃ dx : Covector (Eucl (m+1)) (m+1),
      dx = wedgeCovectors (m+1) (fun i => (EuclideanSpace.proj i : Eucl (m+1) →L[ℝ] ℝ)) :=
    ⟨_, rfl⟩
  have hvol : (μHE[m+1] : Measure (Eucl (m+1))) = volume :=
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume (m+1)
  have hT0 : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
    simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true]
  have hbe : (⇑(EuclideanSpace.basisFun (Fin (m+1)) ℝ) : Fin (m+1) → Eucl (m+1)) = e := by
    rw [he]; funext i; simp only [EuclideanSpace.basisFun_apply]
  have hdxe : dx e = 1 := by
    rw [hdx, he, wedgeCovectors_apply_det]
    have : (Matrix.of fun i j => (EuclideanSpace.proj i : Eucl (m+1) →L[ℝ] ℝ)
        (EuclideanSpace.single j (1:ℝ))) = 1 := by
      ext i j
      simp only [PiLp.proj_apply, PiLp.single_apply, Matrix.of_apply, Matrix.one_apply]
    rw [this, Matrix.det_one]
  have hP1 : ∀ (α : Covector (Eucl (m+1)) (m+1)) (v : Fin (m+1) → Eucl (m+1)),
      α v = α e * dx v := by
    intro α v
    classical
    let b := (EuclideanSpace.basisFun (Fin (m+1)) ℝ).toBasis
    have hbe' : (⇑b : Fin (m+1) → Eucl (m+1)) = e := by
      rw [← hbe]; exact OrthonormalBasis.coe_toBasis _
    have h1 := AlternatingMap.eq_smul_basis_det b α.toAlternatingMap
    have h2 : α v = α ⇑b * b.det v := by
      have := congrArg (fun f => f v) h1
      simpa only [AlternatingMap.coe_mk, ContinuousMultilinearMap.coe_coe, ContinuousAlternatingMap.coe_toContinuousMultilinearMap, AlternatingMap.smul_apply, smul_eq_mul] using this
    rw [h2, hbe', hdx, wedgeCovectors_apply_det, Module.Basis.det_apply]
    congr 2
  have hP1' : ∀ (w : NVector (Eucl (m+1)) (m+1)) (α : Covector (Eucl (m+1)) (m+1)),
      w α = α e * w dx := by
    intro w α
    have hα : α = α e • dx := by
      ext v
      rw [hP1 α v]
      simp only [ContinuousAlternatingMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [hα]
    rw [map_smul, smul_eq_mul]
  have hP3 : ∀ τ : Fin (m+1) → Eucl (m+1), Orthonormal ℝ τ → dx τ = 1 ∨ dx τ = -1 := by
    intro τ hτ
    rw [hdx, wedgeCovectors_apply_det]
    set A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
      Matrix.of fun i j => (EuclideanSpace.proj i : Eucl (m+1) →L[ℝ] ℝ) (τ j) with hA
    have hAA : A.transpose * A = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply, ← (orthonormal_iff_ite.mp hτ) i j]
      simp only [PiLp.proj_apply, Matrix.transpose_apply, Matrix.of_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial, mul_comm, A]
    have hdet : A.det * A.det = 1 := by
      have := congrArg Matrix.det hAA
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    exact mul_self_eq_one_iff.mp hdet
  have hP5 : ∀ (P k : ℕ) (α : Covector (Eucl P) k) (B : ℝ), 0 ≤ B →
      (∀ I : Fin k → Fin P, |α (fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i))| ≤ B) →
      euclideanCovectorNorm α ≤ Real.sqrt ((P:ℝ)^k) * B := by
    intro P k α B hB h
    unfold euclideanCovectorNorm
    rw [show Real.sqrt ((P:ℝ)^k) * B = Real.sqrt ((P:ℝ)^k * B^2) by
      rw [Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg P) k), Real.sqrt_sq hB]]
    apply Real.sqrt_le_sqrt
    calc (∑ I : Fin k → Fin P, if StrictMono I then
            (α (fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i)))^2 else 0)
          ≤ ∑ _ : Fin k → Fin P, B^2 := by
            apply Finset.sum_le_sum
            intro I _
            split_ifs
            · exact sq_le_sq' (abs_le.mp (h I)).1 (abs_le.mp (h I)).2
            · exact sq_nonneg B
      _ = (P:ℝ)^k * B^2 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, nsmul_eq_mul, Nat.cast_pow]
  have hP6 : ∀ (P k : ℕ) (α : Covector (Eucl P) k) (c : ℝ),
      euclideanCovectorNorm (c • α) = |c| * euclideanCovectorNorm α := by
    intro P k α c
    unfold euclideanCovectorNorm
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c), Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro I _
    split_ifs <;> simp only [EuclideanSpace.basisFun_apply, ContinuousAlternatingMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_pow, mul_zero]
  have hP7 : ∀ (ψ : Eucl (m+1) → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → ∀ (z x : Eucl (m+1)),
      extDeriv (fun y => ψ y • dx.curryLeft z) x e = fderiv ℝ ψ x z := by
    intro ψ hψ z x
    have hψd : Differentiable ℝ ψ := hψ.differentiable hT0
    have hd : DifferentiableAt ℝ (fun y => ψ y • dx.curryLeft z) x := (hψd x).smul_const _
    rw [extDeriv_apply hd]
    have hterm : ∀ i : Fin (m+1),
        fderiv ℝ (fun y => (ψ y • dx.curryLeft z) (Fin.removeNth i e)) x (e i)
          = fderiv ℝ ψ x (e i) * dx (Matrix.vecCons z (Fin.removeNth i e)) := by
      intro i
      simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
        ContinuousAlternatingMap.curryLeft_apply_apply]
      rw [fderiv_mul_const (hψd x)]
      simp only [smul_apply, smul_eq_mul, mul_comm]
    simp only [hterm]
    have hP4 : ∀ g : Eucl (m+1) →L[ℝ] ℝ,
        ∑ i : Fin (m+1), (-1 : ℤ) ^ (i : ℕ) • (g (e i) * dx (Matrix.vecCons z (Fin.removeNth i e)))
          = g z * dx e := by
      intro g
      set F := ContinuousAlternatingMap.alternatizeUncurryFin (g.smulRight dx) with hF
      have h0 : F (Matrix.vecCons z e) = 0 := by
        apply F.toAlternatingMap.map_linearDependent
        intro hli
        have := hli.fintype_card_le_finrank
        simp only [Fintype.card_fin, finrank_euclideanSpace, add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero] at this
      have hrem : ∀ i : Fin (m+1), Fin.removeNth i.succ (Matrix.vecCons z e) =
          Matrix.vecCons z (Fin.removeNth i e) := by
        intro i
        funext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simp only [Fin.removeNth_apply, ne_eq, Fin.succ_ne_zero, not_false_eq_true, Fin.succAbove_ne_zero_zero, Matrix.cons_val_zero]
        · simp only [Fin.removeNth_apply, Fin.succ_succAbove_succ, Matrix.cons_val_succ]
      rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ] at h0
      simp only [hrem, ContinuousLinearMap.smulRight_apply, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.removeNth_zero, ContinuousAlternatingMap.smul_apply, Fin.val_zero,
        pow_zero, one_smul, Fin.val_succ, pow_succ] at h0
      rw [show Fin.tail (Matrix.vecCons z e) = e from Fin.tail_cons _ _] at h0
      have h1 : ∀ x : Fin (m+1),
          ((-1 : ℤ) ^ (x : ℕ) * -1) • g (e x) • dx (Matrix.vecCons z (x.removeNth e))
            = -((-1 : ℤ) ^ (x : ℕ) • (g (e x) * dx (Matrix.vecCons z (x.removeNth e)))) := by
        intro x; rw [mul_neg_one, neg_smul, smul_eq_mul]
      rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_neg_distrib, smul_eq_mul] at h0
      linarith
    rw [hP4, hdxe, mul_one]
  have hcoef_bd : ∀ (z : Eucl (m+1)) (I : Fin m → Fin (m+1)),
      |dx.curryLeft z (fun i => EuclideanSpace.basisFun (Fin (m+1)) ℝ (I i))| ≤ ‖dx‖ * ‖z‖ := by
    intro z I
    rw [ContinuousAlternatingMap.curryLeft_apply_apply]
    refine (dx.le_opNorm _).trans (le_of_eq ?_)
    rw [Fin.prod_univ_succ]
    simp only [EuclideanSpace.basisFun_apply, Matrix.cons_val_zero, Matrix.cons_val_succ, PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one]
  obtain ⟨κ, hκ0, hκN⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ z : Eucl (m+1),
      euclideanCovectorNorm (dx.curryLeft z) ≤ κ * ‖z‖ := by
    obtain ⟨κ₀, hκ₀, hκ₀N⟩ : ∃ κ₀ : ℝ, 0 ≤ κ₀ ∧ ∀ z : Eucl (m+1),
        euclideanCovectorNorm (dx.curryLeft z) ≤ κ₀ * (‖dx‖ * ‖z‖) :=
      ⟨_, Real.sqrt_nonneg _, fun z => hP5 (m+1) m (dx.curryLeft z) (‖dx‖ * ‖z‖)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hcoef_bd z)⟩
    refine ⟨κ₀ * ‖dx‖ + 1, add_pos_of_nonneg_of_pos (mul_nonneg hκ₀ (norm_nonneg _)) one_pos,
      fun z => (hκ₀N z).trans ?_⟩
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg z)
  have hform : ∀ (U' : Set (Eucl (m+1))) (k : ℕ) (a : Eucl (m+1) → ℝ) (c : Covector (Eucl (m+1)) k),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a → HasCompactSupport a → tsupport a ⊆ U' →
      ∃ ω : TestFormOn U' k, ∀ x, (ω : EuclideanForm (Eucl (m+1)) k) x = a x • c := by
    intro U' k a c ha hac haU
    exact ⟨⟨fun x => a x • c, ⟨⟨ha.smul contDiff_const, hac.smul_right⟩,
      (tsupport_smul_subset_left _ _).trans haU⟩⟩, fun x => rfl⟩
  have hmassb : ∀ (U' : Set (Eucl (m+1))) (k : ℕ) (S : CurrentOn U' k)
      (W : Set (Eucl (m+1))) (ω : TestFormOn U' k) (C : ℝ), 0 < C →
      tsupport (ω : EuclideanForm (Eucl (m+1)) k) ⊆ W →
      (∀ x, euclideanCovectorNorm ((ω : EuclideanForm (Eucl (m+1)) k) x) ≤ C) →
      S.massOn W ≠ ⊤ → |S ω| ≤ C * (S.massOn W).toReal := by
    intro U' k S W ω C hC hωW hωC hfin
    have hle : ∀ s : ℝ, |s| = 1 → s * S ω ≤ C * (S.massOn W).toReal := by
      intro s hs
      have hadm : ((C⁻¹ * s) • ω) ∈ massAdmissibleOn U' k W := by
        refine ⟨(tsupport_smul_subset_right (fun _ => C⁻¹ * s) _).trans hωW, fun x => ?_⟩
        change euclideanCovectorNorm ((C⁻¹ * s) • (ω : EuclideanForm (Eucl (m+1)) k) x) ≤ 1
        rw [hP6, abs_mul, hs, mul_one, abs_of_pos (inv_pos.2 hC), inv_mul_le_iff₀ hC, mul_one]
        exact hωC x
      have h := (ENNReal.ofReal_le_iff_le_toReal hfin).1 (S.le_massOn hadm)
      rw [map_smul, smul_eq_mul] at h
      calc s * S ω = C * (C⁻¹ * s * S ω) := by rw [mul_assoc C⁻¹, mul_inv_cancel_left₀ hC.ne']
        _ ≤ C * (S.massOn W).toReal := mul_le_mul_of_nonneg_left h hC.le
    have h1 := hle (-1) (by rw [abs_neg, abs_one])
    have h2 := hle 1 abs_one
    rw [neg_one_mul] at h1
    rw [one_mul] at h2
    exact abs_le.2 ⟨by linarith only [h1], h2⟩
  have hL5 : ∀ (f : Eucl (m+1) → ℝ) (K V : Set (Eucl (m+1))) (c : ℝ), Measurable f →
    IsCompact K → IsOpen V → K ⊆ V →
    (∀ K' : Set (Eucl (m+1)), IsCompact K' → K' ⊆ V → IntegrableOn f K') →
    (∀ ψ : Eucl (m+1) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
      (∀ x, |ψ x| ≤ 1) → ∫ x, f x * ψ x ≤ c) →
    ∫⁻ x in K, ‖f x‖ₑ ≤ ENNReal.ofReal c := by
    intro f K V c hf hK hV hKV hint hdual
    obtain ⟨r, hr0, hrV⟩ := hK.exists_cthickening_subset_open hV hKV
    have hK₁ : IsCompact (cthickening r K) := hK.cthickening
    have hfK₁ : IntegrableOn f (cthickening r K) := hint _ hK₁ hrV
    have claimA : ∀ C₁ C₂ : Set (Eucl (m+1)), IsCompact C₁ → IsCompact C₂ → C₁ ⊆ K → C₂ ⊆ K →
        Disjoint C₁ C₂ → (∫ x in C₁, f x) - (∫ x in C₂, f x) ≤ c := by
      intro C₁ C₂ hC₁ hC₂ hC₁K hC₂K hC12
      obtain ⟨δ, hδ0, hδ⟩ := hC12.exists_thickenings hC₁ hC₂.isClosed
      let u : ℕ → ℝ := fun k => min δ r / (k + 2)
      have hu : u = (fun k => min δ r / (k + 2) : ℕ → ℝ) := rfl
      have hu0 : ∀ k, 0 < u k := fun k => div_pos (lt_min hδ0 hr0)
        (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) two_pos)
      have huδ : ∀ k, u k ≤ δ := fun k => (div_le_self (lt_min hδ0 hr0).le
        (le_add_of_nonneg_of_le (Nat.cast_nonneg k) one_le_two)).trans (min_le_left _ _)
      have hur : ∀ k, u k ≤ r := fun k => (div_le_self (lt_min hδ0 hr0).le
        (le_add_of_nonneg_of_le (Nat.cast_nonneg k) one_le_two)).trans (min_le_right _ _)
      have hulim : Tendsto u atTop (𝓝 0) := by
        have : Tendsto (fun k : ℕ => ((k:ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        simpa only [u, div_eq_mul_inv, mul_zero] using this.const_mul (min δ r)
      have hg : ∀ (C : Set (Eucl (m+1))), IsClosed C → ∀ k, ∃ g : Eucl (m+1) → ℝ,
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧ range g ⊆ Icc 0 1 ∧ Function.support g = thickening (u k) C ∧ ∀ x, x ∈ C ↔ g x = 1 := by
        intro C hC k
        exact exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
          isOpen_thickening hC (self_subset_thickening (hu0 k) C)
      choose g₁ hg₁s hg₁r hg₁supp hg₁1 using hg C₁ hC₁.isClosed
      choose g₂ hg₂s hg₂r hg₂supp hg₂1 using hg C₂ hC₂.isClosed
      have hdisjk : ∀ k, Disjoint (thickening (u k) C₁) (thickening (u k) C₂) := fun k =>
        hδ.mono (thickening_mono (huδ k) _) (thickening_mono (huδ k) _)
      have hrange : ∀ (g : ℕ → Eucl (m+1) → ℝ), (∀ k, range (g k) ⊆ Icc 0 1) → ∀ k x,
          0 ≤ g k x ∧ g k x ≤ 1 := fun g h k x => h k (mem_range_self x)
      let ψ : ℕ → Eucl (m+1) → ℝ := fun k x => g₁ k x - g₂ k x
      have hψ : ψ = fun k x => g₁ k x - g₂ k x := rfl
      have hsuppψ : ∀ k, Function.support (ψ k) ⊆ thickening (u k) K := by
        intro k x hx
        by_contra hxK
        have h1 : g₁ k x = 0 := by
          by_contra h; exact hxK (thickening_subset_of_subset _ hC₁K ((hg₁supp k) ▸ h))
        have h2 : g₂ k x = 0 := by
          by_contra h; exact hxK (thickening_subset_of_subset _ hC₂K ((hg₂supp k) ▸ h))
        exact hx (by simp only [h1, h2, sub_self, ψ])
      have htsuppψ : ∀ k, tsupport (ψ k) ⊆ cthickening r K := fun k =>
        (closure_mono (hsuppψ k)).trans ((closure_thickening_subset_cthickening _ _).trans
          (cthickening_mono (hur k) _))
      have hψbound : ∀ k x, |ψ k x| ≤ 1 := by
        intro k x
        have a1 := hrange g₁ hg₁r k x
        have a2 := hrange g₂ hg₂r k x
        by_cases hx1 : g₁ k x = 0
        · simp only [ψ, hx1, zero_sub, abs_neg]; rw [abs_of_nonneg a2.1]; exact a2.2
        · have hx2 : g₂ k x = 0 := by
            by_contra h
            have m1 : x ∈ thickening (u k) C₁ := (hg₁supp k) ▸ hx1
            have m2 : x ∈ thickening (u k) C₂ := (hg₂supp k) ▸ h
            exact (hdisjk k).le_bot ⟨m1, m2⟩
          simp only [ψ, hx2, sub_zero]; rw [abs_of_nonneg a1.1]; exact a1.2
      have hle : ∀ k, ∫ x, f x * ψ k x ≤ c := fun k =>
        hdual (ψ k) ((hg₁s k).sub (hg₂s k))
          (IsCompact.of_isClosed_subset hK₁ (isClosed_tsupport _) (htsuppψ k))
          ((htsuppψ k).trans hrV) (hψbound k)
      have hlim : ∀ x, Tendsto (fun k => f x * ψ k x) atTop
          (𝓝 (f x * (C₁.indicator 1 x - C₂.indicator 1 x))) := by
        intro x
        apply Tendsto.const_mul
        by_cases hx1 : x ∈ C₁
        · have hx2 : x ∉ C₂ := fun h => hC12.le_bot ⟨hx1, h⟩
          have : ∀ k, ψ k x = 1 := by
            intro k
            have e1 : g₁ k x = 1 := (hg₁1 k x).1 hx1
            have e2 : g₂ k x = 0 := by
              by_contra h
              have m2 : x ∈ thickening (u k) C₂ := (hg₂supp k) ▸ h
              exact (hdisjk k).le_bot ⟨self_subset_thickening (hu0 k) _ hx1, m2⟩
            simp only [e1, e2, sub_zero, ψ]
          simp only [this, indicator_of_mem hx1, indicator_of_notMem hx2]
          simp only [Pi.one_apply, sub_zero, tendsto_const_nhds_iff]
        · by_cases hx2 : x ∈ C₂
          · have : ∀ k, ψ k x = -1 := by
              intro k
              have e2 : g₂ k x = 1 := (hg₂1 k x).1 hx2
              have e1 : g₁ k x = 0 := by
                by_contra h
                have m1 : x ∈ thickening (u k) C₁ := (hg₁supp k) ▸ h
                exact (hdisjk k).le_bot ⟨m1, self_subset_thickening (hu0 k) _ hx2⟩
              simp only [e1, e2, zero_sub, ψ]
            simp only [this, indicator_of_mem hx2, indicator_of_notMem hx1]
            simp only [Pi.one_apply, zero_sub, tendsto_const_nhds_iff]
          · simp only [indicator_of_notMem hx1, indicator_of_notMem hx2, sub_zero]
            have hev : ∀ (C : Set (Eucl (m+1))) (g : ℕ → Eucl (m+1) → ℝ), IsClosed C → x ∉ C →
                (∀ k, Function.support (g k) = thickening (u k) C) → ∀ᶠ k in atTop, g k x = 0 := by
              intro C g hC hxC hgs
              obtain ⟨ε, εpos, hε⟩ : ∃ ε, 0 < ε ∧ x ∉ thickening ε C := by
                rw [← hC.closure_eq, closure_eq_iInter_thickening C] at hxC
                simpa only [mem_iInter, not_forall, not_imp, exists_prop] using hxC
              filter_upwards [(tendsto_order.1 hulim).2 _ εpos] with k hk
              rw [← Function.notMem_support, hgs]
              exact fun h => hε (thickening_mono hk.le C h)
            apply tendsto_const_nhds.congr'
            filter_upwards [hev C₁ g₁ hC₁.isClosed hx1 hg₁supp, hev C₂ g₂ hC₂.isClosed hx2 hg₂supp]
              with k h1 h2
            simp only [h1, h2, sub_self, ψ]
      have hdom : Tendsto (fun k => ∫ x, f x * ψ k x) atTop
          (𝓝 (∫ x, f x * (C₁.indicator 1 x - C₂.indicator 1 x))) := by
        refine tendsto_integral_of_dominated_convergence (fun x => (cthickening r K).indicator
          (fun x => ‖f x‖) x) (fun k => ?_) ?_ (fun k => ?_) (Eventually.of_forall hlim)
        · exact hf.aestronglyMeasurable.mul
            ((hg₁s k).continuous.sub (hg₂s k).continuous).aestronglyMeasurable
        · exact (integrable_indicator_iff hK₁.measurableSet).2 hfK₁.norm
        · refine Eventually.of_forall (fun x => ?_)
          by_cases hx : x ∈ cthickening r K
          · rw [indicator_of_mem hx, norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using hψbound k x)
          · have : ψ k x = 0 := by
              by_contra h
              exact hx ((subset_tsupport _).trans (htsuppψ k) h)
            simp only [this, mul_zero, norm_zero, Real.norm_eq_abs, indicator_of_notMem hx, Std.le_refl]
      have hval : ∫ x, f x * (C₁.indicator 1 x - C₂.indicator 1 x) =
          (∫ x in C₁, f x) - (∫ x in C₂, f x) := by
        have e : (fun x => f x * (C₁.indicator 1 x - C₂.indicator 1 x)) =
            fun x => C₁.indicator f x - C₂.indicator f x := by
          funext x
          by_cases h1 : x ∈ C₁ <;> by_cases h2 : x ∈ C₂ <;> simp only [h1, indicator_of_mem, Pi.one_apply, h2, sub_self, mul_zero, not_false_eq_true, indicator_of_notMem, sub_zero, mul_one, zero_sub, mul_neg]
        rw [e, integral_sub ((integrable_indicator_iff hC₁.measurableSet).2 (hint C₁ hC₁ (hC₁K.trans hKV)))
          ((integrable_indicator_iff hC₂.measurableSet).2 (hint C₂ hC₂ (hC₂K.trans hKV))),
          integral_indicator hC₁.measurableSet, integral_indicator hC₂.measurableSet]
      rw [← hval]
      exact le_of_tendsto' hdom hle
    have hfK : IntegrableOn f K := hint K hK hKV
    refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
    let F : Eucl (m+1) → ℝ≥0∞ := K.indicator (fun x => ‖f x‖ₑ)
    have hF : F = K.indicator (fun x => ‖f x‖ₑ) := rfl
    have hFfin : ∫⁻ x, F x ≠ ⊤ := by
      rw [lintegral_indicator hK.measurableSet]
      exact hfK.hasFiniteIntegral.ne
    have hε2 : ((ε : ℝ≥0∞) / 2) ≠ 0 := by
      simpa only [ne_eq, ENNReal.div_eq_zero_iff, ENNReal.coe_eq_zero, ENNReal.ofNat_ne_top, or_false] using hε.ne'
    obtain ⟨η, hη0, hη⟩ := exists_pos_setLIntegral_lt_of_measure_lt hFfin hε2
    let Pset := K ∩ {x | 0 ≤ f x}
    have hPset : Pset = K ∩ {x | 0 ≤ f x} := rfl
    let Nset := K ∩ {x | f x < 0}
    have hNset : Nset = K ∩ {x | f x < 0} := rfl
    have hPm : MeasurableSet Pset := hK.measurableSet.inter (measurableSet_le measurable_const hf)
    have hNm : MeasurableSet Nset := hK.measurableSet.inter (measurableSet_lt hf measurable_const)
    have hKfin : volume K ≠ ⊤ := hK.measure_lt_top.ne
    obtain ⟨C₁, hC₁P, hC₁, hC₁η⟩ := hPm.exists_isCompact_sdiff_lt
      (measure_ne_top_of_subset inter_subset_left hKfin) hη0.ne'
    obtain ⟨C₂, hC₂N, hC₂, hC₂η⟩ := hNm.exists_isCompact_sdiff_lt
      (measure_ne_top_of_subset inter_subset_left hKfin) hη0.ne'
    have hC₁K : C₁ ⊆ K := hC₁P.trans inter_subset_left
    have hC₂K : C₂ ⊆ K := hC₂N.trans inter_subset_left
    have hdisj : Disjoint C₁ C₂ := by
      rw [Set.disjoint_left]
      intro x h1 h2
      have a1 : 0 ≤ f x := (hC₁P h1).2
      have a2 : f x < 0 := (hC₂N h2).2
      exact absurd a1 (not_le.2 a2)
    have hA := claimA C₁ C₂ hC₁ hC₂ hC₁K hC₂K hdisj
    have hrem : ∀ A : Set (Eucl (m+1)), MeasurableSet A → A ⊆ K → volume A < η →
        ∫⁻ x in A, ‖f x‖ₑ < (ε : ℝ≥0∞) / 2 := by
      intro A hAm hAK hAη
      calc ∫⁻ x in A, ‖f x‖ₑ = ∫⁻ x in A, F x :=
            setLIntegral_congr_fun hAm (fun x hx => by simp only [indicator_of_mem (hAK hx), F])
        _ < (ε : ℝ≥0∞) / 2 := hη A hAη
    have r1 := hrem (Pset \ C₁) (hPm.diff hC₁.measurableSet) (sdiff_subset.trans inter_subset_left) hC₁η
    have r2 := hrem (Nset \ C₂) (hNm.diff hC₂.measurableSet) (sdiff_subset.trans inter_subset_left) hC₂η
    have e1 : ∫⁻ x in C₁, ‖f x‖ₑ = ENNReal.ofReal (∫ x in C₁, f x) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hint C₁ hC₁ (hC₁K.trans hKV))
        ((ae_restrict_iff' hC₁.measurableSet).2 (Eventually.of_forall (fun x hx => (hC₁P hx).2)))]
      exact setLIntegral_congr_fun hC₁.measurableSet (fun x hx => by
        rw [Real.enorm_of_nonneg (hC₁P hx).2])
    have e2 : ∫⁻ x in C₂, ‖f x‖ₑ = ENNReal.ofReal (-(∫ x in C₂, f x)) := by
      have hneg : IntegrableOn (fun x => -f x) C₂ := (hint C₂ hC₂ (hC₂K.trans hKV)).neg
      rw [← integral_neg, ofReal_integral_eq_lintegral_ofReal hneg
        ((ae_restrict_iff' hC₂.measurableSet).2 (Eventually.of_forall (fun x hx =>
          (neg_nonneg.2 (hC₂N hx).2.le))))]
      refine setLIntegral_congr_fun hC₂.measurableSet (fun x hx => ?_)
      rw [← enorm_neg (f x), Real.enorm_of_nonneg (neg_nonneg.2 (hC₂N hx).2.le)]
    have hKsplit : K = (C₁ ∪ (Pset \ C₁)) ∪ (C₂ ∪ (Nset \ C₂)) := by
      ext x
      constructor
      · intro hx
        by_cases h : 0 ≤ f x
        · by_cases h1 : x ∈ C₁
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr ⟨⟨hx, h⟩, h1⟩)
        · by_cases h2 : x ∈ C₂
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨⟨hx, lt_of_not_ge h⟩, h2⟩)
      · rintro ((h | h) | (h | h))
        · exact hC₁K h
        · exact h.1.1
        · exact hC₂K h
        · exact h.1.1
    have hle1 : ∫⁻ x in K, ‖f x‖ₑ ≤ ((∫⁻ x in C₁, ‖f x‖ₑ) + (∫⁻ x in Pset \ C₁, ‖f x‖ₑ)) +
        ((∫⁻ x in C₂, ‖f x‖ₑ) + (∫⁻ x in Nset \ C₂, ‖f x‖ₑ)) := by
      conv_lhs => rw [hKsplit]
      refine (lintegral_union_le (fun x => ‖f x‖ₑ) _ _).trans (add_le_add ?_ ?_)
      · exact lintegral_union_le (fun x => ‖f x‖ₑ) C₁ (Pset \ C₁)
      · exact lintegral_union_le (fun x => ‖f x‖ₑ) C₂ (Nset \ C₂)
    have hsum : ENNReal.ofReal (∫ x in C₁, f x) + ENNReal.ofReal (-(∫ x in C₂, f x)) ≤ ENNReal.ofReal c := by
      have p1 : 0 ≤ ∫ x in C₁, f x := setIntegral_nonneg hC₁.measurableSet (fun x hx => (hC₁P hx).2)
      have p2 : 0 ≤ -(∫ x in C₂, f x) :=
        neg_nonneg.2 (setIntegral_nonpos hC₂.measurableSet (fun x hx => (hC₂N hx).2.le))
      rw [← ENNReal.ofReal_add p1 p2, ← sub_eq_add_neg]
      exact ENNReal.ofReal_le_ofReal hA
    calc ∫⁻ x in K, ‖f x‖ₑ ≤ ((∫⁻ x in C₁, ‖f x‖ₑ) + (∫⁻ x in Pset \ C₁, ‖f x‖ₑ)) +
        ((∫⁻ x in C₂, ‖f x‖ₑ) + (∫⁻ x in Nset \ C₂, ‖f x‖ₑ)) := hle1
      _ ≤ (ENNReal.ofReal (∫ x in C₁, f x) + (ε : ℝ≥0∞) / 2) +
          (ENNReal.ofReal (-(∫ x in C₂, f x)) + (ε : ℝ≥0∞) / 2) := by
        exact add_le_add (add_le_add e1.le r1.le) (add_le_add e2.le r2.le)
      _ = (ENNReal.ofReal (∫ x in C₁, f x) + ENNReal.ofReal (-(∫ x in C₂, f x))) +
          ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := add_add_add_comm _ _ _ _
      _ ≤ ENNReal.ofReal c + ε := add_le_add hsum (ENNReal.add_halves _).le
  have hTE : ∀ (β : Eucl (m+1) → ℝ) (K V : Set (Eucl (m+1))) (δ B : ℝ), Measurable β → IsCompact K → IsOpen V →
    0 < δ → cthickening (2 * δ) K ⊆ V →
    (∀ K' : Set (Eucl (m+1)), IsCompact K' → K' ⊆ V → IntegrableOn β K') →
    (∀ (ψ : Eucl (m+1) → ℝ) (z : Eucl (m+1)), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
      (∀ x, |ψ x| ≤ 1) → |∫ x, β x * fderiv ℝ ψ x z| ≤ ‖z‖ * B) →
    ∀ z : Eucl (m+1), ‖z‖ ≤ δ → ∫⁻ x in K, ‖β x - β (x - z)‖ₑ ≤ ENNReal.ofReal (‖z‖ * B) := by
    intro β K V δ B hβ hK hV hδ hKV hint hH z hz
    have hshift : ∀ y ∈ thickening δ K, ∀ t : ℝ, |t| ≤ 1 → y - t • z ∈ cthickening (2 * δ) K := by
      intro y hy t ht
      obtain ⟨x, hxK, hyx⟩ := mem_thickening_iff.1 hy
      apply mem_cthickening_of_dist_le _ x _ _ hxK
      have h1 : ‖t • z‖ ≤ δ := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |t| * ‖z‖ ≤ 1 * δ := mul_le_mul ht hz (norm_nonneg _) zero_le_one
          _ = δ := one_mul δ
      calc dist (y - t • z) x = ‖(y - x) - t • z‖ := by rw [dist_eq_norm, sub_right_comm]
        _ ≤ ‖y - x‖ + ‖t • z‖ := norm_sub_le _ _
        _ ≤ δ + δ := add_le_add (by rw [← dist_eq_norm]; exact hyx.le) h1
        _ = 2 * δ := (two_mul δ).symm
    have hK2 : IsCompact (cthickening (2 * δ) K) := hK.cthickening
    have hβK2 : IntegrableOn β (cthickening (2 * δ) K) := hint _ hK2 hKV
    have htrans : ∀ K' : Set (Eucl (m+1)), IsCompact K' → K' ⊆ thickening δ K →
        IntegrableOn (fun x => β (x - z)) K' := by
      intro K' hK' hK'V
      have hS : (fun x => x - z) '' K' ⊆ cthickening (2 * δ) K := by
        rintro _ ⟨x, hx, rfl⟩
        simpa only [one_smul] using hshift x (hK'V hx) 1 abs_one.le
      have hSc : IsCompact ((fun x => x - z) '' K') := hK'.image (continuous_id.sub continuous_const)
      have hI : Integrable (((fun x => x - z) '' K').indicator β) :=
        (integrable_indicator_iff hSc.measurableSet).2 (hβK2.mono_set hS)
      refine (hI.comp_sub_right z).integrableOn.congr_fun (fun x hx => ?_) hK'.measurableSet
      simp only
      rw [indicator_of_mem (show x - z ∈ (fun x => x - z) '' K' from ⟨x, hx, rfl⟩)]
    apply hL5 (fun x => β x - β (x - z)) K (thickening δ K) (‖z‖ * B)
      (hβ.sub (hβ.comp (measurable_id.sub_const z))) hK isOpen_thickening (self_subset_thickening hδ K)
    · intro K' hK' hK'V
      exact (hint K' hK' (fun y hy => hKV (by simpa only [zero_smul, sub_zero] using hshift y (hK'V hy) 0 (abs_zero.trans_le zero_le_one)))).sub
        (htrans K' hK' hK'V)
    · intro ψ hψ hψc hψV hψ1
      have hψd : Differentiable ℝ ψ := hψ.differentiable hT0
      have hKψ : IsCompact (tsupport ψ) := hψc
      have hKψV : tsupport ψ ⊆ V := fun y hy => hKV (by simpa only [zero_smul, sub_zero] using hshift y (hψV hy) 0 (abs_zero.trans_le zero_le_one))
      have hI1 : Integrable (fun x => β x * ψ x) := by
        rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport ψ)]
        · exact (hint _ hKψ hKψV).mul_continuousOn hψ.continuous.continuousOn hKψ
        · intro x hx; exact subset_tsupport _ (right_ne_zero_of_mul hx)
      have hI2 : Integrable (fun x => β (x - z) * ψ x) := by
        rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport ψ)]
        · exact (htrans _ hKψ hψV).mul_continuousOn hψ.continuous.continuousOn hKψ
        · intro x hx; exact subset_tsupport _ (right_ne_zero_of_mul hx)
      have hI3 : Integrable (fun y => β y * ψ (y + z)) := by
        have := hI2.comp_add_right z
        simpa only [add_sub_cancel_right] using this
      have hshiftint : ∫ x, β (x - z) * ψ x = ∫ y, β y * ψ (y + z) := by
        have := integral_sub_right_eq_self (μ := (volume : Measure (Eucl (m+1))))
          (fun y => β y * ψ (y + z)) z
        simpa only [sub_add_cancel] using this
      have hsplit : ∫ x, (β x - β (x - z)) * ψ x = -∫ y, β y * (ψ (y + z) - ψ y) := by
        have e1 : (fun x => (β x - β (x - z)) * ψ x) = fun x => β x * ψ x - β (x - z) * ψ x := by
          funext x; ring
        have e2 : (fun y => β y * (ψ (y + z) - ψ y)) = fun y => β y * ψ (y + z) - β y * ψ y := by
          funext y; ring
        rw [e1, e2, integral_sub hI1 hI2, integral_sub hI3 hI1, hshiftint]
        ring
      let D : ℝ → Eucl (m+1) → ℝ := fun t y => β y * fderiv ℝ ψ (y + t • z) z
      have hD : D = fun t y => β y * fderiv ℝ ψ (y + t • z) z := rfl
      have hFTC : ∀ y, ψ (y + z) - ψ y = ∫ t in (0:ℝ)..1, fderiv ℝ ψ (y + t • z) z := by
        intro y
        have hderiv : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => ψ (y + t • z))
            (fderiv ℝ ψ (y + t • z) z) t := by
          intro t _
          have h1 : HasDerivAt (fun t : ℝ => y + t • z) z t := by
            simpa only [hasDerivAt_const_add_iff, id_eq, one_smul] using ((hasDerivAt_id t).smul_const z).const_add y
          exact (hψd (y + t • z)).hasFDerivAt.comp_hasDerivAt t h1
        have hcont : Continuous (fun t : ℝ => fderiv ℝ ψ (y + t • z) z) :=
          ((hψ.continuous_fderiv hT0).comp (continuous_const.add
            (continuous_id.smul continuous_const))).clm_apply continuous_const
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
        simp only [one_smul, zero_smul, add_zero]
      obtain ⟨C, hC⟩ := (hψc.fderiv ℝ).exists_bound_of_continuous (hψ.continuous_fderiv hT0)
      have : IsFiniteMeasure (volume.restrict (uIoc (0:ℝ) 1)) :=
        isFiniteMeasure_restrict.2 (by simp only [uIoc, zero_le_one, inf_of_le_left, sup_of_le_right, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, ne_eq, ENNReal.one_ne_top, not_false_eq_true])
      have hmem : ∀ᵐ p ∂((volume.restrict (uIoc (0:ℝ) 1)).prod (volume : Measure (Eucl (m+1)))),
          p.1 ∈ uIoc (0:ℝ) 1 := by
        have e : (volume.restrict (uIoc (0:ℝ) 1)).prod (volume : Measure (Eucl (m+1))) =
            ((volume : Measure ℝ).prod (volume : Measure (Eucl (m+1)))).restrict (uIoc 0 1 ×ˢ univ) := by
          rw [← Measure.prod_restrict, Measure.restrict_univ]
        rw [e]
        filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod MeasurableSet.univ)] with p hp
        exact hp.1
      have hfz : ∀ x, x ∉ tsupport ψ → fderiv ℝ ψ x = 0 := fun x hx =>
        image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_fderiv_subset ℝ h))
      have hDint : Integrable (Function.uncurry D) ((volume.restrict (uIoc (0:ℝ) 1)).prod volume) := by
        have hbound : Integrable (fun p : ℝ × Eucl (m+1) =>
            (C * ‖z‖) * (cthickening (2 * δ) K).indicator (fun y => ‖β y‖) p.2)
            ((volume.restrict (uIoc (0:ℝ) 1)).prod volume) := by
          have h1 : Integrable (fun _ : ℝ => C * ‖z‖) (volume.restrict (uIoc (0:ℝ) 1)) :=
            integrable_const _
          have h2 : Integrable ((cthickening (2 * δ) K).indicator (fun y => ‖β y‖)) :=
            (integrable_indicator_iff hK2.measurableSet).2 hβK2.norm
          exact h1.mul_prod h2
        refine hbound.mono' ?_ ?_
        · exact ((hβ.comp measurable_snd).aestronglyMeasurable).mul
            (((hψ.continuous_fderiv hT0).comp (continuous_snd.add
              (continuous_fst.smul continuous_const))).clm_apply continuous_const).aestronglyMeasurable
        · filter_upwards [hmem] with p hp
          rcases p with ⟨t, y⟩
          have ht1 : |t| ≤ 1 := by
            rw [uIoc_of_le zero_le_one] at hp
            rw [abs_of_pos hp.1]; exact hp.2
          simp only [Function.uncurry_apply_pair, D, norm_mul]
          by_cases hy : y ∈ cthickening (2 * δ) K
          · rw [indicator_of_mem hy]
            calc ‖β y‖ * ‖fderiv ℝ ψ (y + t • z) z‖ ≤ ‖β y‖ * (C * ‖z‖) :=
                  mul_le_mul_of_nonneg_left (((fderiv ℝ ψ (y + t • z)).le_opNorm z).trans
                    (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))) (norm_nonneg _)
              _ = C * ‖z‖ * ‖β y‖ := by ring
          · have hnot : y + t • z ∉ tsupport ψ := by
              intro h
              apply hy
              simpa only [add_sub_cancel_right] using hshift (y + t • z) (hψV h) t ht1
            rw [hfz _ hnot, indicator_of_notMem hy]
            simp only [Real.norm_eq_abs, _root_.zero_apply, norm_zero, mul_zero, Std.le_refl]
      have hswap : ∫ y, β y * (ψ (y + z) - ψ y) = ∫ t in (0:ℝ)..1, ∫ y, D t y := by
        rw [intervalIntegral_integral_swap hDint]
        congr 1
        funext y
        rw [hFTC y, ← intervalIntegral.integral_const_mul]
      have hbd : ∀ t ∈ uIoc (0:ℝ) 1, ‖∫ y, D t y‖ ≤ ‖z‖ * B := by
        intro t ht
        have ht1 : |t| ≤ 1 := by
          rw [uIoc_of_le zero_le_one] at ht
          rw [abs_of_pos ht.1]; exact ht.2
        have hts : tsupport (fun y => ψ (y + t • z)) ⊆ V := by
          have e : (fun y => ψ (y + t • z)) = ψ ∘ (Homeomorph.addRight (t • z)) := rfl
          rw [e, tsupport_comp_eq_preimage]
          intro y hy
          apply hKV
          simpa only [add_sub_cancel_right] using hshift (y + t • z) (hψV hy) t ht1
        have h := hH (fun y => ψ (y + t • z)) z (hψ.comp (contDiff_id.add contDiff_const))
          (hψc.comp_homeomorph (Homeomorph.addRight (t • z))) hts (fun x => hψ1 _)
        simp only [fderiv_comp_add_right] at h
        rw [Real.norm_eq_abs]
        exact h
      have hfinal := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [hsplit, hswap]
      rw [Real.norm_eq_abs] at hfinal
      have : |∫ t in (0:ℝ)..1, ∫ y, D t y| ≤ ‖z‖ * B := by simpa only [sub_zero, abs_one, mul_one] using hfinal
      exact (neg_le_abs _).trans this
  have hR4 : ∀ (β : ℕ → Eucl (m+1) → ℝ) (K V : Set (Eucl (m+1))) (δ B : ℝ),
    (∀ j, Measurable (β j)) → IsCompact K → IsOpen V → 0 < δ → cthickening δ K ⊆ V → 0 ≤ B →
    (∀ j (K' : Set (Eucl (m+1))), IsCompact K' → K' ⊆ V → IntegrableOn (β j) K') →
    (∀ j (z : Eucl (m+1)), ‖z‖ ≤ δ → ∫⁻ x in K, ‖β j x - β j (x - z)‖ₑ ≤ ENNReal.ofReal (‖z‖ * B)) →
    (∀ φ : Eucl (m+1) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ closedBall 0 δ →
      (∃ A : ℝ, ∀ j, ∀ x ∈ K, |∫ y, β j y * φ (x - y)| ≤ A) ∧
      ∀ x ∈ K, ∃ L : ℝ, Tendsto (fun j => ∫ y, β j y * φ (x - y)) atTop (𝓝 L)) →
    ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      ∫⁻ x in K, ‖β j x - β k x‖ₑ ≤ ENNReal.ofReal η := by
    intro β K V δ B hβ hK hV hδ hKV hB hint hTE hmoll η hη
    have hB1 : 0 < B + 1 := add_pos_of_nonneg_of_pos hB one_pos
    have hη4 : 0 < η / 4 / (B + 1) := div_pos (div_pos hη four_pos) hB1
    let ε : ℝ := min δ (η / 4 / (B + 1))
    have hε0 : 0 < ε := lt_min hδ hη4
    have hεδ : ε ≤ δ := min_le_left _ _
    have hεB : ε * B ≤ η / 4 :=
      calc ε * B ≤ η / 4 / (B + 1) * (B + 1) :=
            mul_le_mul (min_le_right _ _) (le_add_of_nonneg_right zero_le_one) hB hη4.le
        _ = η / 4 := div_mul_cancel₀ _ hB1.ne'
    let b : ContDiffBump (0 : Eucl (m+1)) := ⟨ε / 2, ε, half_pos hε0, half_lt_self hε0⟩
    have hbint : Integrable (b : Eucl (m+1) → ℝ) := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
    have hbpos : 0 < ∫ x, (b : Eucl (m+1) → ℝ) x := by
      rw [integral_pos_iff_support_of_nonneg (fun x => b.nonneg) hbint, b.support_eq]
      exact measure_ball_pos _ _ hε0
    let I := ∫ x, (b : Eucl (m+1) → ℝ) x
    have hI : I = ∫ x, (b : Eucl (m+1) → ℝ) x := rfl
    let φ : Eucl (m+1) → ℝ := fun x => I⁻¹ * b x
    have hφ : φ = fun x => I⁻¹ * b x := rfl
    have hφs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := contDiff_const.mul b.contDiff
    have hφc : HasCompactSupport φ := b.hasCompactSupport.mul_left
    have hφnn : ∀ x, 0 ≤ φ x := fun x => mul_nonneg (inv_nonneg.2 hbpos.le) b.nonneg
    have hφint : ∫ x, φ x = 1 := by
      rw [hφ, integral_const_mul, ← hI, inv_mul_cancel₀ hbpos.ne']
    have hφsupp : ∀ z, φ z ≠ 0 → ‖z‖ ≤ ε := by
      intro z hz
      have : z ∈ Function.support (b : Eucl (m+1) → ℝ) := by
        intro h; exact hz (by simp only [h, mul_zero, φ])
      rw [b.support_eq] at this
      simpa only [ge_iff_le] using (mem_ball_zero_iff.1 this).le
    have hφts : tsupport φ ⊆ closedBall 0 δ := by
      refine (tsupport_mul_subset_right).trans ?_
      rw [b.tsupport_eq]
      exact closedBall_subset_closedBall hεδ
    obtain ⟨⟨A, hA⟩, hlim⟩ := hmoll φ hφs hφc hφts
    let G : ℕ → Eucl (m+1) → ℝ := fun j x => ∫ y, β j y * φ (x - y)
    have hG : G = fun j x => ∫ y, β j y * φ (x - y) := rfl
    have hφc0 : Continuous φ := hφs.continuous
    have hGm : ∀ j, Measurable (G j) := by
      intro j
      have : StronglyMeasurable (Function.uncurry (fun x y => β j y * φ (x - y))) :=
        (((hβ j).comp measurable_snd).mul
          (hφc0.measurable.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
      exact (this.integral_prod_right).measurable
    have herr : ∀ j, ∫⁻ x in K, ‖β j x - G j x‖ₑ ≤ ENNReal.ofReal (ε * B) := by
      intro j
      have hpt : ∀ x ∈ K, ‖β j x - G j x‖ₑ ≤
          ∫⁻ z, ‖β j x - β j (x - z)‖ₑ * ENNReal.ofReal (φ z) := by
        intro x hx
        have hS : (fun z => x - z) '' closedBall (0 : Eucl (m+1)) ε ⊆ V := by
          rintro _ ⟨z, hz, rfl⟩
          apply hKV
          apply mem_cthickening_of_dist_le _ x _ _ hx
          rw [dist_eq_norm]
          simpa only [sub_sub_cancel_left, norm_neg] using (mem_closedBall_zero_iff.1 hz).trans hεδ
        have hSc : IsCompact ((fun z => x - z) '' closedBall (0 : Eucl (m+1)) ε) :=
          (isCompact_closedBall 0 ε).image (continuous_const.sub continuous_id)
        have hI0 : Integrable (((fun z => x - z) '' closedBall (0 : Eucl (m+1)) ε).indicator (β j)) :=
          (integrable_indicator_iff hSc.measurableSet).2 (hint j _ hSc hS)
        have hI1 : IntegrableOn (fun z => β j (x - z)) (closedBall (0 : Eucl (m+1)) ε) := by
          refine (hI0.comp_sub_left x).integrableOn.congr_fun (fun z hz => ?_) measurableSet_closedBall
          simp only
          rw [indicator_of_mem (show x - z ∈ (fun z => x - z) '' closedBall (0 : Eucl (m+1)) ε from
            ⟨z, hz, rfl⟩)]
        have hI2 : Integrable (fun z => β j (x - z) * φ z) := by
          rw [← integrableOn_iff_integrable_of_support_subset (s := closedBall (0 : Eucl (m+1)) ε)]
          · exact hI1.mul_continuousOn hφc0.continuousOn (isCompact_closedBall 0 ε)
          · intro z hz
            exact mem_closedBall_zero_iff.2 (hφsupp z (right_ne_zero_of_mul hz))
        have hI3 : Integrable (fun z => β j x * φ z) :=
          (hφc0.integrable_of_hasCompactSupport hφc).const_mul _
        have hGx : G j x = ∫ z, β j (x - z) * φ z := by
          have := integral_sub_left_eq_self (fun y => β j y * φ (x - y))
            (volume : Measure (Eucl (m+1))) x
          simpa only [sub_sub_cancel] using this.symm
        have hdiff : β j x - G j x = ∫ z, (β j x - β j (x - z)) * φ z := by
          have e : (fun z => (β j x - β j (x - z)) * φ z) = fun z => β j x * φ z - β j (x - z) * φ z := by
            funext z; ring
          rw [e, integral_sub hI3 hI2, integral_const_mul, hφint, mul_one, hGx]
        rw [hdiff]
        refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
        congr 1
        funext z
        rw [enorm_mul, Real.enorm_of_nonneg (hφnn z)]
      have hjoint : Measurable (Function.uncurry
          (fun x z => ‖β j x - β j (x - z)‖ₑ * ENNReal.ofReal (φ z))) :=
        ((((hβ j).comp measurable_fst).sub ((hβ j).comp (measurable_fst.sub measurable_snd))).enorm).mul
          (ENNReal.measurable_ofReal.comp (hφc0.measurable.comp measurable_snd))
      calc ∫⁻ x in K, ‖β j x - G j x‖ₑ
          ≤ ∫⁻ x in K, ∫⁻ z, ‖β j x - β j (x - z)‖ₑ * ENNReal.ofReal (φ z) :=
            setLIntegral_mono hjoint.lintegral_prod_right' hpt
        _ = ∫⁻ z, ∫⁻ x in K, ‖β j x - β j (x - z)‖ₑ * ENNReal.ofReal (φ z) :=
            lintegral_lintegral_swap hjoint.aemeasurable
        _ = ∫⁻ z, ENNReal.ofReal (φ z) * ∫⁻ x in K, ‖β j x - β j (x - z)‖ₑ := by
            congr 1
            funext z
            rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
        _ ≤ ∫⁻ z, ENNReal.ofReal (φ z) * ENNReal.ofReal (ε * B) := by
            refine lintegral_mono (fun z => ?_)
            by_cases hz : φ z = 0
            · simp only [hz, ENNReal.ofReal_zero, zero_mul, Std.le_refl]
            · gcongr
              exact (hTE j z ((hφsupp z hz).trans hεδ)).trans
                (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hφsupp z hz) hB))
        _ = ENNReal.ofReal (ε * B) := by
            rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
              ← ofReal_integral_eq_lintegral_ofReal (hφc0.integrable_of_hasCompactSupport hφc)
                (Eventually.of_forall hφnn), hφint, ENNReal.ofReal_one, one_mul]
    have hKfin : volume K ≠ ⊤ := hK.measure_lt_top.ne
    have hGG : Tendsto (fun p : ℕ × ℕ => ∫⁻ x in K, ‖G p.1 x - G p.2 x‖ₑ) atTop (𝓝 0) := by
      have h := tendsto_lintegral_filter_of_dominated_convergence (μ := volume.restrict K)
        (l := (atTop : Filter (ℕ × ℕ))) (F := fun p x => ‖G p.1 x - G p.2 x‖ₑ) (f := fun _ => 0)
        (fun _ => ENNReal.ofReal (2 * A))
        (Eventually.of_forall (fun p => ((hGm p.1).sub (hGm p.2)).enorm))
        (Eventually.of_forall (fun p => by
          filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
          have h1 := hA p.1 x hx
          have h2 := hA p.2 x hx
          have hA0 : 0 ≤ A := (abs_nonneg _).trans h1
          calc ‖G p.1 x - G p.2 x‖ₑ ≤ ‖G p.1 x‖ₑ + ‖G p.2 x‖ₑ := enorm_sub_le
            _ ≤ ENNReal.ofReal A + ENNReal.ofReal A := by
                rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
                exact add_le_add (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal_le_ofReal h2)
            _ = ENNReal.ofReal (2 * A) := by rw [← ENNReal.ofReal_add hA0 hA0, two_mul]))
        (by rw [lintegral_const, Measure.restrict_apply_univ]
            exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKfin)
        (by
          filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
          obtain ⟨L, hL⟩ := hlim x hx
          have h1 : Tendsto (fun p : ℕ × ℕ => G p.1 x - G p.2 x) atTop (𝓝 (L - L)) := by
            rw [← prod_atTop_atTop_eq]
            exact (hL.comp tendsto_fst).sub (hL.comp tendsto_snd)
          rw [sub_self] at h1
          have h2 := (continuous_enorm.tendsto (0 : ℝ)).comp h1
          rw [enorm_zero] at h2
          exact h2)
      simpa only [lintegral_const, MeasurableSet.univ, Measure.restrict_apply, univ_inter, zero_mul] using h
    have hη2 : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 2) := ENNReal.ofReal_pos.2 (half_pos hη)
    obtain ⟨N2, hN2⟩ := (ENNReal.tendsto_atTop_zero.1 hGG) (ENNReal.ofReal (η / 2)) hη2
    refine ⟨max N2.1 N2.2, fun j hj k hk => ?_⟩
    have hjk : ∫⁻ x in K, ‖G j x - G k x‖ₑ ≤ ENNReal.ofReal (η / 2) :=
      hN2 (j, k) ⟨le_trans (le_max_left _ _) hj, le_trans (le_max_right _ _) hk⟩
    have hm1 : Measurable (fun x => ‖β j x - G j x‖ₑ) := ((hβ j).sub (hGm j)).enorm
    have hm2 : Measurable (fun x => ‖G j x - G k x‖ₑ) := ((hGm j).sub (hGm k)).enorm
    calc ∫⁻ x in K, ‖β j x - β k x‖ₑ
        ≤ ∫⁻ x in K, (‖β j x - G j x‖ₑ + ‖G j x - G k x‖ₑ + ‖β k x - G k x‖ₑ) := by
          refine lintegral_mono (fun x => ?_)
          calc ‖β j x - β k x‖ₑ = ‖(β j x - G j x) + (G j x - G k x) - (β k x - G k x)‖ₑ := by
                congr 1; ring
            _ ≤ ‖(β j x - G j x) + (G j x - G k x)‖ₑ + ‖β k x - G k x‖ₑ := enorm_sub_le
            _ ≤ ‖β j x - G j x‖ₑ + ‖G j x - G k x‖ₑ + ‖β k x - G k x‖ₑ :=
                add_le_add (enorm_add_le _ _) le_rfl
      _ = (∫⁻ x in K, ‖β j x - G j x‖ₑ) + (∫⁻ x in K, ‖G j x - G k x‖ₑ) +
          (∫⁻ x in K, ‖β k x - G k x‖ₑ) := by
          have hm3 : Measurable (fun x => ‖β k x - G k x‖ₑ) := ((hβ k).sub (hGm k)).enorm
          rw [lintegral_add_right _ hm3, lintegral_add_right _ hm2]
      _ ≤ ENNReal.ofReal (ε * B) + ENNReal.ofReal (η / 2) + ENNReal.ofReal (ε * B) :=
          add_le_add (add_le_add (herr j) hjk) (herr k)
      _ ≤ ENNReal.ofReal η := by
          have h0 : 0 ≤ ε * B := mul_nonneg hε0.le hB
          rw [← ENNReal.ofReal_add h0 (half_pos hη).le,
            ← ENNReal.ofReal_add (add_nonneg h0 (half_pos hη).le) h0]
          exact ENNReal.ofReal_le_ofReal (by linarith only [hεB])
  have hhalf : ∀ k : ℕ, ENNReal.ofReal ((1/2 : ℝ) ^ k) = (2⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  have hint1 : ∀ a b : ℝ, (∃ k : ℤ, a = k) → (∃ k : ℤ, b = k) → a ≠ b → (1 : ℝ≥0∞) ≤ ‖a - b‖ₑ := by
    rintro a b ⟨p, rfl⟩ ⟨q, rfl⟩ hne
    have hpq : p ≠ q := fun h => hne (by rw [h])
    have h1 : (1 : ℝ) ≤ |(p : ℝ) - q| := by
      rw [← Int.cast_sub, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hpq)
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.one_le_ofReal.2 h1
  have hLeb : ∀ (f : Eucl (m+1) → ℝ) (C : Set (Eucl (m+1))), IsCompact C → IntegrableOn f C →
      ∀ᵐ x ∂(volume : Measure (Eucl (m+1))), ∀ ρ : ℝ, 0 < ρ → closedBall x ρ ⊆ C → ∀ R : ℝ, 0 < R →
        Tendsto (fun r : ℝ => ENNReal.ofReal ((r ^ (m+1))⁻¹) *
          ∫⁻ z in closedBall x (R * r), ‖f z - f x‖ₑ) (𝓝[>] 0) (𝓝 0) := by
    intro f C hC hf
    let g := C.indicator f
    have hg : g = C.indicator f := rfl
    have hgi : Integrable g := (integrable_indicator_iff hC.measurableSet).2 hf
    have hv := (Besicovitch.vitaliFamily (volume : Measure (Eucl (m+1)))).ae_tendsto_lintegral_enorm_sub_div
      hgi.locallyIntegrable
    filter_upwards [hv] with x hx ρ hρ hxC R hR
    have hxC' : x ∈ C := hxC (mem_closedBall_self hρ.le)
    have h1 := hx.comp (Besicovitch.tendsto_filterAt (volume : Measure (Eucl (m+1))) x)
    have hRr : Tendsto (fun r : ℝ => R * r) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun r : ℝ => R * r) (𝓝 0) (𝓝 (R * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        simpa only [mul_zero] using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact mul_pos hR hr
    have h2 := h1.comp hRr
    let c0 : ℝ≥0∞ := volume (ball (0 : Eucl (m+1)) 1)
    have hc0 : c0 = volume (ball (0 : Eucl (m+1)) 1) := rfl
    have hc0fin : c0 ≠ ⊤ := measure_ball_lt_top.ne
    have h3 := ENNReal.Tendsto.const_mul h2
      (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc0fin) :
        (0 : ℝ≥0∞) ≠ 0 ∨ ENNReal.ofReal (R ^ (m+1)) * c0 ≠ ⊤)
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (show (0:ℝ) < ρ / R from div_pos hρ hR))] with r hr hrρ
    have hr0 : 0 < r := hr
    have hr0' : r ≠ 0 := hr0.ne'
    have hRrρ : R * r ≤ ρ := (le_div_iff₀' hR).1 hrρ
    have hball : closedBall x (R * r) ⊆ C := (closedBall_subset_closedBall hRrρ).trans hxC
    have hvolB : volume (closedBall x (R * r)) = ENNReal.ofReal ((R * r) ^ (m+1)) * c0 := by
      rw [Measure.addHaar_closedBall _ _ (mul_pos hR hr0).le, finrank_euclideanSpace, Fintype.card_fin]
    have hvol0 : volume (closedBall x (R * r)) ≠ 0 := (measure_closedBall_pos _ _ (mul_pos hR hr0)).ne'
    have hvolT : volume (closedBall x (R * r)) ≠ ⊤ := measure_closedBall_lt_top.ne
    have hint : ∫⁻ z in closedBall x (R * r), ‖g z - g x‖ₑ =
        ∫⁻ z in closedBall x (R * r), ‖f z - f x‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_closedBall (fun z hz => ?_)
      simp only [g, indicator_of_mem (hball hz), indicator_of_mem hxC']
    simp only [Function.comp_apply]
    rw [hint]
    let I := ∫⁻ z in closedBall x (R * r), ‖f z - f x‖ₑ
    have hI : I = ∫⁻ z in closedBall x (R * r), ‖f z - f x‖ₑ := rfl
    calc ENNReal.ofReal (R ^ (m+1)) * c0 * (I / volume (closedBall x (R * r)))
        = (ENNReal.ofReal ((r ^ (m+1))⁻¹) * volume (closedBall x (R * r))) *
            (I / volume (closedBall x (R * r))) := by
          congr 1
          rw [hvolB, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg hr0.le _))]
          congr 2
          rw [mul_pow, mul_comm (R ^ (m+1)), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hr0'),
            one_mul]
      _ = ENNReal.ofReal ((r ^ (m+1))⁻¹) * I := by
          rw [mul_assoc, ENNReal.mul_div_cancel hvol0 hvolT]
  have hconstTan : ∀ (c : ℝ) (x : Eucl (m+1)),
      HasWeightedApproximateTangentSpaceAt (m+1) (univ : Set (Eucl (m+1))) (fun _ => c) x ⊤ := by
    intro c x
    refine ⟨by simp only [finrank_top, finrank_euclideanSpace, Fintype.card_fin], fun f => ?_⟩
    have himg : ∀ r : ℝ, 0 < r →
        Rectifiable.blowUp x r '' (univ : Set (Eucl (m+1))) = univ := by
      intro r hr
      refine eq_univ_of_forall (fun y => ⟨x + r • y, mem_univ _, ?_⟩)
      simp only [Rectifiable.blowUp, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [himg r hr, Measure.restrict_univ, Submodule.top_coe, Measure.restrict_univ, integral_mul_const,
      mul_comm]
  intro U hU Tj T hTj hbd hconv
  obtain ⟨K, hKc, hKU, hKmono, hKcov⟩ : ∃ K : ℕ → Set (Eucl (m+1)),
      (∀ l, IsCompact (K l)) ∧ (∀ l, K l ⊆ U) ∧ (∀ l l', l ≤ l' → K l ⊆ K l') ∧
      (∀ C : Set (Eucl (m+1)), IsCompact C → C ⊆ U → ∃ l, C ⊆ K l) := by
    refine ⟨fun l => {x | ‖x‖ ≤ l ∧ ∀ y, y ∉ U → ((l:ℝ) + 1)⁻¹ ≤ dist x y}, fun l => ?_,
      fun l x hx => ?_, fun l l' hll' x hx => ?_, fun C hC hCU => ?_⟩
    · apply isCompact_of_isClosed_isBounded
      · have h1 : IsClosed {x : Eucl (m+1) | ‖x‖ ≤ (l:ℝ)} := isClosed_le continuous_norm continuous_const
        have h2 : IsClosed {x : Eucl (m+1) | ∀ y, y ∉ U → ((l:ℝ) + 1)⁻¹ ≤ dist x y} := by
          simp only [ofPred_forall]
          exact isClosed_iInter (fun y => isClosed_iInter (fun _ =>
            isClosed_le continuous_const (continuous_id.dist continuous_const)))
        exact h1.inter h2
      · exact (isBounded_closedBall (x := (0 : Eucl (m+1))) (r := (l:ℝ))).subset
          (fun x hx => mem_closedBall_zero_iff.2 hx.1)
    · by_contra hxU
      exact absurd ((hx.2 x hxU).trans_eq (dist_self x)) (not_le.2 (inv_pos.2 (Nat.cast_add_one_pos l)))
    · have hl : (l:ℝ) ≤ l' := Nat.cast_le.2 hll'
      exact ⟨hx.1.trans hl, fun y hy => (inv_anti₀ (Nat.cast_add_one_pos l)
        (add_le_add_left hl 1)).trans (hx.2 y hy)⟩
    · obtain ⟨δ, hδ, hδU⟩ := hC.exists_cthickening_subset_open hU hCU
      obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : Eucl (m+1))
      obtain ⟨l, hl⟩ := exists_nat_gt (max R δ⁻¹)
      have h1 : ((l:ℝ) + 1)⁻¹ ≤ δ := by
        rw [inv_le_comm₀ (Nat.cast_add_one_pos l) hδ]
        exact ((le_max_right R δ⁻¹).trans hl.le).trans (le_add_of_nonneg_right zero_le_one)
      refine ⟨l, fun x hx => ⟨(mem_closedBall_zero_iff.1 (hR hx)).trans
        ((le_max_left R δ⁻¹).trans hl.le), fun y hy => ?_⟩⟩
      by_contra hlt
      exact hy (hδU (mem_cthickening_of_dist_le y x δ C hx
        (by rw [dist_comm]; exact (le_of_lt (not_le.1 hlt)).trans h1)))
  have hdens : ∀ j, ∃ β : Eucl (m+1) → ℝ, Measurable β ∧ (∀ x, ∃ k : ℤ, β x = k) ∧
      (∀ C : Set (Eucl (m+1)), IsCompact C → C ⊆ U → IntegrableOn β C) ∧
      ∀ ω : TestFormOn U (m+1),
        Tj j ω = ∫ x, β x * (ω : EuclideanForm (Eucl (m+1)) (m+1)) x e := by
    intro j
    obtain ⟨M, θ, ξ, htr, hθN, hact⟩ := hTj j
    have hMn : NullMeasurableSet M (volume : Measure (Eucl (m+1))) := by
      rw [← hvol]; exact htr.nullMeasurableSet
    obtain ⟨M', hM'M, hM'm, hMM'⟩ := hMn.exists_measurable_subset_ae_eq
    let f : Eucl (m+1) → ℝ := fun x => θ x * ξ x dx
    have hf : f = fun x => θ x * ξ x dx := rfl
    let b : Eucl (m+1) → ℝ := M'.indicator f
    have hb : b = M'.indicator f := rfl
    have hbact : ∀ ω : TestFormOn U (m+1),
        Tj j ω = ∫ x, b x * (ω : EuclideanForm (Eucl (m+1)) (m+1)) x e := by
      intro ω
      rw [hact ω, rectifiableCurrentIntegral, hvol, ← setIntegral_congr_set hMM', ← integral_indicator hM'm]
      congr 1
      funext x
      by_cases hx : x ∈ M'
      · simp only [b, indicator_of_mem hx, f]
        rw [hP1' (ξ x) ((ω : EuclideanForm (Eucl (m+1)) (m+1)) x)]
        ring
      · simp only [indicator_of_notMem hx, zero_mul, b]
    have hae : ∀ᵐ x ∂(volume.restrict M'), (∃ k : ℤ, f x = k) ∧ |f x| = θ x := by
      have ho := htr.orients
      rw [hvol] at ho
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hM'M ho, ae_restrict_mem hM'm]
        with x hx hxM'
      obtain ⟨τ, hτ, -, hξ⟩ := hx
      obtain ⟨k, hk⟩ := hθN x (hM'M hxM')
      have hθpos := htr.pos x (hM'M hxM')
      have hs : ξ x dx = 1 ∨ ξ x dx = -1 := by
        rcases hξ with h | h <;> rw [h]
        · simpa only [simpleNVector_apply] using hP3 τ hτ
        · rcases hP3 τ hτ with h' | h' <;> simp only [neg_apply, simpleNVector_apply, h', or_true, neg_neg, true_or]
      refine ⟨?_, ?_⟩
      · rcases hs with h | h
        · exact ⟨k, by simp only [hk, h, mul_one, Int.cast_natCast, f]⟩
        · exact ⟨-k, by simp only [hk, h, mul_neg, mul_one, Int.cast_neg, Int.cast_natCast, f]⟩
      · rcases hs with h | h <;> simp only [h, mul_one, abs_of_pos hθpos, f, mul_neg, abs_neg]
    have hfm : AEStronglyMeasurable f (volume.restrict M') := by
      have hξm : AEStronglyMeasurable ξ (volume.restrict M) := by
        rw [← hvol]; exact htr.aestronglyMeasurable
      have hσ : AEStronglyMeasurable (fun x => ξ x dx) (volume.restrict M) :=
        hξm.apply_continuousLinearMap dx
      have hθ : AEStronglyMeasurable θ (volume.restrict M) := by
        have hMU : M = ⋃ l, M ∩ K l := by
          ext x
          constructor
          · intro hx
            obtain ⟨l, hl⟩ := hKcov {x} isCompact_singleton (singleton_subset_iff.2 (htr.subset hx))
            exact mem_iUnion.2 ⟨l, hx, hl rfl⟩
          · intro hx
            obtain ⟨l, hl⟩ := mem_iUnion.1 hx
            exact hl.1
        rw [hMU, aestronglyMeasurable_iUnion_iff]
        intro l
        have := htr.integrableOn (K l) (hKc l) (hKU l)
        rw [hvol] at this
        exact this.aestronglyMeasurable
      exact (hθ.mul hσ).mono_measure (Measure.restrict_mono hM'M le_rfl)
    have hbm : AEStronglyMeasurable b volume := (aestronglyMeasurable_indicator_iff hM'm).2 hfm
    have hbi : ∀ C : Set (Eucl (m+1)), IsCompact C → C ⊆ U → IntegrableOn b C := by
      intro C hC hCU
      have hθi := htr.integrableOn C hC hCU
      rw [hvol] at hθi
      have hfi : IntegrableOn f (M' ∩ C) := by
        refine (hθi.mono_set (inter_subset_inter_left _ hM'M)).mono' ?_ ?_
        · exact hfm.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
        · filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hae] with x hx
          rw [Real.norm_eq_abs, hx.2]
      exact IntegrableOn.integrable_indicator
        (by rw [IntegrableOn, Measure.restrict_restrict hM'm]; exact hfi) hM'm
    obtain ⟨b', hb'm, hbb'⟩ : ∃ b' : Eucl (m+1) → ℝ, StronglyMeasurable b' ∧ b =ᵐ[volume] b' :=
      ⟨hbm.mk b, hbm.stronglyMeasurable_mk, hbm.ae_eq_mk⟩
    have hbz : ∀ᵐ x ∂(volume : Measure (Eucl (m+1))), ∃ k : ℤ, b x = k := by
      have h1 : ∀ᵐ x ∂(volume.restrict M'), ∃ k : ℤ, b x = k := by
        filter_upwards [hae, ae_restrict_mem hM'm] with x hx hxM'
        obtain ⟨k, hk⟩ := hx.1
        exact ⟨k, by simp only [indicator_of_mem hxM', hk, b]⟩
      have h2 : ∀ᵐ x ∂(volume.restrict M'ᶜ), ∃ k : ℤ, b x = k := by
        filter_upwards [ae_restrict_mem hM'm.compl] with x hx
        exact ⟨0, by simp only [indicator_of_notMem hx, Int.cast_zero, b]⟩
      exact ae_of_ae_restrict_of_ae_restrict_compl M' h1 h2
    let β : Eucl (m+1) → ℝ := fun x => if (∃ k : ℤ, b' x = k) then b' x else 0
    have hβ : β = fun x => if (∃ k : ℤ, b' x = k) then b' x else 0 := rfl
    have hset : MeasurableSet {x | ∃ k : ℤ, b' x = k} := by
      have : {x | ∃ k : ℤ, b' x = k} = b' ⁻¹' (range (Int.cast : ℤ → ℝ)) := by
        ext x
        simp only [mem_ofPred_eq, mem_preimage, mem_range, eq_comm]
      rw [this]
      exact hb'm.measurable (countable_range _).measurableSet
    have hβm : Measurable β := Measurable.ite hset hb'm.measurable measurable_const
    have hββ : b =ᵐ[volume] β := by
      filter_upwards [hbb', hbz] with x h1 h2
      have h3 : ∃ k : ℤ, b' x = k := h1 ▸ h2
      simp only [β, ite_eq_left h3, h1]
    refine ⟨β, hβm, fun x => ?_, fun C hC hCU => (hbi C hC hCU).congr_fun_ae (ae_restrict_of_ae hββ),
      fun ω => ?_⟩
    · by_cases h : ∃ k : ℤ, b' x = k
      · simp only [β, ite_eq_left h]
        exact h
      · simp only [β, ite_eq_right h]
        exact ⟨0, by simp only [Int.cast_zero]⟩
    · rw [hbact ω]
      exact integral_congr_ae (hββ.mono fun x hx => by simp only [hx])
  choose β hβm hβz hβi hβT using hdens
  have hCauchy : ∀ C : Set (Eucl (m+1)), IsCompact C → C ⊆ U → ∀ η : ℝ, 0 < η →
      ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, ∫⁻ x in C, ‖β j x - β k x‖ₑ ≤ ENNReal.ofReal η := by
    intro C hC hCU η hη
    obtain ⟨r, hr0, hrU⟩ := hC.exists_cthickening_subset_open hU hCU
    let V : Set (Eucl (m+1)) := thickening r C
    have hVo : IsOpen V := isOpen_thickening
    have hVU : V ⊆ U := (thickening_subset_cthickening _ _).trans hrU
    have hδ0 : 0 < r / 4 := div_pos hr0 four_pos
    have h2δ : cthickening (2 * (r / 4)) C ⊆ V :=
      cthickening_subset_thickening' hr0 (by linarith only [hr0]) C
    have hδV : cthickening (r / 4) C ⊆ V :=
      (cthickening_mono (by linarith only [hr0]) C).trans h2δ
    have hS := hbd V ⟨hVo, hC.cthickening.of_isClosed_subset isClosed_closure
      (closure_thickening_subset_cthickening _ _), (closure_thickening_subset_cthickening _ _).trans hrU⟩
    let S := ⨆ j, ((Tj j).massOn V + (Tj j).boundary.massOn V)
    have hSfin : S ≠ ⊤ := hS.ne
    have hmT : ∀ j, (Tj j).massOn V ≤ S := fun j =>
      le_trans le_self_add (le_iSup (fun j => (Tj j).massOn V + (Tj j).boundary.massOn V) j)
    have hmB : ∀ j, (Tj j).boundary.massOn V ≤ S := fun j =>
      le_trans le_add_self (le_iSup (fun j => (Tj j).massOn V + (Tj j).boundary.massOn V) j)
    let B : ℝ := κ * S.toReal
    have hB0 : 0 ≤ B := mul_nonneg hκ0.le ENNReal.toReal_nonneg
    have hH : ∀ j (ψ : Eucl (m+1) → ℝ) (z : Eucl (m+1)), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ →
        HasCompactSupport ψ → tsupport ψ ⊆ V → (∀ x, |ψ x| ≤ 1) →
        |∫ x, β j x * fderiv ℝ ψ x z| ≤ ‖z‖ * B := by
      intro j ψ z hψ hψc hψV hψ1
      rcases eq_or_ne z 0 with rfl | hz
      · simp only [map_zero, mul_zero, integral_zero, abs_zero, norm_zero, zero_mul, le_refl]
      obtain ⟨ω, hω⟩ := hform U m ψ (dx.curryLeft z) hψ hψc (hψV.trans hVU)
      have hωfun : (ω : EuclideanForm (Eucl (m+1)) m) = fun y => ψ y • dx.curryLeft z := funext hω
      have hval : (Tj j).boundary ω = ∫ x, β j x * fderiv ℝ ψ x z := by
        rw [CurrentOn.boundary_apply, hβT]
        congr 1
        funext x
        congr 1
        change extDeriv (ω : EuclideanForm (Eucl (m+1)) m) x e = _
        rw [hωfun]
        exact hP7 ψ hψ z x
      have h1 := hmassb U m (Tj j).boundary V ω (κ * ‖z‖) (mul_pos hκ0 (norm_pos_iff.2 hz))
        (by rw [hωfun]; exact (tsupport_smul_subset_left _ _).trans hψV)
        (fun x => by
          rw [hω x, hP6]
          exact (mul_le_of_le_one_left (euclideanCovectorNorm_nonneg _) (hψ1 x)).trans (hκN z))
        (ne_top_of_le_ne_top hSfin (hmB j))
      rw [hval] at h1
      calc |∫ x, β j x * fderiv ℝ ψ x z| ≤ κ * ‖z‖ * ((Tj j).boundary.massOn V).toReal := h1
        _ ≤ κ * ‖z‖ * S.toReal := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hSfin (hmB j))
            (mul_nonneg hκ0.le (norm_nonneg z))
        _ = ‖z‖ * B := by rw [mul_comm κ, mul_assoc]
    have hTEj : ∀ j (z : Eucl (m+1)), ‖z‖ ≤ r / 4 →
        ∫⁻ x in C, ‖β j x - β j (x - z)‖ₑ ≤ ENNReal.ofReal (‖z‖ * B) := fun j z hz =>
      hTE (β j) C V (r / 4) B (hβm j) hC hVo hδ0 h2δ
        (fun K' hK' hK'V => hβi j K' hK' (hK'V.trans hVU)) (hH j) z hz
    have hmoll : ∀ φ : Eucl (m+1) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ closedBall 0 (r / 4) →
        (∃ A : ℝ, ∀ j, ∀ x ∈ C, |∫ y, β j y * φ (x - y)| ≤ A) ∧
        ∀ x ∈ C, ∃ L : ℝ, Tendsto (fun j => ∫ y, β j y * φ (x - y)) atTop (𝓝 L) := by
      intro φ hφ hφc hφts
      obtain ⟨Cφ, hCφ⟩ := hφc.exists_bound_of_continuous hφ.continuous
      have hax : ∀ x ∈ C, ∃ ω : TestFormOn U (m+1),
          (∀ y, (ω : EuclideanForm (Eucl (m+1)) (m+1)) y = φ (x - y) • dx) ∧
          tsupport (ω : EuclideanForm (Eucl (m+1)) (m+1)) ⊆ V ∧
          ∀ j, Tj j ω = ∫ y, β j y * φ (x - y) := by
        intro x hx
        have hts : tsupport (fun y => φ (x - y)) ⊆ V := by
          have e1 : (fun y => φ (x - y)) = φ ∘ (Homeomorph.subLeft x) := rfl
          rw [e1, tsupport_comp_eq_preimage]
          intro y hy
          apply hδV
          have h1 := hφts hy
          rw [mem_closedBall, dist_zero_right] at h1
          apply mem_cthickening_of_dist_le y x (r / 4) C hx
          rw [dist_comm, dist_eq_norm]
          simpa only [Homeomorph.subLeft_apply] using h1
        obtain ⟨ω, hω⟩ := hform U (m+1) (fun y => φ (x - y)) dx
          (hφ.comp (contDiff_const.sub contDiff_id))
          (hφc.comp_homeomorph (Homeomorph.subLeft x)) (hts.trans hVU)
        refine ⟨ω, hω, ?_, fun j => ?_⟩
        · rw [show (ω : EuclideanForm (Eucl (m+1)) (m+1)) = fun y => φ (x - y) • dx from funext hω]
          exact (tsupport_smul_subset_left _ _).trans hts
        · rw [hβT]
          congr 1
          funext y
          rw [hω y, ContinuousAlternatingMap.smul_apply, hdxe, smul_eq_mul, mul_one]
      have hCm : 0 < (|Cφ| + 1) * (euclideanCovectorNorm dx + 1) :=
        mul_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos)
          (add_pos_of_nonneg_of_pos (euclideanCovectorNorm_nonneg _) one_pos)
      refine ⟨⟨(|Cφ| + 1) * (euclideanCovectorNorm dx + 1) * S.toReal, fun j x hx => ?_⟩,
        fun x hx => ?_⟩
      · obtain ⟨ω, hω, hωV, hωT⟩ := hax x hx
        rw [← hωT j]
        refine (hmassb U (m+1) (Tj j) V ω _ hCm hωV (fun y => ?_)
          (ne_top_of_le_ne_top hSfin (hmT j))).trans
          (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hSfin (hmT j)) hCm.le)
        rw [hω y, hP6]
        exact mul_le_mul ((Real.norm_eq_abs _).symm.le.trans ((hCφ _).trans ((le_abs_self Cφ).trans
          (le_add_of_nonneg_right zero_le_one)))) (le_add_of_nonneg_right zero_le_one)
          (euclideanCovectorNorm_nonneg _) (add_nonneg (abs_nonneg _) zero_le_one)
      · obtain ⟨ω, hω, hωV, hωT⟩ := hax x hx
        exact ⟨T ω, (hconv ω).congr (fun j => hωT j)⟩
    exact hR4 β C V (r / 4) B hβm hC hVo hδ0 hδV hB0
      (fun j K' hK' hK'V => hβi j K' hK' (hK'V.trans hVU)) hTEj hmoll η hη
  have hN : ∀ l : ℕ, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      ∫⁻ x in K l, ‖β j x - β k x‖ₑ ≤ (2⁻¹ : ℝ≥0∞) ^ l := by
    intro l
    obtain ⟨N, hN⟩ := hCauchy (K l) (hKc l) (hKU l) ((1/2 : ℝ) ^ l) (pow_pos one_half_pos l)
    exact ⟨N, fun j hj k hk => (hN j hj k hk).trans (hhalf l).le⟩
  choose N hN using hN
  obtain ⟨φ, hφmono, hφN⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ l, N l ≤ φ l := by
    refine ⟨fun l => l + ∑ i ∈ Finset.range (l+1), N i, strictMono_nat_of_lt_succ (fun l => ?_),
      fun l => ?_⟩
    · change l + ∑ i ∈ Finset.range (l+1), N i < (l + 1) + ∑ i ∈ Finset.range (l+1+1), N i
      simp only [Finset.sum_range_succ]
      omega
    · have : N l ≤ ∑ i ∈ Finset.range (l+1), N i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ l)
      change N l ≤ l + ∑ i ∈ Finset.range (l+1), N i
      omega
  have hpair : ∀ l k k', l ≤ k → k ≤ k' →
      ∫⁻ x in K l, ‖β (φ k) x - β (φ k') x‖ₑ ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    intro l k k' hlk hkk'
    calc ∫⁻ x in K l, ‖β (φ k) x - β (φ k') x‖ₑ ≤ ∫⁻ x in K k, ‖β (φ k) x - β (φ k') x‖ₑ :=
          lintegral_mono_set (hKmono l k hlk)
      _ ≤ (2⁻¹ : ℝ≥0∞) ^ k := hN k (φ k) (hφN k) (φ k') ((hφN k).trans (hφmono.monotone hkk'))
  have hev : ∀ l, ∀ᵐ x ∂(volume : Measure (Eucl (m+1))), x ∈ K l →
      ∀ᶠ k in atTop, β (φ (k+1)) x = β (φ k) x := by
    intro l
    let A : ℕ → Set (Eucl (m+1)) := fun k => K l ∩ {x | β (φ (k + l + 1)) x ≠ β (φ (k + l)) x}
    have hA : A = fun k => K l ∩ {x | β (φ (k + l + 1)) x ≠ β (φ (k + l)) x} := rfl
    have hAle : ∀ k, volume (A k) ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
      intro k
      have hmeas : MeasurableSet {x | β (φ (k + l + 1)) x ≠ β (φ (k + l)) x} :=
        (measurableSet_eq_fun (hβm _) (hβm _)).compl
      calc volume (A k)
          = ∫⁻ x in K l, {x | β (φ (k + l + 1)) x ≠ β (φ (k + l)) x}.indicator 1 x := by
            rw [lintegral_indicator_one hmeas, Measure.restrict_apply hmeas, inter_comm]
        _ ≤ ∫⁻ x in K l, ‖β (φ (k + l)) x - β (φ (k + l + 1)) x‖ₑ := by
            refine lintegral_mono (fun x => ?_)
            by_cases hx : β (φ (k + l + 1)) x ≠ β (φ (k + l)) x
            · rw [indicator_of_mem (show x ∈ {x | β (φ (k + l + 1)) x ≠ β (φ (k + l)) x} from hx),
                Pi.one_apply]
              exact hint1 _ _ (hβz _ x) (hβz _ x) (Ne.symm hx)
            · rw [indicator_of_notMem (show x ∉ {x | β (φ (k + l + 1)) x ≠ β (φ (k + l)) x} from hx)]
              exact zero_le
        _ ≤ (2⁻¹ : ℝ≥0∞) ^ (k + l) := hpair l (k + l) (k + l + 1) (by omega) (by omega)
        _ ≤ (2⁻¹ : ℝ≥0∞) ^ k := pow_le_pow_of_le_one (zero_le) (ENNReal.inv_le_one.2 one_le_two) (by omega)
    have hsum : ∑' k, volume (A k) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hAle)
      rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.ofNat_ne_top
    filter_upwards [ae_eventually_notMem hsum] with x hx hxK
    rw [eventually_atTop] at hx ⊢
    obtain ⟨k0, hk0⟩ := hx
    refine ⟨k0 + l, fun k hk => ?_⟩
    have h1 := hk0 (k - l) (by omega)
    have e1 : k - l + l = k := by omega
    simp only [A, mem_inter_iff, mem_ofPred_eq, not_and, not_not, e1] at h1
    exact h1 hxK
  have hconvx : ∀ᵐ x ∂(volume : Measure (Eucl (m+1))), x ∈ U →
      ∃ c, Tendsto (fun k => β (φ k) x) atTop (𝓝 c) ∧ ∃ z : ℤ, c = z := by
    filter_upwards [ae_all_iff.2 hev] with x hx hxU
    obtain ⟨l, hl⟩ := hKcov {x} isCompact_singleton (singleton_subset_iff.2 hxU)
    obtain ⟨k0, hk0⟩ := eventually_atTop.1 (hx l (hl rfl))
    have hconst : ∀ k ≥ k0, β (φ k) x = β (φ k0) x := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih => rw [hk0 k hk, ih]
    exact ⟨β (φ k0) x, tendsto_atTop_of_eventually_const hconst, hβz _ x⟩
  let βl : Eucl (m+1) → ℝ := fun x => limUnder atTop (fun k => β (φ k) x)
  have hβl : βl = fun x => limUnder atTop (fun k => β (φ k) x) := rfl
  have hβlm : Measurable βl :=
    (StronglyMeasurable.limUnder (fun k => (hβm (φ k)).stronglyMeasurable)).measurable
  let βh : Eucl (m+1) → ℝ := fun x => if (∃ k : ℤ, βl x = k) then βl x else 0
  have hβh : βh = fun x => if (∃ k : ℤ, βl x = k) then βl x else 0 := rfl
  have hβhm : Measurable βh := by
    have hset : MeasurableSet {x | ∃ k : ℤ, βl x = k} := by
      have : {x | ∃ k : ℤ, βl x = k} = βl ⁻¹' (range (Int.cast : ℤ → ℝ)) := by
        ext x
        simp only [eq_comm, mem_ofPred_eq, mem_preimage, mem_range]
      rw [this]
      exact hβlm (countable_range _).measurableSet
    exact Measurable.ite hset hβlm measurable_const
  have hβhz : ∀ x, ∃ k : ℤ, βh x = k := by
    intro x
    by_cases h : ∃ k : ℤ, βl x = k
    · simp only [βh, ite_eq_left h]
      exact h
    · simp only [βh, ite_eq_right h]
      exact ⟨0, by simp only [Int.cast_zero]⟩
  have hlim : ∀ᵐ x ∂(volume : Measure (Eucl (m+1))), x ∈ U →
      Tendsto (fun k => β (φ k) x) atTop (𝓝 (βh x)) := by
    filter_upwards [hconvx] with x hx hxU
    obtain ⟨c, hc, z, hz⟩ := hx hxU
    have h1 : βl x = c := hc.limUnder_eq
    have h2 : βh x = c := by
      simp only [βh, h1]
      rw [ite_eq_left ⟨z, hz⟩]
    rw [h2]
    exact hc
  have hfatou : ∀ l k, l ≤ k → ∫⁻ x in K l, ‖β (φ k) x - βh x‖ₑ ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    intro l k hlk
    have hae : ∀ᵐ x ∂(volume.restrict (K l)),
        Tendsto (fun k' => ‖β (φ k) x - β (φ k') x‖ₑ) atTop (𝓝 ‖β (φ k) x - βh x‖ₑ) := by
      filter_upwards [ae_restrict_of_ae hlim, ae_restrict_mem (hKc l).measurableSet] with x hx hxK
      exact (continuous_enorm.tendsto _).comp (tendsto_const_nhds.sub (hx (hKU l hxK)))
    calc ∫⁻ x in K l, ‖β (φ k) x - βh x‖ₑ
        = ∫⁻ x in K l, liminf (fun k' => ‖β (φ k) x - β (φ k') x‖ₑ) atTop :=
          lintegral_congr_ae (hae.mono fun x hx => hx.liminf_eq.symm)
      _ ≤ liminf (fun k' => ∫⁻ x in K l, ‖β (φ k) x - β (φ k') x‖ₑ) atTop :=
          lintegral_liminf_le' (fun k' => (((hβm _).sub (hβm _)).enorm).aemeasurable)
      _ ≤ (2⁻¹ : ℝ≥0∞) ^ k :=
          liminf_le_of_frequently_le' ((eventually_atTop.2
            ⟨k, fun k' hk' => hpair l k k' hlk hk'⟩).frequently)
  have hβhi : ∀ C : Set (Eucl (m+1)), IsCompact C → C ⊆ U → IntegrableOn βh C := by
    intro C hC hCU
    obtain ⟨l, hl⟩ := hKcov C hC hCU
    refine IntegrableOn.mono_set ?_ hl
    have h1 := hβi (φ l) (K l) (hKc l) (hKU l)
    refine ⟨hβhm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    calc ∫⁻ x in K l, ‖βh x‖ₑ ≤ ∫⁻ x in K l, (‖β (φ l) x‖ₑ + ‖β (φ l) x - βh x‖ₑ) :=
          lintegral_mono (fun x => by
            calc ‖βh x‖ₑ = ‖β (φ l) x - (β (φ l) x - βh x)‖ₑ := by congr 1; ring
              _ ≤ ‖β (φ l) x‖ₑ + ‖β (φ l) x - βh x‖ₑ := enorm_sub_le)
      _ = (∫⁻ x in K l, ‖β (φ l) x‖ₑ) + ∫⁻ x in K l, ‖β (φ l) x - βh x‖ₑ :=
          lintegral_add_left ((hβm _).enorm) _
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨h1.hasFiniteIntegral,
          (hfatou l l le_rfl).trans_lt (ENNReal.pow_lt_top (ENNReal.inv_lt_top.2 two_pos))⟩
  have hL1 : ∀ C : Set (Eucl (m+1)), IsCompact C → C ⊆ U →
      Tendsto (fun k => ∫⁻ x in C, ‖β (φ k) x - βh x‖ₑ) atTop (𝓝 0) := by
    intro C hC hCU
    obtain ⟨l, hl⟩ := hKcov C hC hCU
    have hgeom : Tendsto (fun k : ℕ => (2⁻¹ : ℝ≥0∞) ^ k) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgeom
      (Eventually.of_forall fun k => zero_le) ?_
    filter_upwards [eventually_ge_atTop l] with k hk
    exact (lintegral_mono_set hl).trans (hfatou l k hk)
  have hTβ : ∀ ω : TestFormOn U (m+1),
      T ω = ∫ x, βh x * (ω : EuclideanForm (Eucl (m+1)) (m+1)) x e := by
    intro ω
    let a : Eucl (m+1) → ℝ := fun x => (ω : EuclideanForm (Eucl (m+1)) (m+1)) x e
    have ha : a = fun x => (ω : EuclideanForm (Eucl (m+1)) (m+1)) x e := rfl
    have hωc : Continuous (ω : EuclideanForm (Eucl (m+1)) (m+1)) := ω.property.1.1.continuous
    have hac : Continuous a := (continuous_eval_const e).comp hωc
    let KΩ := tsupport (ω : EuclideanForm (Eucl (m+1)) (m+1))
    have hKΩ : KΩ = tsupport (ω : EuclideanForm (Eucl (m+1)) (m+1)) := rfl
    have hKΩc : IsCompact KΩ := ω.property.1.2
    have hKΩU : KΩ ⊆ U := ω.property.2
    have ha0 : ∀ x, x ∉ KΩ → a x = 0 := by
      intro x hx
      simp only [a, image_eq_zero_of_notMem_tsupport hx]
      rfl
    obtain ⟨Ca, hCa⟩ : ∃ Ca : ℝ, ∀ x, |a x| ≤ Ca := by
      obtain ⟨Ca, hCa⟩ := hKΩc.exists_bound_of_continuousOn hac.continuousOn
      refine ⟨max Ca 0, fun x => ?_⟩
      by_cases hx : x ∈ KΩ
      · exact ((Real.norm_eq_abs (a x)).symm.le.trans (hCa x hx)).trans (le_max_left _ _)
      · rw [ha0 x hx, abs_zero]
        exact le_max_right _ _
    have hsupp : ∀ g : Eucl (m+1) → ℝ, Function.support (fun x => g x * a x) ⊆ KΩ := by
      intro g x hx
      by_contra h
      exact hx (show g x * a x = 0 by rw [ha0 x h, mul_zero])
    have hint : ∀ g : Eucl (m+1) → ℝ, IntegrableOn g KΩ → Integrable (fun x => g x * a x) := by
      intro g hg
      rw [← integrableOn_iff_integrable_of_support_subset (hsupp g)]
      exact hg.mul_continuousOn hac.continuousOn hKΩc
    have h1 : Tendsto (fun k => Tj (φ k) ω) atTop (𝓝 (T ω)) :=
      (hconv ω).comp hφmono.tendsto_atTop
    have h2 : Tendsto (fun k => ∫ x, β (φ k) x * a x) atTop (𝓝 (∫ x, βh x * a x)) := by
      have hbound : ∀ k, ‖(∫ x, β (φ k) x * a x) - ∫ x, βh x * a x‖ₑ ≤
          ENNReal.ofReal Ca * ∫⁻ x in KΩ, ‖β (φ k) x - βh x‖ₑ := by
        intro k
        rw [← integral_sub (hint _ (hβi (φ k) KΩ hKΩc hKΩU)) (hint _ (hβhi KΩ hKΩc hKΩU))]
        refine (enorm_integral_le_lintegral_enorm _).trans ?_
        rw [← lintegral_indicator hKΩc.measurableSet, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono (fun x => ?_)
        by_cases hx : x ∈ KΩ
        · rw [indicator_of_mem hx, ← sub_mul, enorm_mul, mul_comm (ENNReal.ofReal Ca)]
          gcongr
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (hCa x)
        · rw [indicator_of_notMem hx, ha0 x hx]
          simp
      have h3 : Tendsto (fun k => ENNReal.ofReal Ca * ∫⁻ x in KΩ, ‖β (φ k) x - βh x‖ₑ) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal Ca) (hL1 KΩ hKΩc hKΩU)
          (Or.inr ENNReal.ofReal_ne_top)
        rwa [mul_zero] at this
      have h4 : Tendsto (fun k => ‖(∫ x, β (φ k) x * a x) - ∫ x, βh x * a x‖ₑ) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun k => zero_le) hbound
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h4
      simpa [Function.comp_def, toReal_enorm] using h5
    have h1' : Tendsto (fun k => ∫ x, β (φ k) x * a x) atTop (𝓝 (T ω)) :=
      h1.congr (fun k => hβT (φ k) ω)
    exact tendsto_nhds_unique h1' h2
  let Mh : Set (Eucl (m+1)) := {x | x ∈ U ∧ βh x ≠ 0}
  have hMh : Mh = {x | x ∈ U ∧ βh x ≠ 0} := rfl
  have hMhm : MeasurableSet Mh := hU.measurableSet.inter (hβhm (measurableSet_singleton 0).compl)
  have htan : ∀ᵐ x ∂(volume : Measure (Eucl (m+1))), x ∈ U → βh x ≠ 0 →
      HasWeightedApproximateTangentSpaceAt (m+1) Mh (fun x => |βh x|) x ⊤ := by
    have hall := ae_all_iff.2 (fun l => hLeb βh (K l) (hKc l) (hβhi _ (hKc l) (hKU l)))
    filter_upwards [hall] with x hx hxU hx0
    obtain ⟨ρ, hρ0, hρU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hxU)
    obtain ⟨l, hl⟩ := hKcov _ (isCompact_closedBall x ρ) hρU
    refine (Integrality.weighted_tangent_locality (m+1) (m+1) Mh univ (fun y => |βh y|)
      (fun _ => |βh x|) x ?_ ?_ rfl ?_ ?_ ⊤).2 (hconstTan _ x)
    · rw [hvol]
      exact hMhm.nullMeasurableSet
    · rw [hvol]
      exact MeasurableSet.univ.nullMeasurableSet
    · refine ⟨ρ, hρ0, ?_, ?_⟩
      · rw [hvol]
        exact IntegrableOn.mono_set (Integrable.abs (hβhi _ (isCompact_closedBall x ρ) hρU))
          inter_subset_right
      · rw [hvol]
        exact (integrableOn_const (measure_closedBall_lt_top.ne)).mono_set inter_subset_right
    · intro R hR
      rw [hvol]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hx l ρ hρ0 hl R hR)
        (Eventually.of_forall fun r => zero_le) ?_
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (eventually_le_nhds (div_pos hρ0 hR))] with r hr hrρ
      have hRrρ : R * r ≤ ρ := (le_div_iff₀' hR).1 hrρ
      refine mul_le_mul_right (setLIntegral_mono ((hβhm.sub measurable_const).enorm)
        (fun z hz => ?_)) _
      have hzU : z ∈ U := hρU (closedBall_subset_closedBall hRrρ hz)
      have hind : Mh.indicator (fun x => |βh x|) z = |βh z| := by
        by_cases h0 : βh z = 0
        · rw [indicator_of_notMem (fun h => h.2 h0), h0, abs_zero]
        · rw [indicator_of_mem (show z ∈ Mh from ⟨hzU, h0⟩)]
      rw [hind, indicator_of_mem (mem_univ z)]
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (abs_abs_sub_abs_le_abs_sub _ _)
  let ξ : Eucl (m+1) → NVector (Eucl (m+1)) (m+1) :=
    fun x => if 0 ≤ βh x then simpleNVector e else -simpleNVector e
  have hξ : ξ = fun x => if 0 ≤ βh x then simpleNVector e else -simpleNVector e := rfl
  have hval : ∀ (ω : TestFormOn U (m+1)) x,
      |βh x| * ξ x ((ω : EuclideanForm (Eucl (m+1)) (m+1)) x) =
        βh x * (ω : EuclideanForm (Eucl (m+1)) (m+1)) x e := by
    intro ω x
    by_cases h : 0 ≤ βh x
    · simp only [ξ, ite_eq_left h, simpleNVector_apply, abs_of_nonneg h]
    · simp only [ξ, ite_eq_right h, neg_apply, simpleNVector_apply,
        abs_of_neg (lt_of_not_ge h)]
      ring
  refine ⟨Mh, fun x => |βh x|, ξ, ⟨fun x hx => hx.1, (by rw [hvol]; exact hMhm.nullMeasurableSet), ?_,
    fun x hx => abs_pos.2 hx.2, fun C hC hCU => ?_, ?_, ?_⟩, fun x hx => ?_,
    fun ω => ?_⟩
  · refine ⟨∅, measure_empty, fun _ => id, fun _ => ⟨1, LipschitzWith.id⟩, fun x _ => Or.inr ?_⟩
    exact mem_iUnion.2 ⟨0, mem_range_self x⟩
  · rw [hvol]
    exact IntegrableOn.mono_set (Integrable.abs (hβhi C hC hCU)) inter_subset_right
  · exact (stronglyMeasurable_const.piecewise (measurableSet_le measurable_const hβhm)
      stronglyMeasurable_const).aestronglyMeasurable
  · rw [hvol]
    filter_upwards [ae_restrict_of_ae htan, ae_restrict_mem hMhm] with x hx hxM
    refine ⟨e, hbe ▸ (EuclideanSpace.basisFun (Fin (m+1)) ℝ).orthonormal, ?_, ?_⟩
    · have hspan : Submodule.span ℝ (range e) = ⊤ := by
        rw [← hbe, ← OrthonormalBasis.coe_toBasis]
        exact (EuclideanSpace.basisFun (Fin (m+1)) ℝ).toBasis.span_eq
      rw [hspan]
      exact hx hxM.1 hxM.2
    · by_cases h : 0 ≤ βh x
      · exact Or.inl (ite_eq_left h)
      · exact Or.inr (ite_eq_right h)
  · obtain ⟨k, hk⟩ := hβhz x
    exact ⟨k.natAbs, by simp only [hk, Nat.cast_natAbs, Int.cast_abs]⟩
  · rw [hTβ ω, rectifiableCurrentIntegral, hvol]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Mh) (fun x hx => ?_)]
    · exact setIntegral_congr_fun hMhm (fun x _ => (hval ω x).symm)
    · by_cases hxU : x ∈ U
      · have h0 : βh x = 0 := by
          by_contra h
          exact hx ⟨hxU, h⟩
        simp [h0]
      · have h0 : (ω : EuclideanForm (Eucl (m+1)) (m+1)) x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hxU (ω.property.2 h))
        simp [h0]

private theorem isIntegerMultiplicity_plane_limit :
    ∀ (P m : ℕ) (τ : Fin (m + 1) → Eucl P) (c : ℝ) (Y : ℕ → CurrentOn (univ : Set (Eucl P)) (m + 1)), Orthonormal ℝ τ → (∀ k, IsIntegerMultiplicity (Y k)) → (∀ k, (Y k).boundary = 0) → (⨆ k, (Y k).massOn (ball (0 : Eucl P) 2)) < ∞ → (∀ ω : TestFormOn (univ : Set (Eucl P)) (m + 1), tsupport (ω : EuclideanForm (Eucl P) (m + 1)) ⊆ ball (0 : Eucl P) 2 → Tendsto (fun k => Y k ω) atTop (𝓝 (c * ∫ z in (Submodule.span ℝ (Set.range τ) : Set (Eucl P)), (ω : EuclideanForm (Eucl P) (m + 1)) z τ ∂(μHE[m + 1] : Measure (Eucl P))))) → ∃ k : ℤ, c = k := by
  intro P m τ c Y hτ hYim hYbd hYmass hYlim
  obtain ⟨p, hp⟩ : ∃ p : Eucl P →L[ℝ] Eucl (m + 1), ∀ y i, p y i = inner ℝ (τ i) y :=
    ⟨(EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun i => innerSL ℝ (τ i), fun y i => by simp⟩
  obtain ⟨d, hd⟩ : ∃ d : Eucl P → ℝ, ∀ y, d y = ‖y - ∑ i, inner ℝ (τ i) y • τ i‖ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨γ, Z, hγ0, hγ, hZim, hZsupp, hZmass, hZlim⟩ :=
    exists_localized_cycles P m τ c Y p d hτ hp hd hYim hYbd hYmass hYlim
  obtain ⟨S, hS⟩ := exists_constant_vector_current (m + 1) (m + 1)
    (ball (0 : Eucl (m + 1)) 1) (volume.restrict (ball (0 : Eucl (m + 1)) 1))
    (c • simpleNVector fun i => EuclideanSpace.single i (1 : ℝ))
    fun K hK => (Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top
  have hSval : ∀ ω : TestFormOn (ball (0 : Eucl (m + 1)) 1) (m + 1), S ω =
      c * ∫ x in ball (0 : Eucl (m + 1)) 1, (ω : EuclideanForm (Eucl (m + 1)) (m + 1)) x
        (fun i => EuclideanSpace.single i (1 : ℝ)) ∂volume := by
    intro ω
    rw [(hS ω).2, ← integral_const_mul]
    simp only [smul_apply, simpleNVector_apply, smul_eq_mul]
  obtain ⟨S', hS'im, hS'mass, hS'conv⟩ := exists_projected_limit P m τ c γ
    p d Z S hτ hp hd hγ0 hγ hZim hZsupp hZmass hZlim hSval
  have hSim : IsIntegerMultiplicity S :=
    top_dimensional_integrality m (ball (0 : Eucl (m + 1)) 1) isOpen_ball S' S hS'im hS'mass hS'conv
  exact exists_int_of_integral_testForm_eq_mul m (ball (0 : Eucl (m + 1)) 1) c S isOpen_ball
    ⟨0, mem_ball_self one_pos⟩ hSim hSval

theorem integer_density : ∀ (P m : ℕ) (Tj : ℕ → CurrentOn (univ : Set (Eucl P)) (m + 1)) (T : CurrentOn (univ : Set (Eucl P)) (m + 1)), (∀ j, IsIntegerMultiplicity (Tj j)) → (∀ j, (Tj j).boundary = 0) → (⨆ j, (Tj j).mass) < ∞ → WeaklyConvergesOn Tj T → IsRectifiable T → IsIntegerMultiplicity T := by
  intro P m Tj T hTj hbdy hmass hconv hrect
  obtain ⟨M, θ, ξ, hMθξ, hT⟩ := hrect
  obtain ⟨φ, hφ, hdens⟩ := exists_subseq_ae_massOn_ball_le P (m + 1) Tj hmass
  refine isIntegerMultiplicity_of_ae_integer_multiplicity P (m + 1) univ T M θ ξ hMθξ hT ?_
  filter_upwards [ae_restrict_of_ae hdens, ae_rectifiableCurrentIntegral_blowUp_tendsto P (m + 1) M θ ξ hMθξ,
    hMθξ.orients, ae_restrict_mem₀ hMθξ.nullMeasurableSet] with x hxdens hxblow hxor hxM
  obtain ⟨C, r₀, hr₀, hC⟩ := hxdens
  obtain ⟨τ, hτ, hQ, hξx⟩ := hxor
  obtain ⟨lam, hlam_pos, hlam_lt, hlam_tendsto⟩ : ∃ lam : ℕ → ℝ, (∀ k, 0 < lam k) ∧
      (∀ k, 2 * lam k < r₀) ∧ Tendsto lam atTop (𝓝[>] 0) := by
    refine ⟨fun k => r₀ / 4 * (1 / ((k : ℝ) + 1)), fun k => by positivity, fun k => ?_, ?_⟩
    · have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have h2 : 0 < 1 / ((k : ℝ) + 1) := by positivity
      nlinarith
    · refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k =>
        mem_Ioi.2 (by positivity : (0 : ℝ) < r₀ / 4 * (1 / ((k : ℝ) + 1)))⟩
      simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (r₀ / 4)
  choose Y hYη hYeq hYim hYbdy hYmass using fun k j =>
    exists_rescaled_current P m (Tj (φ j)) x (lam k) (hlam_pos k)
  set Z : ℕ → TestFormOn (univ : Set (Eucl P)) (m + 1) → ℝ := fun k ω =>
    rectifiableCurrentIntegral (m + 1) M θ ξ (fun y => (lam k ^ (m + 1))⁻¹ •
      (ω : EuclideanForm (Eucl P) (m + 1)) ((lam k)⁻¹ • (y - x)))
  set L : TestFormOn (univ : Set (Eucl P)) (m + 1) → ℝ := fun ω =>
    θ x * ∫ z in (Submodule.span ℝ (range τ) : Set (Eucl P)),
      ξ x ((ω : EuclideanForm (Eucl P) (m + 1)) z) ∂(μHE[m + 1] : Measure (Eucl P))
    with hL_def
  have hYZ : ∀ (k : ℕ) (ω : TestFormOn (univ : Set (Eucl P)) (m + 1)),
      tsupport (ω : EuclideanForm (Eucl P) (m + 1)) ⊆ ball (0 : Eucl P) 2 →
      Tendsto (fun j => Y k j ω) atTop (𝓝 (Z k ω)) := by
    intro k ω _
    obtain ⟨η, hη⟩ := hYη k 0 ω
    have hTη : T η = Z k ω := by
      rw [hT η]
      exact congrArg (rectifiableCurrentIntegral (m + 1) M θ ξ) (funext hη)
    rw [← hTη]
    exact ((hconv η).comp hφ.tendsto_atTop).congr fun j => (hYeq k j ω η hη).symm
  have hZL : ∀ ω : TestFormOn (univ : Set (Eucl P)) (m + 1),
      tsupport (ω : EuclideanForm (Eucl P) (m + 1)) ⊆ ball (0 : Eucl P) 2 →
      Tendsto (fun k => Z k ω) atTop (𝓝 (L ω)) := by
    intro ω _
    exact (hxblow _ hQ ω ω.property.1.1.continuous ω.property.1.2).comp hlam_tendsto
  have hmassY : ∀ k, ∀ᶠ j in atTop,
      (Y k j).massOn (ball (0 : Eucl P) 2) ≤ ENNReal.ofReal (C * 2 ^ (m + 1)) := by
    intro k
    filter_upwards [hC (2 * lam k) ⟨by linarith [hlam_pos k], hlam_lt k⟩] with j hj
    have hsub : {y : Eucl P | (lam k)⁻¹ • (y - x) ∈ ball (0 : Eucl P) 2} ⊆
        ball x (2 * lam k) := by
      intro y hy
      have hy' : (lam k)⁻¹ • (y - x) ∈ ball (0 : Eucl P) 2 := hy
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 (hlam_pos k)), inv_mul_lt_iff₀ (hlam_pos k)] at hy'
      rw [mem_ball, dist_eq_norm]
      linarith
    calc (Y k j).massOn (ball (0 : Eucl P) 2)
        ≤ ENNReal.ofReal ((lam k ^ (m + 1))⁻¹) *
            (Tj (φ j)).massOn {y | (lam k)⁻¹ • (y - x) ∈ ball (0 : Eucl P) 2} :=
          hYmass k j _
      _ ≤ ENNReal.ofReal ((lam k ^ (m + 1))⁻¹) *
            ENNReal.ofReal (C * (2 * lam k) ^ (m + 1)) := by
          gcongr
          exact ((Tj (φ j)).massOn_mono hsub).trans hj
      _ = ENNReal.ofReal (C * 2 ^ (m + 1)) := by
          rw [← ENNReal.ofReal_mul (inv_pos.2 (pow_pos (hlam_pos k) (m + 1))).le]
          congr 1
          have hne := (pow_pos (hlam_pos k) (m + 1)).ne'
          rw [mul_pow]
          field_simp
  obtain ⟨φ', -, hbdφ', hlimφ'⟩ := exists_diagonal_weak_limit P (m + 1) univ
    (ball (0 : Eucl P) 2) Y Z L (C * 2 ^ (m + 1)) isBounded_ball.isCompact_closure hYZ hZL
    hmassY
  have hplane : ∀ c : ℝ, (∀ ω : TestFormOn (univ : Set (Eucl P)) (m + 1), L ω = c *
      ∫ z in (Submodule.span ℝ (Set.range τ) : Set (Eucl P)),
        (ω : EuclideanForm (Eucl P) (m + 1)) z τ ∂(μHE[m + 1] : Measure (Eucl P))) →
      ∃ k : ℤ, c = k := by
    intro c hc
    refine isIntegerMultiplicity_plane_limit P m τ c (fun k => Y k (φ' k)) hτ
      (fun k => hYim k (φ' k) (hTj (φ (φ' k)))) (fun k => hYbdy k (φ' k) (hbdy (φ (φ' k))))
      (lt_of_le_of_lt (iSup_le hbdφ') ENNReal.ofReal_lt_top) fun ω hω => ?_
    rw [← hc ω]
    exact hlimφ' ω hω
  have hθx : 0 < θ x := hMθξ.pos x hxM
  have hnat : ∀ k : ℤ, θ x = k → ∃ n : ℕ, θ x = n := by
    intro k hk
    have hk0 : 0 ≤ k := by
      have : (0 : ℝ) ≤ k := hk ▸ hθx.le
      exact_mod_cast this
    exact ⟨k.toNat, by rw [hk]; exact_mod_cast (Int.toNat_of_nonneg hk0).symm⟩
  rcases hξx with hξx | hξx
  · obtain ⟨k, hk⟩ := hplane (θ x) fun ω => by
      simp only [hL_def, hξx, simpleNVector_apply]
    exact hnat k hk
  · obtain ⟨k, hk⟩ := hplane (-θ x) fun ω => by
      simp only [hL_def, hξx, neg_apply, simpleNVector_apply, integral_neg]
      ring
    exact hnat (-k) (by push_cast; linarith)

end DifferentialGeometry.Analysis.GeometricMeasure.Integrality
