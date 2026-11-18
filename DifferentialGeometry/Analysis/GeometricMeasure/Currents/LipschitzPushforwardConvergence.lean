/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Constancy
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.MassRepresentation
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.ProductHomotopy
public import DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.TangentialDifferential
public import DifferentialGeometry.Analysis.Calculus.LipschitzConvolution
public import DifferentialGeometry.Analysis.Integration.Integral.LipschitzIntegrationByParts
public import DifferentialGeometry.Geometry.TensorField.Alternating.Composition
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Currents

open AreaFormula Lipschitz Rectifiable

noncomputable section
private theorem countably_lipschitz_cover : ∀ (P Q : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)), LocallyLipschitzOn U f → ∃ (O : ℕ → Set (EuclideanSpace ℝ (Fin P))) (K : ℕ → ℝ≥0), (∀ i, IsOpen (O i)) ∧ U ⊆ ⋃ i, O i ∧ ∀ i, LipschitzOnWith (K i) f (O i ∩ U) := by
  intro P Q U f hf
  have hloc : ∀ x ∈ U, ∃ (o : Set (EuclideanSpace ℝ (Fin P))) (k : ℝ≥0),
      IsOpen o ∧ x ∈ o ∧ LipschitzOnWith k f (o ∩ U) := by
    intro x hx
    obtain ⟨k, t, ht, hft⟩ := hf hx
    obtain ⟨o, ho, hxo, hot⟩ := mem_nhdsWithin.1 ht
    exact ⟨o, k, ho, hxo, hft.mono hot⟩
  choose! o k ho hxo hfo using hloc
  obtain ⟨T, hTc, hTU, hUT⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_nhds_subcover o
    fun x hx => (ho x hx).mem_nhds (hxo x hx)
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · refine ⟨fun _ => ∅, fun _ => 0, fun _ => isOpen_empty, fun x hx => ?_, fun _ => ?_⟩
    · simpa using hUT hx
    · simp
  · obtain ⟨g, rfl⟩ := hTc.exists_eq_range hTne
    refine ⟨fun i => o (g i), fun i => k (g i), fun i => ho _ (hTU _ (mem_range_self i)),
      fun x hx => ?_, fun i => hfo _ (hTU _ (mem_range_self i))⟩
    obtain ⟨y, ⟨i, rfl⟩, hxy⟩ := mem_iUnion₂.1 (hUT hx)
    exact mem_iUnion.2 ⟨i, hxy⟩
private theorem chart_preimage_null : ∀ (P n : ℕ) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)) (Ω : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ), 0 < c → (∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → ∀ Z : Set (EuclideanSpace ℝ (Fin P)), (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) Z = 0 → (volume : Measure (EuclideanSpace ℝ (Fin n))) (Ω ∩ Φ ⁻¹' Z) = 0 := by
  intro P n Φ Ω c hc hΦ Z hZ
  have hinj : InjOn Φ Ω := by
    intro w hw w' hw' h
    have h1 := hΦ w hw w' hw'
    rw [h, sub_self, norm_zero] at h1
    have h2 : ‖w - w'‖ ≤ 0 := by
      by_contra h3
      exact absurd h1 (not_le.mpr (mul_pos hc (lt_of_not_ge h3)))
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
  set Ψ := Function.invFunOn Φ Ω
  have hleft : LeftInvOn Ψ Φ Ω := hinj.leftInvOn_invFunOn
  have hlip : LipschitzOnWith (Real.toNNReal c⁻¹) Ψ (Φ '' Ω) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
    rw [hleft hw, hleft hw', dist_eq_norm, dist_eq_norm,
      Real.coe_toNNReal _ (inv_nonneg.mpr hc.le), inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
    exact hΦ w hw w' hw'
  have hsub : Ω ∩ Φ ⁻¹' Z ⊆ Ψ '' (Φ '' Ω ∩ Z) := by
    rintro w ⟨hw, hwZ⟩
    exact ⟨Φ w, ⟨⟨w, hw, rfl⟩, hwZ⟩, hleft hw⟩
  have himg : (μHE[n] : Measure (EuclideanSpace ℝ (Fin n))) (Ψ '' (Φ '' Ω ∩ Z)) = 0 := by
    have h1 := (hlip.mono fun _ hy => hy.1).euclideanHausdorffMeasure_image_le (A := Φ '' Ω ∩ Z) n
    have h2 : (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (Φ '' Ω ∩ Z) = 0 :=
      measure_mono_null (fun _ hy => hy.2) hZ
    rw [h2, mul_zero] at h1
    exact nonpos_iff_eq_zero.mp h1
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact measure_mono_null hsub himg
private theorem hasDerivAt_line_of_comp : ∀ (n P Q : ℕ) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)) (w : EuclideanSpace ℝ (Fin n)), (∃ K : ℝ≥0, ∃ V ∈ 𝓝 (Φ w), LipschitzOnWith K f V) → DifferentiableAt ℝ Φ w → DifferentiableAt ℝ (f ∘ Φ) w → ∀ s : EuclideanSpace ℝ (Fin n), HasDerivAt (fun t : ℝ => f (Φ w + t • fderiv ℝ Φ w s)) (fderiv ℝ (f ∘ Φ) w s) 0 := by
  rintro n P Q f Φ w ⟨K, V, hV, hfV⟩ hΦ hfΦ s
  have hℓ : HasDerivAt (fun t : ℝ => w + t • s) s 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const s).const_add w
  have hℓ0 : w = w + (0 : ℝ) • s := by simp
  have hφ : HasDerivAt (fun t : ℝ => Φ (w + t • s)) (fderiv ℝ Φ w s) 0 :=
    hΦ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hℓ hℓ0
  have hg : HasDerivAt (fun t : ℝ => f (Φ (w + t • s))) (fderiv ℝ (f ∘ Φ) w s) 0 :=
    hfΦ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hℓ hℓ0
  have hrem : (fun t : ℝ => Φ (w + t • s) - Φ w - t • fderiv ℝ Φ w s) =o[𝓝 0] fun t : ℝ => t := by
    simpa using hφ.isLittleO
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, Φ w + t • fderiv ℝ Φ w s ∈ V := by
    have hc : Continuous fun t : ℝ => Φ w + t • fderiv ℝ Φ w s := by fun_prop
    have : Tendsto (fun t : ℝ => Φ w + t • fderiv ℝ Φ w s) (𝓝 0) (𝓝 (Φ w)) := by
      simpa using hc.tendsto 0
    exact this.eventually_mem hV
  have h₂ : ∀ᶠ t : ℝ in 𝓝 0, Φ (w + t • s) ∈ V := by
    have : Tendsto (fun t : ℝ => Φ (w + t • s)) (𝓝 0) (𝓝 (Φ w)) := by
      simpa using hφ.continuousAt.tendsto
    exact this.eventually_mem hV
  have hO : (fun t : ℝ => f (Φ w + t • fderiv ℝ Φ w s) - f (Φ (w + t • s))) =O[𝓝 0]
      fun t : ℝ => Φ (w + t • s) - Φ w - t • fderiv ℝ Φ w s := by
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [h₁, h₂] with t ht₁ ht₂
    have hK := hfV.dist_le_mul _ ht₁ _ ht₂
    rw [dist_eq_norm, dist_eq_norm] at hK
    rw [sub_sub, norm_sub_rev (Φ (w + t • s))]
    exact hK
  have hh : HasDerivAt (fun t : ℝ => f (Φ w + t • fderiv ℝ Φ w s) - f (Φ (w + t • s))) 0 0 := by
    rw [hasDerivAt_iff_isLittleO]
    simpa using hO.trans_isLittleO hrem
  have hsum := hg.add hh
  rw [add_zero] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  simp
private theorem ae_pullback : ∀ (P n : ℕ) (M : Set (EuclideanSpace ℝ (Fin P))) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)) (Ω : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin P) → Prop), MeasurableSet Ω → Measurable Φ → (∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) → (∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M ∩ Φ '' Ω)), p x) → NullMeasurableSet (Ω ∩ Φ ⁻¹' M) (volume : Measure (EuclideanSpace ℝ (Fin n))) ∧ ∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Ω ∩ Φ ⁻¹' M)), p (Φ w) := by
  intro P n M Φ Ω p hΩ hΦ ⟨c, hc, hanti⟩ hM hp
  have hnull := chart_preimage_null P n Φ Ω c hc hanti
  obtain ⟨B, hBM, hB, hBae⟩ := hM.exists_measurable_subset_ae_eq
  have hS : Ω ∩ Φ ⁻¹' M = (Ω ∩ Φ ⁻¹' B) ∪ (Ω ∩ Φ ⁻¹' (M \ B)) := by
    ext w
    by_cases hw : Φ w ∈ B
    · simp [hw, hBM hw]
    · simp [hw]
  have hSm : NullMeasurableSet (Ω ∩ Φ ⁻¹' M) (volume : Measure (EuclideanSpace ℝ (Fin n))) := by
    rw [hS]
    exact (hΩ.inter (hΦ hB)).nullMeasurableSet.union_null (hnull _ (ae_eq_set.mp hBae).2)
  refine ⟨hSm, (ae_restrict_iff'₀ hSm).mpr ?_⟩
  have hZ : (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) ({x | ¬p x} ∩ (M ∩ Φ '' Ω)) = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.le_restrict_apply _ _).trans_eq (ae_iff.mp hp))
  rw [ae_iff]
  refine measure_mono_null (fun w hw => ?_) (hnull _ hZ)
  have hw' : ¬(w ∈ Ω ∩ Φ ⁻¹' M → p (Φ w)) := hw
  obtain ⟨⟨hwΩ, hwM⟩, hwp⟩ := not_imp.mp hw'
  exact ⟨hwΩ, hwp, hwM, mem_image_of_mem Φ hwΩ⟩
private theorem ae_differentiableAt_comp : ∀ (P Q n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)), IsOpen U → LocallyLipschitzOn U f → ContDiff ℝ 1 Φ → ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), Φ w ∈ U → DifferentiableAt ℝ (f ∘ Φ) w := by
  intro P Q n U f Φ hU hf hΦ
  have hO : IsOpen (Φ ⁻¹' U) := hU.preimage hΦ.continuous
  have hloc : LocallyLipschitzOn (Φ ⁻¹' U) (f ∘ Φ) := by
    intro w hw
    obtain ⟨K₁, t₁, ht₁, hft₁⟩ := hf hw
    rw [hU.nhdsWithin_eq hw] at ht₁
    obtain ⟨K₂, t₂, ht₂, hΦt₂⟩ := hΦ.locallyLipschitz w
    refine ⟨K₁ * K₂, t₂ ∩ Φ ⁻¹' t₁, mem_nhdsWithin_of_mem_nhds
      (inter_mem ht₂ (hΦ.continuous.continuousAt.preimage_mem_nhds ht₁)), ?_⟩
    exact hft₁.comp (hΦt₂.mono inter_subset_left) fun y hy => hy.2
  obtain ⟨O, K, hOo, hcov, hlip⟩ :=
    countably_lipschitz_cover n Q (Φ ⁻¹' U) (f ∘ Φ) hloc
  have hpiece : ∀ i, ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      w ∈ O i ∩ Φ ⁻¹' U → DifferentiableAt ℝ (f ∘ Φ) w := fun i => by
    filter_upwards [(hlip i).ae_differentiableWithinAt_of_mem
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))] with w hw hws
    exact (hw hws).differentiableAt (((hOo i).inter hO).mem_nhds hws)
  filter_upwards [ae_all_iff.2 hpiece] with w hw hwU
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hwU)
  exact hw i ⟨hi, hwU⟩
private theorem chart_chain_rule : ∀ (P Q n : ℕ) (U M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (L : EuclideanSpace ℝ (Fin P) → (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q))) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)) (Ω : Set (EuclideanSpace ℝ (Fin n))), IsOpen U → IsRectifiableTriple U n M θ ξ → LocallyLipschitzOn U f → (∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), ∀ Tx : Submodule ℝ (EuclideanSpace ℝ (Fin P)), HasWeightedApproximateTangentSpaceAt n M θ x Tx → ∀ v ∈ Tx, HasDerivAt (fun t : ℝ => f (x + t • v)) (L x v) 0) → IsOpen Ω → ContDiff ℝ 1 Φ → (∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → ∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Ω ∩ Φ ⁻¹' M)), HasWeightedApproximateTangentSpaceAt n M θ (Φ w) (LinearMap.range (fderiv ℝ Φ w).toLinearMap) ∧ HasFDerivAt (f ∘ Φ) ((L (Φ w)).comp (fderiv ℝ Φ w)) w := by
  intro P Q n U M θ ξ f L Φ Ω hU hT hf hL hΩ hΦ hanti
  have hΩm : MeasurableSet Ω := hΩ.measurableSet
  have hΦm : Measurable Φ := hΦ.continuous.measurable
  obtain ⟨hSm, h₁⟩ := ae_pullback P n M Φ Ω _ hΩm hΦm hanti
    hT.nullMeasurableSet
    (weighted_tangent_on_c1_chart P n U M θ Φ Ω hU hT.subset
      hT.nullMeasurableSet hT.pos hT.integrableOn hΩ hΦ hanti)
  have h₂ := (ae_pullback P n M Φ Ω _ hΩm hΦm hanti hT.nullMeasurableSet
    (ae_restrict_of_ae_restrict_of_subset inter_subset_left hL)).2
  have h₃ := ae_restrict_of_ae (s := Ω ∩ Φ ⁻¹' M)
    (ae_differentiableAt_comp P Q n U f Φ hU hf hΦ)
  filter_upwards [h₁, h₂, h₃, ae_restrict_mem₀ hSm] with w hw₁ hw₂ hw₃ hwS
  have hwU : Φ w ∈ U := hT.subset hwS.2
  have hTw := hw₁ w hwS.1 rfl
  refine ⟨hTw, ?_⟩
  have hdiff : DifferentiableAt ℝ (f ∘ Φ) w := hw₃ hwU
  have hlip : ∃ K : ℝ≥0, ∃ V ∈ 𝓝 (Φ w), LipschitzOnWith K f V := by
    obtain ⟨K, V, hV, hfV⟩ := hf hwU
    exact ⟨K, V, hU.nhdsWithin_eq hwU ▸ hV, hfV⟩
  have hline := hasDerivAt_line_of_comp n P Q f Φ w hlip
    (hΦ.differentiable one_ne_zero w) hdiff
  have heq : fderiv ℝ (f ∘ Φ) w = (L (Φ w)).comp (fderiv ℝ Φ w) := by
    ext1 s
    exact (hline s).unique (hw₂ _ hTw _ (LinearMap.mem_range_self _ s))
  exact heq ▸ hdiff.hasFDerivAt
private theorem measurable_chart_differential_single :
    ∀ (P Q n : ℕ) (Λ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin P)) → (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin n))) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)) (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)), ContinuousOn Λ {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin P) | Function.Injective A} → (∀ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin P), Function.Injective A → (Λ A).comp A = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) ∧ ∀ v : EuclideanSpace ℝ (Fin P), ‖A (Λ A v)‖ ≤ ‖v‖) → IsOpen Ω → ContDiff ℝ 1 Φ → (∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → ∃ G : EuclideanSpace ℝ (Fin P) → (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q)), Measurable G ∧ MeasurableSet (Φ '' Ω) ∧ ∀ x ∈ Φ '' Ω, ∃ w ∈ Ω, Φ w = x ∧ (∀ s : EuclideanSpace ℝ (Fin n), G x (fderiv ℝ Φ w s) = fderiv ℝ (f ∘ Φ) w s) ∧ ∀ v : EuclideanSpace ℝ (Fin P), ∃ s : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ Φ w s‖ ≤ ‖v‖ ∧ G x v = fderiv ℝ (f ∘ Φ) w s := by
  classical
  intro P Q n Λ Φ Ω f hΛc hΛ hΩ hΦ hc
  obtain ⟨c, hcpos, hanti⟩ := hc
  have hzero : ∀ a : EuclideanSpace ℝ (Fin n), c * ‖a‖ ≤ 0 → a = 0 := fun a ha =>
    norm_le_zero_iff.mp (by nlinarith [norm_nonneg a])
  have hinj : InjOn Φ Ω := by
    intro w hw w' hw' h
    have h1 := hanti w hw w' hw'
    rw [h, sub_self, norm_zero] at h1
    exact sub_eq_zero.mp (hzero _ h1)
  have hS : MeasurableSet (Φ '' Ω) :=
    hΩ.measurableSet.image_of_continuousOn_injOn hΦ.continuous.continuousOn hinj
  obtain ⟨Ψ, hΨmem, hΨeq⟩ : ∃ Ψ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin n),
      (∀ x ∈ Φ '' Ω, Ψ x ∈ Ω) ∧ ∀ x ∈ Φ '' Ω, Φ (Ψ x) = x :=
    ⟨Function.invFunOn Φ Ω, fun _ hx => Function.invFunOn_mem hx,
      fun _ hx => Function.invFunOn_eq hx⟩
  have hΨcont : ContinuousOn Ψ (Φ '' Ω) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal c⁻¹)
      fun x hx x' hx' => ?_).continuousOn
    have h1 := hanti (Ψ x) (hΨmem x hx) (Ψ x') (hΨmem x' hx')
    rw [hΨeq x hx, hΨeq x' hx'] at h1
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (inv_nonneg.mpr hcpos.le),
      inv_mul_eq_div, le_div_iff₀ hcpos]
    linarith
  have hDinj : ∀ w ∈ Ω, Function.Injective (fderiv ℝ Φ w) := by
    intro w hw s t hst
    have h1 := chart_fderiv_lower_bound P n Φ Ω c w hΩ hw
      (hΦ.differentiable one_ne_zero w) hanti (s - t)
    rw [map_sub, hst, sub_self, norm_zero] at h1
    exact sub_eq_zero.mp (hzero _ h1)
  have hΨm : Measurable ((Φ '' Ω).piecewise Ψ fun _ => 0) :=
    hΨcont.measurable_piecewise continuousOn_const hS
  have hΛm : Measurable ((Φ '' Ω).piecewise (fun x => Λ (fderiv ℝ Φ (Ψ x))) fun _ => 0) := by
    refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hS
    exact hΛc.comp ((hΦ.continuous_fderiv one_ne_zero).comp_continuousOn hΨcont)
      fun x hx => hDinj (Ψ x) (hΨmem x hx)
  have hBm := (measurable_fderiv ℝ (f ∘ Φ)).comp hΨm
  refine ⟨fun x => (fderiv ℝ (f ∘ Φ) ((Φ '' Ω).piecewise Ψ (fun _ => 0) x)).comp
      ((Φ '' Ω).piecewise (fun x => Λ (fderiv ℝ Φ (Ψ x))) (fun _ => 0) x),
    isBoundedBilinearMap_comp.continuous.measurable2 hBm hΛm, hS, fun x hx => ?_⟩
  have hA := hΛ _ (hDinj (Ψ x) (hΨmem x hx))
  refine ⟨Ψ x, hΨmem x hx, hΨeq x hx, fun s => ?_,
    fun v => ⟨Λ (fderiv ℝ Φ (Ψ x)) v, hA.2 v, ?_⟩⟩
  · simp only [Set.piecewise_eq_of_mem _ _ _ hx, ContinuousLinearMap.comp_apply]
    rw [← ContinuousLinearMap.comp_apply (Λ _), hA.1, ContinuousLinearMap.id_apply]
  · simp only [Set.piecewise_eq_of_mem _ _ _ hx, ContinuousLinearMap.comp_apply]
private theorem measurable_countable_glue :
    ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y] [Zero Y] (S : ℕ → Set X)
      (G : ℕ → X → Y), (∀ j, MeasurableSet (S j)) → (∀ j, Measurable (G j)) →
      ∃ L : X → Y, Measurable L ∧ (∀ x, x ∉ (⋃ j, S j) → L x = 0) ∧
        ∀ x ∈ (⋃ j, S j), ∃ j, x ∈ S j ∧ L x = G j x := by
  intro X Y _ _ _ S G hS hG
  classical
  have h : ∀ x, ∃ j, x ∈ S j ∨ x ∉ ⋃ i, S i := fun x => by
    by_cases hx : x ∈ ⋃ i, S i
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact ⟨j, Or.inl hj⟩
    · exact ⟨0, Or.inr hx⟩
  refine ⟨fun x => (S (Nat.find (h x))).piecewise (G (Nat.find (h x))) 0 x, ?_, ?_, ?_⟩
  · exact Measurable.find (p := fun j x => x ∈ S j ∨ x ∉ ⋃ i, S i)
      (fun j => (hG j).piecewise (hS j) measurable_const)
      (fun j => (hS j).union (MeasurableSet.iUnion hS).compl) h
  · intro x hx
    have hxS : x ∉ S (Nat.find (h x)) := fun hxS => hx (mem_iUnion.2 ⟨_, hxS⟩)
    simp only [piecewise_eq_of_notMem _ _ _ hxS, Pi.zero_apply]
  · intro x hx
    have hxS : x ∈ S (Nat.find (h x)) := (Nat.find_spec (h x)).resolve_right (not_not.2 hx)
    exact ⟨Nat.find (h x), hxS, piecewise_eq_of_mem _ _ _ hxS⟩
private theorem continuous_left_inverse :
    ∀ (n P : ℕ), ∃ Λ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin P)) → (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      ContinuousOn Λ {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin P) | Function.Injective A} ∧
      ∀ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin P), Function.Injective A →
        (Λ A).comp A = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) ∧ ∀ v : EuclideanSpace ℝ (Fin P), ‖A (Λ A v)‖ ≤ ‖v‖ := by
  intro n P
  have hunit : ∀ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin P), Function.Injective A →
      IsUnit ((ContinuousLinearMap.adjoint A).comp A) := by
    intro A hA
    have hinj : Function.Injective ((ContinuousLinearMap.adjoint A).comp A) :=
      (ContinuousLinearMap.adjoint_comp_self_injective_iff A).2 hA
    exact ContinuousLinearMap.isUnit_iff_bijective.2
      ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  refine ⟨fun A => (Ring.inverse ((ContinuousLinearMap.adjoint A).comp A)).comp
    (ContinuousLinearMap.adjoint A), ?_, fun A hA => ?_⟩
  · intro A₀ hA₀
    have hadj : Continuous fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin P) => ContinuousLinearMap.adjoint A :=
      ContinuousLinearMap.adjoint.continuous
    have hinv : ContinuousAt (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin P) =>
        Ring.inverse ((ContinuousLinearMap.adjoint A).comp A)) A₀ := by
      have h := NormedRing.inverse_continuousAt (hunit A₀ hA₀).unit
      rw [IsUnit.unit_spec] at h
      exact h.comp_of_eq (hadj.clm_comp continuous_id).continuousAt rfl
    exact (hinv.clm_comp hadj.continuousAt).continuousWithinAt
  have hu := hunit A hA
  refine ⟨?_, fun v => ?_⟩
  · rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def,
      Ring.inverse_mul_cancel _ hu]
    rfl
  · beta_reduce
    set p := A ((Ring.inverse ((ContinuousLinearMap.adjoint A).comp A)).comp
      (ContinuousLinearMap.adjoint A) v) with hp
    have hAp : ContinuousLinearMap.adjoint A p = ContinuousLinearMap.adjoint A v := by
      have h := congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => T (ContinuousLinearMap.adjoint A v))
        (Ring.mul_inverse_cancel _ hu)
      simpa [ContinuousLinearMap.mul_def, hp] using h
    have horth : inner ℝ (v - p) p = 0 := by
      rw [hp, ← ContinuousLinearMap.adjoint_inner_left, ← hp, map_sub, hAp, sub_self,
        inner_zero_left]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    rw [sub_add_cancel] at h
    exact (mul_self_le_mul_self_iff (norm_nonneg p) (norm_nonneg v)).2
      (by nlinarith [mul_self_nonneg ‖v - p‖])
private theorem measurable_chart_differential :
    ∀ (P Q n : ℕ) (Φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)) (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)), (∀ j, IsOpen (Ω j)) → (∀ j, ContDiff ℝ 1 (Φ j)) → (∀ j, ∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω j, ∀ w' ∈ Ω j, c * ‖w - w'‖ ≤ ‖Φ j w - Φ j w'‖) → ∃ L : EuclideanSpace ℝ (Fin P) → (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q)), StronglyMeasurable L ∧ (∀ x, x ∉ (⋃ j, Φ j '' Ω j) → L x = 0) ∧ ∀ x ∈ (⋃ j, Φ j '' Ω j), ∃ j, ∃ w ∈ Ω j, Φ j w = x ∧ (∀ s : EuclideanSpace ℝ (Fin n), L x (fderiv ℝ (Φ j) w s) = fderiv ℝ (f ∘ Φ j) w s) ∧ ∀ v : EuclideanSpace ℝ (Fin P), ∃ s : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (Φ j) w s‖ ≤ ‖v‖ ∧ L x v = fderiv ℝ (f ∘ Φ j) w s := by
  intro P Q n Φ Ω f hΩ hΦ hanti
  obtain ⟨Λ, hΛc, hΛ⟩ := continuous_left_inverse n P
  choose G hGm hSm hG using fun j =>
    measurable_chart_differential_single P Q n Λ (Φ j) (Ω j) f hΛc hΛ (hΩ j) (hΦ j) (hanti j)
  obtain ⟨L, hLm, hL0, hL⟩ := measurable_countable_glue (EuclideanSpace ℝ (Fin P))
    (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q)) (fun j => Φ j '' Ω j) G hSm hGm
  refine ⟨L, hLm.stronglyMeasurable, hL0, fun x hx => ?_⟩
  obtain ⟨j, hxj, hLx⟩ := hL x hx
  obtain ⟨w, hw, hΦw, hA, hv⟩ := hG j x hxj
  refine ⟨j, w, hw, hΦw, fun s => by rw [hLx]; exact hA s, fun v => ?_⟩
  obtain ⟨s, hs, hGs⟩ := hv v
  exact ⟨s, hs, by rw [hLx]; exact hGs⟩

private theorem gram_det_lower_bound : ∀ (P k : ℕ) (T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin P)) (c : ℝ), 0 ≤ c → (∀ s : EuclideanSpace ℝ (Fin k), c * ‖s‖ ≤ ‖T s‖) → c ^ k ≤ Real.sqrt (Matrix.of fun i j => inner ℝ (T (EuclideanSpace.single i 1)) (T (EuclideanSpace.single j 1))).det := by
  intro P k T c hc hT
  set S : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    ((ContinuousLinearMap.adjoint T).comp T : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)).toLinearMap with hS
  have hSin : ∀ x y : EuclideanSpace ℝ (Fin k), inner ℝ (S x) y = inner ℝ (T x) (T y) := by
    intro x y
    simp only [hS, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    exact ContinuousLinearMap.adjoint_inner_left T y (T x)
  have hsymm : S.IsSymmetric := by
    intro x y
    rw [hSin, real_inner_comm (S y) x, hSin, real_inner_comm]
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin k) ℝ).toBasis S = Matrix.of fun i j =>
        inner ℝ (T (EuclideanSpace.single i 1)) (T (EuclideanSpace.single j 1)) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr, Matrix.of_apply, ← hSin,
      hsymm (EuclideanSpace.single i 1) (EuclideanSpace.single j 1),
      EuclideanSpace.inner_single_left]
    simp
  have hdet : (Matrix.of fun i j => inner ℝ (T (EuclideanSpace.single i 1))
      (T (EuclideanSpace.single j 1))).det = LinearMap.det S := by
    rw [← hmat, LinearMap.det_toMatrix]
  have heig : ∀ i, c ^ 2 ≤ hsymm.eigenvalues hn i := by
    intro i
    have hun : ‖hsymm.eigenvectorBasis hn i‖ = 1 := (hsymm.eigenvectorBasis hn).orthonormal.1 i
    have h1 := hSin (hsymm.eigenvectorBasis hn i) (hsymm.eigenvectorBasis hn i)
    rw [hsymm.apply_eigenvectorBasis hn i, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hun] at h1
    have h2 := hT (hsymm.eigenvectorBasis hn i)
    rw [hun, mul_one] at h2
    have h3 : hsymm.eigenvalues hn i = ‖T (hsymm.eigenvectorBasis hn i)‖ ^ 2 := by
      simpa using h1
    rw [h3]
    nlinarith [norm_nonneg (T (hsymm.eigenvectorBasis hn i))]
  have hprod : (c ^ 2) ^ k ≤ (Matrix.of fun i j => inner ℝ (T (EuclideanSpace.single i 1))
      (T (EuclideanSpace.single j 1))).det := by
    rw [hdet, hsymm.det_eq_prod_eigenvalues hn]
    calc (c ^ 2) ^ k = ∏ _i : Fin k, c ^ 2 := by simp
      _ ≤ ∏ i, hsymm.eigenvalues hn i :=
          Finset.prod_le_prod₀ (fun _ _ => sq_nonneg c) (fun i _ => heig i)
  calc c ^ k = Real.sqrt ((c ^ k) ^ 2) := (Real.sqrt_sq (pow_nonneg hc k)).symm
    _ = Real.sqrt ((c ^ 2) ^ k) := by ring_nf
    _ ≤ _ := Real.sqrt_le_sqrt hprod
private theorem signed_change_of_variables : ∀ (P k : ℕ) (Φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin P)) (Ω : Set (EuclideanSpace ℝ (Fin k))) (A : Set (EuclideanSpace ℝ (Fin P))) (h : EuclideanSpace ℝ (Fin P) → ℝ), IsOpen Ω → (∃ K : ℝ≥0, LipschitzOnWith K Φ Ω) → (∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → A ⊆ Φ '' Ω → NullMeasurableSet A (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) → IntegrableOn h A (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) → IntegrableOn (fun w => h (Φ w) * Real.sqrt (Matrix.of fun i j => inner ℝ (fderiv ℝ Φ w (EuclideanSpace.single i 1)) (fderiv ℝ Φ w (EuclideanSpace.single j 1))).det) (Ω ∩ Φ ⁻¹' A) (volume : Measure (EuclideanSpace ℝ (Fin k))) ∧ ∫ x in A, h x ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) = ∫ w in Ω ∩ Φ ⁻¹' A, h (Φ w) * Real.sqrt (Matrix.of fun i j => inner ℝ (fderiv ℝ Φ w (EuclideanSpace.single i 1)) (fderiv ℝ Φ w (EuclideanSpace.single j 1))).det ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) := by
  intro P k Φ Ω A h hΩ hΦLip hΦanti hAΦ hAm hh
  set J : EuclideanSpace ℝ (Fin k) → ℝ := fun w => Real.sqrt (Matrix.of fun i j => inner ℝ
    (fderiv ℝ Φ w (EuclideanSpace.single i 1)) (fderiv ℝ Φ w (EuclideanSpace.single j 1))).det
  set D : Set (EuclideanSpace ℝ (Fin k)) := Ω ∩ Φ ⁻¹' A
  have hJ0 : ∀ w, 0 ≤ J w := fun w => Real.sqrt_nonneg _
  have hJm : Measurable J := by
    have hfd : Measurable (fderiv ℝ Φ) := measurable_fderiv ℝ Φ
    have hcol : ∀ i : Fin k, Measurable (fun w => fderiv ℝ Φ w (EuclideanSpace.single i 1)) :=
      fun i => (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin P))
        (EuclideanSpace.single i 1)).continuous.measurable.comp hfd
    have hmat : Measurable (fun w => (fun i j => inner ℝ
        (fderiv ℝ Φ w (EuclideanSpace.single i 1)) (fderiv ℝ Φ w (EuclideanSpace.single j 1)) :
          Fin k → Fin k → ℝ)) := by
      refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
      exact continuous_inner.measurable.comp ((hcol i).prodMk (hcol j))
    have hdet : Continuous (fun f : Fin k → Fin k → ℝ => (Matrix.of f).det) :=
      (show Continuous (fun f : Fin k → Fin k → ℝ => Matrix.of f) from continuous_id).matrix_det
    exact Real.continuous_sqrt.measurable.comp (hdet.measurable.comp hmat)
  obtain ⟨-, hposm, hposeq⟩ := chart_change_of_variables P k Φ Ω A
    (fun x => ENNReal.ofReal (h x)) hΩ hΦLip hΦanti hAΦ hAm hh.aemeasurable.ennreal_ofReal
  obtain ⟨-, hnegm, hnegeq⟩ := chart_change_of_variables P k Φ Ω A
    (fun x => ENNReal.ofReal (-h x)) hΩ hΦLip hΦanti hAΦ hAm hh.neg.aemeasurable.ennreal_ofReal
  obtain ⟨-, -, habseq⟩ := chart_change_of_variables P k Φ Ω A
    (fun x => ‖h x‖ₑ) hΩ hΦLip hΦanti hAΦ hAm hh.aemeasurable.enorm
  have hhΦ : AEMeasurable (fun w => h (Φ w)) ((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict D) := by
    refine (hposm.ennreal_toReal.sub hnegm.ennreal_toReal).congr
      (Filter.Eventually.of_forall fun w => ?_)
    simp only [Pi.sub_apply]
    rcases le_total 0 (h (Φ w)) with hw | hw
    · rw [ENNReal.toReal_ofReal hw, ENNReal.ofReal_of_nonpos (by linarith), ENNReal.toReal_zero,
        sub_zero]
    · rw [ENNReal.ofReal_of_nonpos hw, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_zero]
      ring
  have hFint : IntegrableOn (fun w => h (Φ w) * J w) D (volume : Measure (EuclideanSpace ℝ (Fin k))) := by
    refine ⟨(hhΦ.mul hJm.aemeasurable).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have : ∫⁻ w in D, ‖h (Φ w) * J w‖ₑ = ∫⁻ x in A, ‖h x‖ₑ ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) := by
      rw [habseq]
      refine lintegral_congr fun w => ?_
      rw [enorm_mul, Real.enorm_eq_ofReal_abs (J w), abs_of_nonneg (hJ0 w)]
    rw [this]
    exact hh.2
  refine ⟨hFint, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hh,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hFint, hposeq, hnegeq]
  congr 2
  · refine lintegral_congr fun w => ?_
    rw [← ENNReal.ofReal_mul' (hJ0 w)]
  · refine lintegral_congr fun w => ?_
    rw [← ENNReal.ofReal_mul' (hJ0 w), neg_mul]
private theorem chart_orientation_sign : ∀ (P k : ℕ) (U M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k) (Φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin P)) (Ω : Set (EuclideanSpace ℝ (Fin k))), IsOpen U → IsRectifiableTriple U k M θ ξ → IsOpen Ω → ContDiff ℝ 1 Φ → (∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → ∃ σ : EuclideanSpace ℝ (Fin k) → ℝ, AEStronglyMeasurable σ ((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict (Ω ∩ Φ ⁻¹' M)) ∧ ∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict (Ω ∩ Φ ⁻¹' M)), (σ w = 1 ∨ σ w = -1) ∧ Real.sqrt (Matrix.of fun i j => inner ℝ (fderiv ℝ Φ w (EuclideanSpace.single i 1)) (fderiv ℝ Φ w (EuclideanSpace.single j 1))).det • ξ (Φ w) = σ w • simpleNVector (fun b => fderiv ℝ Φ w (EuclideanSpace.single b 1)) := by
  intro P k U M θ ξ Φ Ω hU hT hΩ hΦC1 hΦanti
  have hΦc : Continuous Φ := hΦC1.continuous
  have hΦm : Measurable Φ := hΦc.measurable
  set ξt := hT.aestronglyMeasurable.mk ξ with hξt
  have hξtm : StronglyMeasurable ξt := hT.aestronglyMeasurable.stronglyMeasurable_mk
  have hξeq : ∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), ξ x = ξt x :=
    hT.aestronglyMeasurable.ae_eq_mk
  have hgoodH : ∀ᵐ y ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict (M ∩ Φ '' Ω)),
      (∀ w ∈ Ω, Φ w = y → HasWeightedApproximateTangentSpaceAt k M θ y
          (LinearMap.range (fderiv ℝ Φ w).toLinearMap)) ∧
      (∃ τ : Fin k → EuclideanSpace ℝ (Fin P), Orthonormal ℝ τ ∧
        HasWeightedApproximateTangentSpaceAt k M θ y (Submodule.span ℝ (range τ)) ∧
        (ξ y = simpleNVector τ ∨ ξ y = -simpleNVector τ)) ∧
      ξ y = ξt y := by
    have h1 := weighted_tangent_on_c1_chart P k U M θ Φ Ω hU hT.subset
      hT.nullMeasurableSet hT.pos hT.integrableOn hΩ hΦC1 hΦanti
    have h2 := ae_restrict_of_ae_restrict_of_subset (inter_subset_left : M ∩ Φ '' Ω ⊆ M) hT.orients
    have h3 := ae_restrict_of_ae_restrict_of_subset (inter_subset_left : M ∩ Φ '' Ω ⊆ M) hξeq
    filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
    exact ⟨hy1, hy2, hy3⟩
  obtain ⟨hSm, hgood⟩ := ae_pullback P k M Φ Ω _ hΩ.measurableSet hΦm hΦanti
    hT.nullMeasurableSet hgoodH
  have hmemS : ∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict (Ω ∩ Φ ⁻¹' M)), w ∈ Ω ∩ Φ ⁻¹' M :=
    ae_restrict_mem₀ hSm
  set v : EuclideanSpace ℝ (Fin k) → Fin k → EuclideanSpace ℝ (Fin P) := fun w b => fderiv ℝ Φ w (EuclideanSpace.single b 1) with hv
  set J : EuclideanSpace ℝ (Fin k) → ℝ := fun w => Real.sqrt (Matrix.of fun i j => inner ℝ
    (fderiv ℝ Φ w (EuclideanSpace.single i 1)) (fderiv ℝ Φ w (EuclideanSpace.single j 1))).det
    with hJdef
  set β₀ : Covector (EuclideanSpace ℝ (Fin k)) k := wedgeCovectors k (fun a => (EuclideanSpace.proj a : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ))
    with hβ₀
  set β : EuclideanSpace ℝ (Fin k) → Covector (EuclideanSpace ℝ (Fin P)) k :=
    fun w => (ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.adjoint (fderiv ℝ Φ w)) β₀ : Covector (EuclideanSpace ℝ (Fin P)) k) with hβdef
  have hβv : ∀ w, β w (v w) = (Matrix.of fun i j => inner ℝ (v w i) (v w j)).det := by
    intro w
    simp only [hβdef, hβ₀, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeCovectors_apply_det]
    congr 1
    ext i j
    simp only [Matrix.of_apply, Function.comp_apply]
    have h1 := EuclideanSpace.inner_single_left (𝕜 := ℝ) i (1 : ℝ)
      (ContinuousLinearMap.adjoint (fderiv ℝ Φ w) (v w j))
    rw [ContinuousLinearMap.adjoint_inner_right] at h1
    simp only [map_one, one_mul] at h1
    rw [h1]
    rfl
  have hβc : Continuous β := by
    have hfd : Continuous (fderiv ℝ Φ) := hΦC1.continuous_fderiv one_ne_zero
    have hadj : Continuous (fun w => ContinuousLinearMap.adjoint (fderiv ℝ Φ w)) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin k)) (F := EuclideanSpace ℝ (Fin P))).continuous.comp hfd
    have hcomp : Continuous (fun A : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin k) =>
        (ContinuousAlternatingMap.compContinuousLinearMapCLM (A) : Covector (EuclideanSpace ℝ (Fin k)) k →L[ℝ] Covector (EuclideanSpace ℝ (Fin P)) k)) :=
      ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM
    exact (hcomp.comp hadj).clm_apply continuous_const
  set p : EuclideanSpace ℝ (Fin k) → ℝ := fun w => ξ (Φ w) (β w) with hp
  set σ : EuclideanSpace ℝ (Fin k) → ℝ := fun w => if 0 ≤ p w then 1 else -1 with hσdef
  have hpm : AEStronglyMeasurable p ((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict (Ω ∩ Φ ⁻¹' M)) := by
    have hξΦ : AEStronglyMeasurable (fun w => ξ (Φ w))
        ((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict (Ω ∩ Φ ⁻¹' M)) := by
      refine (hξtm.comp_measurable hΦm).aestronglyMeasurable.congr ?_
      filter_upwards [hgood] with w hw
      exact hw.2.2.symm
    have hpair : Continuous (fun q : NVector (EuclideanSpace ℝ (Fin P)) k × Covector (EuclideanSpace ℝ (Fin P)) k => q.1 q.2) :=
      isBoundedBilinearMap_apply.continuous
    exact hpair.comp_aestronglyMeasurable (hξΦ.prodMk hβc.aestronglyMeasurable)
  have hσm : AEStronglyMeasurable σ ((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict (Ω ∩ Φ ⁻¹' M)) := by
    have hs : Measurable (fun t : ℝ => if 0 ≤ t then (1 : ℝ) else -1) :=
      Measurable.ite measurableSet_Ici measurable_const measurable_const
    exact (hs.comp_aemeasurable hpm.aemeasurable).aestronglyMeasurable
  refine ⟨σ, hσm, ?_⟩
  filter_upwards [hgood, hmemS] with w hw hwS
  obtain ⟨hw1, ⟨τ, hτ, hτT, hξτ⟩, -⟩ := hw
  have hθpos : 0 < θ (Φ w) := hT.pos _ hwS.2
  have hrange : LinearMap.range (fderiv ℝ Φ w).toLinearMap = Submodule.span ℝ (range τ) :=
    HasWeightedApproximateTangentSpaceAt.unique hθpos.ne' (hw1 w hwS.1 rfl) hτT
  have hσval : σ w = 1 ∨ σ w = -1 := by
    simp only [hσdef]; split_ifs <;> simp
  refine ⟨hσval, ?_⟩
  have hvmem : ∀ b, v w b ∈ Submodule.span ℝ (range τ) := by
    intro b; rw [← hrange]; exact LinearMap.mem_range_self _ _
  have hvexp : ∀ b, (∑ a, inner ℝ (τ a) (v w b) • τ a) = v w b := by
    intro b
    obtain ⟨cf, hcf⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hvmem b)
    have hc : ∀ a, inner ℝ (τ a) (v w b) = cf a := by
      intro a; rw [← hcf]; exact hτ.inner_right_fintype cf a
    simp_rw [hc]; exact hcf
  set B : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun b a => inner ℝ (τ a) (v w b) with hB
  have hS : simpleNVector (v w) = B.det • simpleNVector τ := by
    rw [← simple_nvector_algebra.2 P k B τ]
    congr 1
    funext b
    simp only [hB, Matrix.of_apply]
    exact (hvexp b).symm
  have hsτ : ‖simpleNVector τ‖ = 1 := by
    have h := simple_nvector_algebra.1 P k τ
    have hG : (Matrix.of fun i j => inner ℝ (τ i) (τ j)) = (1 : Matrix (Fin k) (Fin k) ℝ) := by
      ext i j
      simp [Matrix.one_apply, orthonormal_iff_ite.mp hτ]
    rw [hG, Matrix.det_one] at h
    have h0 : 0 ≤ ‖simpleNVector τ‖ := ContinuousLinearMap.opNorm_nonneg _
    nlinarith [h]
  have hnsmul : ∀ (d : ℝ) (s : NVector (EuclideanSpace ℝ (Fin P)) k), ‖d • s‖ = |d| * ‖s‖ := by
    intro d s
    apply le_antisymm
    · simpa [Real.norm_eq_abs] using ContinuousLinearMap.opNorm_smul_le d s
    · by_cases hd : d = 0
      · simp only [hd, abs_zero, zero_mul]; exact ContinuousLinearMap.opNorm_nonneg _
      · have h := ContinuousLinearMap.opNorm_smul_le d⁻¹ (d • s)
        rw [smul_smul, inv_mul_cancel₀ hd, one_smul, Real.norm_eq_abs, abs_inv] at h
        have hpos : 0 < |d| := abs_pos.mpr hd
        calc |d| * ‖s‖ ≤ |d| * (|d|⁻¹ * ‖d • s‖) := by gcongr
          _ = ‖d • s‖ := by field_simp
  have hnormS : ‖simpleNVector (v w)‖ = |B.det| := by
    rw [hS, hnsmul, hsτ, mul_one]
  have hJ : J w = |B.det| := by
    have h := simple_nvector_algebra.1 P k (v w)
    change Real.sqrt (Matrix.of fun i j => inner ℝ (v w i) (v w j)).det = |B.det|
    rw [← h, Real.sqrt_sq (ContinuousLinearMap.opNorm_nonneg _), hnormS]
  have hSβ : simpleNVector (v w) (β w) = B.det ^ 2 := by
    rw [simpleNVector_apply, hβv, ← simple_nvector_algebra.1 P k (v w), hnormS,
      sq_abs]
  by_cases hd : B.det = 0
  · have hJ0 : J w = 0 := by rw [hJ, hd, abs_zero]
    have hS0 : simpleNVector (v w) = 0 := by rw [hS, hd, zero_smul]
    change J w • ξ (Φ w) = σ w • simpleNVector (v w)
    rw [hJ0, zero_smul, hS0, smul_zero]
  · have hs : simpleNVector τ (β w) = B.det := by
      have h1 : B.det * simpleNVector τ (β w) = B.det * B.det := by
        have := hSβ
        rw [hS, smul_apply, smul_eq_mul] at this
        rw [this]; ring
      exact mul_left_cancel₀ hd h1
    change J w • ξ (Φ w) = σ w • simpleNVector (v w)
    rw [hJ, hS, smul_smul]
    rcases hξτ with h | h
    · have hp' : p w = B.det := by
        change ξ (Φ w) (β w) = B.det
        rw [h, hs]
      rw [h]
      congr 1
      simp only [hσdef, hp']
      split_ifs with h0
      · rw [abs_of_nonneg h0]; ring
      · rw [abs_of_neg (lt_of_not_ge h0)]; ring
    · have hp' : p w = -B.det := by
        change ξ (Φ w) (β w) = -B.det
        rw [h, neg_apply, hs]
      rw [h]
      have hcoef : -|B.det| = σ w * B.det := by
        simp only [hσdef, hp']
        split_ifs with h0
        · have hneg : B.det < 0 := lt_of_le_of_ne (by linarith) hd
          rw [abs_of_neg hneg]; ring
        · have hpos : 0 < B.det := by linarith
          rw [abs_of_pos hpos]; ring
      ext γ
      simp only [smul_apply, neg_apply, smul_eq_mul]
      rw [← hcoef]; ring
private theorem chart_integral_representation : ∀ (P Q k : ℕ) (U M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k) (Φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin P)) (Ω : Set (EuclideanSpace ℝ (Fin k))) (G : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → IsRectifiableTriple U k M θ ξ → IsOpen Ω → ContDiff ℝ 1 Φ → (∃ K : ℝ≥0, LipschitzOnWith K Φ Ω) → (∃ c : ℝ, 0 < c ∧ ∀ w ∈ Ω, ∀ w' ∈ Ω, c * ‖w - w'‖ ≤ ‖Φ w - Φ w'‖) → G ⊆ M → G ⊆ Φ '' Ω → NullMeasurableSet G (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) → IntegrableOn θ G (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) → ∃ ψ : EuclideanSpace ℝ (Fin k) → ℝ, IntegrableOn ψ Ω (volume : Measure (EuclideanSpace ℝ (Fin k))) ∧ ∀ (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (A : EuclideanSpace ℝ (Fin P) → (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q))) (α : EuclideanSpace ℝ (Fin Q) → Covector (EuclideanSpace ℝ (Fin Q)) k), (∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict (Ω ∩ Φ ⁻¹' G)), HasFDerivAt (f ∘ Φ) ((A (Φ w)).comp (fderiv ℝ Φ w)) w) → IntegrableOn (fun x => θ x * nVectorPushforward k (A x) (ξ x) (α (f x))) G (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) → ∫ x in G, θ x * nVectorPushforward k (A x) (ξ x) (α (f x)) ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) = ∫ w in Ω, ψ w * α (f (Φ w)) (fun b => fderiv ℝ (f ∘ Φ) w (EuclideanSpace.single b 1)) ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) := by
  intro P Q k U M θ ξ Φ Ω G hU hT hΩ hΦC1 hΦLip hΦanti hGM hGΦ hGm hθG
  obtain ⟨c, hc, hcanti⟩ := hΦanti
  set J : EuclideanSpace ℝ (Fin k) → ℝ := fun w => Real.sqrt (Matrix.of fun i j => inner ℝ
    (fderiv ℝ Φ w (EuclideanSpace.single i 1)) (fderiv ℝ Φ w (EuclideanSpace.single j 1))).det
    with hJdef
  set D : Set (EuclideanSpace ℝ (Fin k)) := Ω ∩ Φ ⁻¹' G with hDdef
  have hDΩ : D ⊆ Ω := inter_subset_left
  have hDM : D ⊆ Ω ∩ Φ ⁻¹' M := fun w hw => ⟨hw.1, hGM hw.2⟩
  have hJlow : ∀ w ∈ Ω, c ^ k ≤ J w := fun w hw =>
    gram_det_lower_bound P k (fderiv ℝ Φ w) c hc.le
      (chart_fderiv_lower_bound P k Φ Ω c w hΩ hw
        ((hΦC1.differentiable one_ne_zero) w) hcanti)
  obtain ⟨σ, hσm, hσ⟩ := chart_orientation_sign P k U M θ ξ Φ Ω
    hU hT hΩ hΦC1 ⟨c, hc, hcanti⟩
  have hσD : ∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict D), (σ w = 1 ∨ σ w = -1) ∧
      J w • ξ (Φ w) = σ w • simpleNVector (fun b => fderiv ℝ Φ w (EuclideanSpace.single b 1)) :=
    ae_restrict_of_ae_restrict_of_subset hDM hσ
  have hθae : AEMeasurable (fun x => ENNReal.ofReal (θ x))
      ((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict G) := hθG.aemeasurable.ennreal_ofReal
  obtain ⟨hDm, hθΦm, hθCoV⟩ := chart_change_of_variables P k Φ Ω G
    (fun x => ENNReal.ofReal (θ x)) hΩ hΦLip ⟨c, hc, hcanti⟩ hGΦ hGm hθae
  have hmemD : ∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict D), w ∈ D := ae_restrict_mem₀ hDm
  have hθΦpos : ∀ w ∈ D, 0 < θ (Φ w) := fun w hw => hT.pos _ (hGM hw.2)
  have hθΦae : AEMeasurable (fun w => θ (Φ w)) ((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict D) := by
    refine hθΦm.ennreal_toReal.congr ?_
    filter_upwards [hmemD] with w hw
    exact ENNReal.toReal_ofReal (hθΦpos w hw).le
  have hσDm : AEStronglyMeasurable σ ((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict D) :=
    hσm.mono_measure (Measure.restrict_mono hDM le_rfl)
  have hDmΩ : NullMeasurableSet D ((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict Ω) :=
    hDm.mono_ac Measure.restrict_le_self.absolutelyContinuous
  have hrestrDΩ : ((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict Ω).restrict D =
      (volume : Measure (EuclideanSpace ℝ (Fin k))).restrict D := by
    rw [Measure.restrict_restrict₀ hDmΩ, inter_eq_left.mpr hDΩ]
  set F₁ : EuclideanSpace ℝ (Fin k) → ℝ := fun w => θ (Φ w) * σ w with hF₁
  set ψ : EuclideanSpace ℝ (Fin k) → ℝ := D.indicator F₁ with hψdef
  have hF₁m : AEStronglyMeasurable F₁ ((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict D) :=
    hθΦae.aestronglyMeasurable.mul hσDm
  have hψm : AEStronglyMeasurable ψ ((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict Ω) := by
    rw [hψdef, aestronglyMeasurable_indicator_iff₀ hDmΩ, hrestrDΩ]
    exact hF₁m
  have hck : 0 < c ^ k := pow_pos hc k
  have hck0 : ENNReal.ofReal (c ^ k) ≠ 0 := by simpa using hck
  refine ⟨ψ, ?_, ?_⟩
  · refine ⟨hψm, ?_⟩
    rw [HasFiniteIntegral]
    have h1 : ∫⁻ w in Ω, ‖ψ w‖ₑ = ∫⁻ w in D, ‖F₁ w‖ₑ := by
      have : (fun w => ‖ψ w‖ₑ) = D.indicator (fun w => ‖F₁ w‖ₑ) := by
        funext w
        by_cases hw : w ∈ D
        · simp [hψdef, hw]
        · simp [hψdef, hw]
      rw [this, lintegral_indicator₀ hDmΩ, hrestrDΩ]
    rw [h1]
    have h2 : ∫⁻ w in D, ‖F₁ w‖ₑ ≤ ∫⁻ w in D,
        (ENNReal.ofReal (c ^ k))⁻¹ * (ENNReal.ofReal (θ (Φ w)) * ENNReal.ofReal (J w)) := by
      refine lintegral_mono_ae ?_
      filter_upwards [hσD, hmemD] with w hw hwD
      have hθp := hθΦpos w hwD
      have hσ1 : |σ w| = 1 := by rcases hw.1 with h | h <;> simp [h]
      have hle : c ^ k ≤ J w := hJlow w hwD.1
      calc ‖F₁ w‖ₑ = ENNReal.ofReal (θ (Φ w)) := by
            rw [hF₁, Real.enorm_eq_ofReal_abs, abs_mul, hσ1, abs_of_pos hθp, mul_one]
        _ = (ENNReal.ofReal (c ^ k))⁻¹ * (ENNReal.ofReal (θ (Φ w)) * ENNReal.ofReal (c ^ k)) := by
            rw [mul_comm (ENNReal.ofReal (θ (Φ w))), ← mul_assoc,
              ENNReal.inv_mul_cancel hck0 ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal (c ^ k))⁻¹ * (ENNReal.ofReal (θ (Φ w)) * ENNReal.ofReal (J w)) := by
            gcongr
    refine lt_of_le_of_lt h2 ?_
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hck0), ← hθCoV]
    refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by simpa using hck)) ?_
    refine lt_of_le_of_lt ?_ hθG.2
    refine lintegral_mono fun x => ?_
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  · intro f A α hfd hint
    obtain ⟨-, hcov⟩ := signed_change_of_variables P k Φ Ω G
      (fun x => θ x * nVectorPushforward k (A x) (ξ x) (α (f x)))
      hΩ hΦLip ⟨c, hc, hcanti⟩ hGΦ hGm hint
    rw [hcov]
    have hR : ∫ w in Ω, ψ w * α (f (Φ w))
          (fun b => fderiv ℝ (f ∘ Φ) w (EuclideanSpace.single b 1)) =
        ∫ w in D, F₁ w * α (f (Φ w))
          (fun b => fderiv ℝ (f ∘ Φ) w (EuclideanSpace.single b 1)) := by
      have : (fun w => ψ w * α (f (Φ w))
            (fun b => fderiv ℝ (f ∘ Φ) w (EuclideanSpace.single b 1))) =
          D.indicator (fun w => F₁ w * α (f (Φ w))
            (fun b => fderiv ℝ (f ∘ Φ) w (EuclideanSpace.single b 1))) := by
        funext w
        by_cases hw : w ∈ D
        · simp [hψdef, hw]
        · simp [hψdef, hw]
      rw [this, integral_indicator₀ hDmΩ, hrestrDΩ]
    rw [hR]
    refine setIntegral_congr_ae₀ hDm ?_
    have hgood := (ae_restrict_iff'₀ hDm).mp (hσD.and hfd)
    filter_upwards [hgood] with w hw hwD
    obtain ⟨⟨-, hJξ⟩, hder⟩ := hw hwD
    set v : Fin k → EuclideanSpace ℝ (Fin P) := fun b => fderiv ℝ Φ w (EuclideanSpace.single b 1) with hv
    set β : Covector (EuclideanSpace ℝ (Fin P)) k := (ContinuousAlternatingMap.compContinuousLinearMapCLM (A (Φ w)) (α (f (Φ w))) : Covector (EuclideanSpace ℝ (Fin P)) k) with hβ
    have key : ξ (Φ w) β * J w = σ w * β v := by
      have := congrArg (fun T : NVector (EuclideanSpace ℝ (Fin P)) k => T β) hJξ
      simp only [smul_apply, smul_eq_mul, simpleNVector_apply] at this
      linarith [this]
    have hfv : (fun b => fderiv ℝ (f ∘ Φ) w (EuclideanSpace.single b 1)) =
        (A (Φ w)) ∘ v := by
      funext b
      rw [hder.fderiv]
      rfl
    have hβv : β v = α (f (Φ w)) ((A (Φ w)) ∘ v) := by
      rw [hβ, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
      rfl
    change θ (Φ w) * nVectorPushforward k (A (Φ w)) (ξ (Φ w)) (α (f (Φ w))) * J w =
      F₁ w * α (f (Φ w)) (fun b => fderiv ℝ (f ∘ Φ) w (EuclideanSpace.single b 1))
    have hpush : nVectorPushforward k (A (Φ w)) (ξ (Φ w)) (α (f (Φ w))) = ξ (Φ w) β := rfl
    rw [hpush, mul_assoc, key, hβv, hfv, hF₁]
    ring
private theorem pushforward_integrand_bound : ∀ (P Q k : ℕ) (U M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k) (A : EuclideanSpace ℝ (Fin P) → (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q))) (β : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin Q)) k) (Λ : ℝ), IsOpen U → IsRectifiableTriple U k M θ ξ → AEStronglyMeasurable (fun x => nVectorPushforward k (A x) (ξ x)) ((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) → AEStronglyMeasurable β ((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) → (∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), ∀ Tx : Submodule ℝ (EuclideanSpace ℝ (Fin P)), HasWeightedApproximateTangentSpaceAt k M θ x Tx → ∀ v ∈ Tx, ‖A x v‖ ≤ Λ * ‖v‖) → AEStronglyMeasurable (fun x => θ x * nVectorPushforward k (A x) (ξ x) (β x)) ((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) ∧ ∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), |θ x * nVectorPushforward k (A x) (ξ x) (β x)| ≤ Λ ^ k * ‖β x‖ * θ x := by
  intro P Q k U M θ ξ A β Λ hU hT hAξm hβm hA
  set Kq : ℕ → Set (EuclideanSpace ℝ (Fin P)) := fun q =>
    closedBall (0 : EuclideanSpace ℝ (Fin P)) q ∩ (thickening (1 / ((q : ℝ) + 1)) Uᶜ)ᶜ with hKq
  have hKqc : ∀ q, IsCompact (Kq q) := fun q =>
    (isCompact_closedBall _ _).inter_right isOpen_thickening.isClosed_compl
  have hKqU : ∀ q, Kq q ⊆ U := by
    intro q x hx
    by_contra hxU
    exact hx.2 (Metric.self_subset_thickening (by positivity) _ hxU)
  have hUcov : U ⊆ ⋃ q, Kq q := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨q₁, hq₁⟩ := exists_nat_one_div_lt hε
    obtain ⟨q₂, hq₂⟩ := exists_nat_ge ‖x‖
    refine mem_iUnion.mpr ⟨max q₁ q₂, ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      exact hq₂.trans (by exact_mod_cast le_max_right q₁ q₂)
    · intro hth
      obtain ⟨z, hz, hdz⟩ := Metric.mem_thickening_iff.mp hth
      apply hz
      apply hball
      rw [mem_ball, dist_comm]
      calc dist x z < 1 / ((max q₁ q₂ : ℕ) + 1 : ℝ) := hdz
        _ ≤ 1 / ((q₁ : ℝ) + 1) := by
            gcongr
            exact_mod_cast le_max_left q₁ q₂
        _ < ε := hq₁
  have hMeq : M = ⋃ q, M ∩ Kq q := by
    ext x
    simp only [mem_iUnion, mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨q, hq⟩ := mem_iUnion.mp (hUcov (hT.subset hx))
      exact ⟨q, hx, hq⟩
    · rintro ⟨q, hx, -⟩; exact hx
  have hθm : AEStronglyMeasurable θ ((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) := by
    rw [hMeq, aestronglyMeasurable_iUnion_iff]
    intro q
    exact (hT.integrableOn (Kq q) (hKqc q) (hKqU q)).aestronglyMeasurable
  constructor
  · have hpair : Continuous (fun p : NVector (EuclideanSpace ℝ (Fin Q)) k × Covector (EuclideanSpace ℝ (Fin Q)) k => p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous
    exact hθm.mul (hpair.comp_aestronglyMeasurable (hAξm.prodMk hβm))
  · filter_upwards [hT.orients, hA, ae_restrict_mem₀ hT.nullMeasurableSet] with x hor hAx hxM
    obtain ⟨τ, hτ, hτT, hξτ⟩ := hor
    have hθ : 0 < θ x := hT.pos x hxM
    have hb : ∀ a, ‖A x (τ a)‖ ≤ Λ := fun a => by
      have := hAx _ hτT (τ a) (Submodule.subset_span (mem_range_self a))
      rwa [hτ.1 a, mul_one] at this
    have hval : |nVectorPushforward k (A x) (ξ x) (β x)| = |β x (fun a => A x (τ a))| := by
      rcases hξτ with h | h
      · rw [h, nVectorPushforward_simple, simpleNVector_apply]; rfl
      · have : nVectorPushforward k (A x) (-simpleNVector τ) (β x) =
            -(nVectorPushforward k (A x) (simpleNVector τ) (β x)) := rfl
        rw [h, this, abs_neg, nVectorPushforward_simple, simpleNVector_apply]; rfl
    have hprod : ∏ a, ‖A x (τ a)‖ ≤ Λ ^ k := by
      calc ∏ a, ‖A x (τ a)‖ ≤ ∏ _a : Fin k, Λ :=
            Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) (fun a _ => hb a)
        _ = Λ ^ k := by simp
    have hle : |β x (fun a => A x (τ a))| ≤ Λ ^ k * ‖β x‖ := by
      calc |β x (fun a => A x (τ a))| = ‖β x (fun a => A x (τ a))‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖β x‖ * ∏ a, ‖A x (τ a)‖ := ContinuousAlternatingMap.le_opNorm _ _
        _ ≤ ‖β x‖ * Λ ^ k := by gcongr
        _ = Λ ^ k * ‖β x‖ := mul_comm _ _
    rw [abs_mul, abs_of_pos hθ, hval]
    calc θ x * |β x (fun a => A x (τ a))| ≤ θ x * (Λ ^ k * ‖β x‖) := by gcongr
      _ = Λ ^ k * ‖β x‖ * θ x := by ring
private theorem tendsto_setIntegral_of_partition : ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (S : Set X) (E : ℕ → Set X) (f : ℕ → X → ℝ) (f₀ G : X → ℝ), (∀ i, NullMeasurableSet (E i) μ) → Pairwise (Function.onFun Disjoint E) → S =ᵐ[μ] (⋃ i, E i) → IntegrableOn G S μ → (∀ j, AEStronglyMeasurable (f j) (μ.restrict S)) → AEStronglyMeasurable f₀ (μ.restrict S) → (∀ᶠ j in atTop, ∀ᵐ x ∂(μ.restrict S), |f j x| ≤ G x) → (∀ᵐ x ∂(μ.restrict S), |f₀ x| ≤ G x) → (∀ i, Tendsto (fun j => ∫ x in E i, f j x ∂μ) atTop (𝓝 (∫ x in E i, f₀ x ∂μ))) → Tendsto (fun j => ∫ x in S, f j x ∂μ) atTop (𝓝 (∫ x in S, f₀ x ∂μ)) := by
  intro X _ μ S E f f₀ G hEm hEd hSE hG hfm hf₀m hfb hf₀b hlim
  have hres : μ.restrict S = μ.restrict (⋃ i, E i) := Measure.restrict_congr_set hSE
  have hGS' : IntegrableOn G (⋃ i, E i) μ := by rw [IntegrableOn, ← hres]; exact hG
  have hint : ∀ᶠ j in atTop, IntegrableOn (f j) (⋃ i, E i) μ := by
    filter_upwards [hfb] with j hj
    rw [IntegrableOn, ← hres]
    exact Integrable.mono' hG (hfm j) (by simpa [Real.norm_eq_abs] using hj)
  have hint₀ : IntegrableOn f₀ (⋃ i, E i) μ := by
    rw [IntegrableOn, ← hres]
    exact Integrable.mono' hG hf₀m (by simpa [Real.norm_eq_abs] using hf₀b)
  have hdisj : Pairwise (Function.onFun (AEDisjoint μ) E) := fun i j hij => (hEd hij).aedisjoint
  have hsumj : ∀ᶠ j in atTop, ∫ x in S, f j x ∂μ = ∑' i, ∫ x in E i, f j x ∂μ := by
    filter_upwards [hint] with j hj
    rw [setIntegral_congr_set hSE, integral_iUnion_ae hEm hdisj hj]
  have hsum₀ : ∫ x in S, f₀ x ∂μ = ∑' i, ∫ x in E i, f₀ x ∂μ := by
    rw [setIntegral_congr_set hSE, integral_iUnion_ae hEm hdisj hint₀]
  have hEsub : ∀ i, μ.restrict (E i) ≤ μ.restrict S := fun i => by
    rw [hres]; exact Measure.restrict_mono (subset_iUnion E i) le_rfl
  have hbsum : Summable (fun i => ∫ x in E i, G x ∂μ) :=
    (hasSum_integral_iUnion_ae hEm hdisj hGS').summable
  have hbound : ∀ᶠ j in atTop, ∀ i, ‖∫ x in E i, f j x ∂μ‖ ≤ ∫ x in E i, G x ∂μ := by
    filter_upwards [hfb] with j hj i
    refine norm_integral_le_of_norm_le (hGS'.mono_set (subset_iUnion E i)) ?_
    have hj' : ∀ᵐ x ∂(μ.restrict S), ‖f j x‖ ≤ G x := by simpa [Real.norm_eq_abs] using hj
    exact ae_mono (hEsub i) hj'
  have tannery : ∀ (a : ℕ → ℕ → ℝ) (a₀ b : ℕ → ℝ), Summable b →
      (∀ i, Tendsto (fun j => a j i) atTop (𝓝 (a₀ i))) → (∀ᶠ j in atTop, ∀ i, ‖a j i‖ ≤ b i) →
      Tendsto (fun j => ∑' i, a j i) atTop (𝓝 (∑' i, a₀ i)) := by
    intro a a₀ b hb ha hab
    have ha₀b : ∀ i, ‖a₀ i‖ ≤ b i := fun i =>
      le_of_tendsto (tendsto_norm.comp (ha i)) (hab.mono fun j hj => hj i)
    have hsum₀' : Summable fun i => ‖a₀ i‖ :=
      hb.of_norm_bounded fun i => (norm_norm (a₀ i)).symm ▸ ha₀b i
    have hsumj' : ∀ᶠ j in atTop, Summable fun i => ‖a j i‖ := by
      filter_upwards [hab] with j hj
      exact hb.of_norm_bounded <| by simpa only [norm_norm] using hj
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨B, hB⟩ := hb
    obtain ⟨T, hT⟩ : ∃ T : Finset ℕ, dist (∑ i ∈ T, b i) B < ε / 3 := by
      rw [HasSum, Metric.tendsto_nhds] at hB
      exact Eventually.exists <| hB _ (by positivity)
    have htail : ∑' i : (Tᶜ : Set ℕ), b i < ε / 3 := by
      calc _ ≤ ‖∑' i : (Tᶜ : Set ℕ), b i‖ := Real.le_norm_self _
           _ = ‖B - ∑ i ∈ T, b i‖ := congrArg _ ?_
           _ < ε / 3 := by rwa [dist_eq_norm, norm_sub_rev] at hT
      simpa only [hB.summable.sum_add_tsum_compl, eq_sub_iff_add_eq'] using hB.tsum_eq
    have hfin : Tendsto (fun j => ∑ i ∈ T, a j i) atTop (𝓝 (∑ i ∈ T, a₀ i)) :=
      tendsto_finsetSum _ fun i _ => ha i
    rw [Metric.tendsto_nhds] at hfin
    filter_upwards [hfin (ε / 3) (by positivity), hsumj', hab] with j hj hsj hbj
    rw [dist_eq_norm, ← hsj.of_norm.tsum_sub hsum₀'.of_norm,
      ← (hsj.of_norm.sub hsum₀'.of_norm).sum_add_tsum_compl (s := T),
      (by ring : ε = ε / 3 + (ε / 3 + ε / 3))]
    refine (norm_add_le _ _).trans_lt (add_lt_add ?_ ?_)
    · simpa only [dist_eq_norm, Finset.sum_sub_distrib] using hj
    · rw [(hsj.subtype _).of_norm.tsum_sub (hsum₀'.subtype _).of_norm]
      refine (norm_sub_le _ _).trans_lt (add_lt_add ?_ ?_)
      · refine ((norm_tsum_le_tsum_norm (hsj.subtype _)).trans ?_).trans_lt htail
        exact (hsj.subtype _).tsum_le_tsum (hbj ·) (hB.summable.subtype _)
      · refine ((norm_tsum_le_tsum_norm (hsum₀'.subtype _)).trans ?_).trans_lt htail
        exact (hsum₀'.subtype _).tsum_le_tsum (ha₀b ·) (hB.summable.subtype _)
  have htan := tannery (fun j i => ∫ x in E i, f j x ∂μ) (fun i => ∫ x in E i, f₀ x ∂μ)
    (fun i => ∫ x in E i, G x ∂μ) hbsum hlim hbound
  rw [hsum₀]
  exact htan.congr' (hsumj.mono fun j hj => hj.symm)
private theorem tangential_pushforward_aestronglyMeasurable : ∀ (P Q k : ℕ) (U M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (L : EuclideanSpace ℝ (Fin P) → (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q))), IsOpen U → IsRectifiableTriple U k M θ ξ → LocallyLipschitzOn U f → (∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), ∀ Tx : Submodule ℝ (EuclideanSpace ℝ (Fin P)), HasWeightedApproximateTangentSpaceAt k M θ x Tx → ∀ v ∈ Tx, HasDerivAt (fun t : ℝ => f (x + t • v)) (L x v) 0) → AEStronglyMeasurable (fun x => nVectorPushforward k (L x) (ξ x)) ((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) := by
  intro P Q k U M θ ξ f L hU hT hf hL
  obtain ⟨Φ, Ω, hΩ, hΦ, hLip, hanti, hcover⟩ :=
    countably_rectifiable_c1_cover P k M hT.countablyRectifiable
  obtain ⟨L', hL'm, -, hL'⟩ :=
    measurable_chart_differential P Q k Φ Ω f hΩ hΦ hanti
  have hgood : ∀ j, ∃ E : Set (EuclideanSpace ℝ (Fin k)), E ⊆ Ω j ∧ (volume : Measure (EuclideanSpace ℝ (Fin k))) E = 0 ∧
      ∀ w ∈ Ω j, Φ j w ∈ M → w ∉ E →
        HasWeightedApproximateTangentSpaceAt k M θ (Φ j w)
            (LinearMap.range (fderiv ℝ (Φ j) w).toLinearMap) ∧
          HasFDerivAt (f ∘ Φ j) ((L (Φ j w)).comp (fderiv ℝ (Φ j) w)) w := by
    intro j
    have h := chart_chain_rule P Q k U M θ ξ f L (Φ j) (Ω j) hU hT hf hL (hΩ j)
      (hΦ j) (hanti j)
    refine ⟨{w | ¬ (HasWeightedApproximateTangentSpaceAt k M θ (Φ j w)
        (LinearMap.range (fderiv ℝ (Φ j) w).toLinearMap) ∧
          HasFDerivAt (f ∘ Φ j) ((L (Φ j w)).comp (fderiv ℝ (Φ j) w)) w)} ∩ (Ω j ∩ Φ j ⁻¹' M),
      fun w hw => hw.2.1,
      nonpos_iff_eq_zero.1 ((Measure.le_restrict_apply _ _).trans_eq (ae_iff.1 h)), ?_⟩
    intro w hw hwM hwE
    by_contra hcon
    exact hwE ⟨hcon, hw, hwM⟩
  choose E hEΩ hE0 hEgood using hgood
  have hΦE : ∀ j, (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) (Φ j '' E j) = 0 := by
    intro j
    obtain ⟨K, hK⟩ := hLip j
    refine nonpos_iff_eq_zero.1 ?_
    have h := (hK.mono (hEΩ j)).euclideanHausdorffMeasure_image_le k
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, hE0 j, mul_zero] at h
    exact h
  have hcov : ∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), x ∈ ⋃ j, Φ j '' Ω j := by
    rw [ae_iff, Measure.restrict_apply₀' hT.nullMeasurableSet]
    refine measure_mono_null ?_ hcover
    intro x hx
    exact ⟨hx.2, hx.1⟩
  have hnot : ∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), ∀ j, x ∉ Φ j '' E j :=
    ae_all_iff.2 fun j => ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (hΦE j))
  have heq : (fun x => nVectorPushforward k (L' x) (ξ x)) =ᵐ[(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M]
      fun x => nVectorPushforward k (L x) (ξ x) := by
    filter_upwards [ae_restrict_mem₀ hT.nullMeasurableSet, hcov, hnot, hT.orients]
      with x hxM hxc hxE hor
    obtain ⟨τ, -, hτ, hξ⟩ := hor
    obtain ⟨j, w, hw, hΦw, hA, -⟩ := hL' x hxc
    have hwM : Φ j w ∈ M := by rw [hΦw]; exact hxM
    have hwE : w ∉ E j := fun hwE => hxE j ⟨w, hwE, hΦw⟩
    obtain ⟨hW, hD⟩ := hEgood j w hw hwM hwE
    rw [hΦw] at hW hD
    have hspan := HasWeightedApproximateTangentSpaceAt.unique (hT.pos x hxM).ne' hτ hW
    have hcomp : L' x ∘ τ = L x ∘ τ := by
      funext a
      obtain ⟨s, hs⟩ : τ a ∈ LinearMap.range (fderiv ℝ (Φ j) w).toLinearMap :=
        hspan ▸ Submodule.subset_span (mem_range_self a)
      have hs' : fderiv ℝ (Φ j) w s = τ a := hs
      rw [Function.comp_apply, Function.comp_apply, ← hs', hA s, hD.fderiv,
        ContinuousLinearMap.comp_apply]
    rcases hξ with hξ | hξ
    · rw [hξ, nVectorPushforward_simple, nVectorPushforward_simple, hcomp]
    · ext ω
      simp only [nVectorPushforward, hξ, ContinuousLinearMap.comp_apply,
        neg_apply, simpleNVector_apply, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      rw [hcomp]
  have hcont : Continuous fun p : (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q)) × NVector (EuclideanSpace ℝ (Fin P)) k =>
      nVectorPushforward k p.1 p.2 :=
    continuous_snd.clm_comp
      (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp continuous_fst)
  exact (hcont.comp_aestronglyMeasurable
    (hL'm.aestronglyMeasurable.prodMk hT.aestronglyMeasurable)).congr heq
theorem exists_contDiff_compactSupport_integral_sub_lt :
    ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)), IsOpen Ω → IntegrableOn c Ω (volume : Measure (EuclideanSpace ℝ (Fin n))) → ∀ δ : ℝ, 0 < δ → ∃ b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b ∧ HasCompactSupport b ∧ tsupport b ⊆ Ω ∧ ∫ w in Ω, ‖c w - b w‖ < δ := by
  intro n Ω c hΩ hc δ hδ
  obtain ⟨F, hFc, hFΩ, hFU, hFm⟩ := hΩ.exists_iUnion_isClosed
  have hKc : ∀ j : ℕ, IsCompact (F j ∩ closedBall 0 j) := fun j =>
    (isCompact_closedBall 0 j).inter_left (hFc j)
  have hKΩ : ∀ j : ℕ, F j ∩ closedBall 0 j ⊆ Ω := fun j => inter_subset_left.trans (hFΩ j)
  have hKm : Monotone fun j : ℕ => F j ∩ closedBall (0 : EuclideanSpace ℝ (Fin n)) j := fun i j hij =>
    inter_subset_inter (hFm hij) (closedBall_subset_closedBall (Nat.cast_le.2 hij))
  have hKU : ⋃ j : ℕ, F j ∩ closedBall (0 : EuclideanSpace ℝ (Fin n)) j = Ω := by
    refine Subset.antisymm (iUnion_subset hKΩ) fun w hw => ?_
    rw [← hFU] at hw
    obtain ⟨i, hi⟩ := mem_iUnion.1 hw
    refine mem_iUnion.2 ⟨max i ⌈‖w‖⌉₊, hFm (le_max_left _ _) hi, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  have hcn : IntegrableOn (fun w => ‖c w‖) Ω := hc.norm
  obtain ⟨K, hK, hKΩ', htail⟩ : ∃ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K ∧ K ⊆ Ω ∧
      ∫ w in Ω \ K, ‖c w‖ < δ / 2 := by
    have hlim := tendsto_setIntegral_of_monotone (fun j => (hKc j).measurableSet) hKm
      (by rw [hKU]; exact hcn)
    rw [hKU] at hlim
    obtain ⟨j, hj⟩ := ((tendsto_order.1 hlim).1 _ (sub_lt_self _ (half_pos hδ))).exists
    refine ⟨_, hKc j, hKΩ j, ?_⟩
    rw [setIntegral_sdiff (hKc j).measurableSet hcn (hKΩ j)]
    linarith
  have hdense : ∀ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), Integrable f → ∀ ε : ℝ, 0 < ε →
      ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧ HasCompactSupport g ∧
        ∫ w, ‖f w - g w‖ ≤ ε := by
    intro f hf ε hε
    have hind : ∀ (v : EuclideanSpace ℝ (Fin n)) ⦃s : Set (EuclideanSpace ℝ (Fin n))⦄, MeasurableSet s → volume s < ∞ →
        ∀ {η : ℝ≥0∞}, η ≠ 0 → ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          eLpNorm (g - s.indicator fun _ => v) 1 volume ≤ η ∧
            (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧ HasCompactSupport g) := by
      intro v s hs hμs η hη
      obtain ⟨θ, hθ0, hθ⟩ := ENNReal.exists_nnreal_pos_mul_lt
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top enorm_ne_top : 2 * ‖v‖ₑ ≠ ∞) hη
      have hθ0' : (θ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hθ0.ne'
      obtain ⟨A, hAs, hA, hsA⟩ := hs.exists_isCompact_sdiff_lt hμs.ne hθ0'
      obtain ⟨U, hsU, hU, -, hUs⟩ := hs.exists_isOpen_sdiff_lt hμs.ne hθ0'
      obtain ⟨L, hL, hAL, hLU⟩ := exists_compact_between hA hU (hAs.trans hsU)
      obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff
        (n := (⊤ : ℕ∞)) isOpen_interior hA.isClosed hAL
      have hχ0 : ∀ x, x ∉ interior L → χ x = 0 := fun x hx =>
        Function.notMem_support.1 (by rw [hχs]; exact hx)
      refine ⟨fun x => χ x • v, ?_, hχ.smul contDiff_const, ?_⟩
      · calc eLpNorm ((fun x => χ x • v) - s.indicator fun _ => v) 1 volume
            ≤ eLpNorm ((U \ A).indicator fun _ => v) 1 volume := by
              refine eLpNorm_mono ((hχ.continuous.smul continuous_const).aestronglyMeasurable.sub
                (aestronglyMeasurable_const.indicator hs)) fun x => ?_
              rw [Pi.sub_apply]
              by_cases hxA : x ∈ A
              · simp [(hχ1 x).1 hxA, indicator_of_mem (hAs hxA)]
              by_cases hxU : x ∈ U
              · rw [indicator_of_mem (mem_sdiff_of_mem hxU hxA)]
                obtain ⟨h0, h1⟩ := hχr (mem_range_self x)
                by_cases hxs : x ∈ s
                · rw [indicator_of_mem hxs,
                    show χ x • v - v = (χ x - 1) • v by rw [sub_smul, one_smul], norm_smul,
                    Real.norm_eq_abs]
                  calc |χ x - 1| * ‖v‖ ≤ 1 * ‖v‖ := by
                        gcongr; rw [abs_le]; constructor <;> linarith
                    _ = ‖v‖ := one_mul _
                · rw [indicator_of_notMem hxs, sub_zero, norm_smul, Real.norm_eq_abs]
                  calc |χ x| * ‖v‖ ≤ 1 * ‖v‖ := by
                        gcongr; rw [abs_le]; constructor <;> linarith
                    _ = ‖v‖ := one_mul _
              · have hxs : x ∉ s := fun h => hxU (hsU h)
                have hxL : x ∉ interior L := fun h => hxU (hLU (interior_subset h))
                simp [hχ0 x hxL, hxs]
          _ = ‖v‖ₑ * volume (U \ A) := by
              rw [eLpNorm_indicator_const (hU.measurableSet.diff hA.measurableSet).nullMeasurableSet
                one_ne_zero ENNReal.one_ne_top]
              simp
          _ ≤ ‖v‖ₑ * (θ + θ) := by
              gcongr
              calc volume (U \ A) ≤ volume ((U \ s) ∪ (s \ A)) := measure_mono fun x hx => by
                    by_cases hxs : x ∈ s
                    · exact Or.inr ⟨hxs, hx.2⟩
                    · exact Or.inl ⟨hx.1, hxs⟩
                _ ≤ volume (U \ s) + volume (s \ A) := measure_union_le _ _
                _ ≤ θ + θ := add_le_add hUs.le hsA.le
          _ = θ * (2 * ‖v‖ₑ) := by ring
          _ ≤ η := hθ.le
      · exact HasCompactSupport.intro hL fun x hx => by
          simp [hχ0 x fun h => hx (interior_subset h)]
    obtain ⟨g, hfg, hg, hgc⟩ := (memLp_one_iff_integrable.2 hf).induction_dense
      ENNReal.one_ne_top
      (fun g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) => ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧ HasCompactSupport g)
      hind (fun f g hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩) (ENNReal.ofReal_pos.2 hε).ne'
    refine ⟨g, hg, hgc, ?_⟩
    have hm : AEStronglyMeasurable (f - g) volume :=
      (hf.sub (hg.continuous.integrable_of_hasCompactSupport hgc)).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_enorm hm] at hfg
    change ∫ w, ‖(f - g) w‖ ≤ ε
    rw [integral_norm_eq_lintegral_enorm hm]
    exact ENNReal.toReal_le_of_le_ofReal hε.le hfg
  have hKi : Integrable (K.indicator c) :=
    (integrable_indicator_iff hK.measurableSet).2 (hc.mono_set hKΩ')
  obtain ⟨b₀, hb₀, hb₀c, hb₀K⟩ := hdense _ hKi (δ / 2) (half_pos hδ)
  have hb₀i : Integrable b₀ := hb₀.continuous.integrable_of_hasCompactSupport hb₀c
  obtain ⟨L, hL, hKL, hLΩ⟩ := exists_compact_between hK hΩ hKΩ'
  obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) isOpen_interior hK.isClosed hKL
  have hχL : tsupport χ ⊆ L := by
    rw [tsupport, hχs]
    exact closure_minimal interior_subset hL.isClosed
  have hχc : HasCompactSupport χ := hL.of_isClosed_subset (isClosed_tsupport _) hχL
  have hbc : HasCompactSupport fun w => χ w • b₀ w := hχc.smul_right
  have hbi : Integrable fun w => χ w • b₀ w :=
    (hχ.continuous.smul hb₀.continuous).integrable_of_hasCompactSupport hbc
  refine ⟨fun w => χ w • b₀ w, hχ.smul hb₀, hbc,
    (tsupport_smul_subset_left _ _).trans (hχL.trans hLΩ), ?_⟩
  have hptw : ∀ w, ‖c w - χ w • b₀ w‖ ≤ ‖Kᶜ.indicator c w‖ + ‖K.indicator c w - b₀ w‖ := by
    intro w
    by_cases hw : w ∈ K
    · simp [(hχ1 w).1 hw, hw]
    · rw [indicator_of_mem (mem_compl hw), indicator_of_notMem hw, zero_sub, norm_neg]
      obtain ⟨h0, h1⟩ := hχr (mem_range_self w)
      calc ‖c w - χ w • b₀ w‖ ≤ ‖c w‖ + ‖χ w • b₀ w‖ := norm_sub_le _ _
        _ ≤ ‖c w‖ + ‖b₀ w‖ := by
          gcongr
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
          exact mul_le_of_le_one_left (norm_nonneg _) h1
  have h1 : ∫ w in Ω, ‖Kᶜ.indicator c w‖ < δ / 2 := by
    simp_rw [norm_indicator_eq_indicator_norm]
    rw [setIntegral_indicator hK.measurableSet.compl, ← sdiff_eq]
    exact htail
  have h2 : ∫ w in Ω, ‖K.indicator c w - b₀ w‖ ≤ δ / 2 :=
    (setIntegral_le_integral (hKi.sub hb₀i).norm
      (Eventually.of_forall fun _ => norm_nonneg _)).trans hb₀K
  calc ∫ w in Ω, ‖c w - χ w • b₀ w‖
      ≤ ∫ w in Ω, (‖Kᶜ.indicator c w‖ + ‖K.indicator c w - b₀ w‖) :=
        setIntegral_mono (hc.sub hbi.integrableOn).norm
          ((hc.indicator hK.measurableSet.compl).norm.add (hKi.sub hb₀i).norm.integrableOn) hptw
    _ = (∫ w in Ω, ‖Kᶜ.indicator c w‖) + ∫ w in Ω, ‖K.indicator c w - b₀ w‖ :=
        integral_add (hc.indicator hK.measurableSet.compl).norm (hKi.sub hb₀i).norm.integrableOn
    _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le h1 h2
    _ = δ := add_halves δ
private theorem scalar_smooth_dense :
    ∀ (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin k))) (η : EuclideanSpace ℝ (Fin k) → ℝ), IsOpen Ω → IntegrableOn η Ω (volume : Measure (EuclideanSpace ℝ (Fin k))) → ∀ ε : ℝ, 0 < ε → ∃ φ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧ ∫ w in Ω, |η w - φ w| ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) < ε := by
  intro k Ω η hΩ hη ε hε
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · by_cases hΩe : Ω = ∅
    · subst hΩe
      exact ⟨0, contDiff_const, HasCompactSupport.zero, by simp, by simpa using hε⟩
    · have hΩu : Ω = univ := by
        obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hΩe
        exact eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
      have hconst : η = fun _ => η 0 := funext fun x => congrArg η (Subsingleton.elim x 0)
      refine ⟨η, ?_, ?_, by simp [hΩu], by simpa using hε⟩
      · rw [hconst]
        exact contDiff_const
      · exact subsingleton_of_subsingleton.isCompact.of_isClosed_subset (isClosed_tsupport _)
          (subset_univ _)
  · let i₀ : Fin k := ⟨0, hk⟩
    let e : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i₀ (1 : ℝ)
    have he : e i₀ = 1 := by simp [e]
    have hc : IntegrableOn (fun w => η w • e) Ω := hη.smul_const e
    obtain ⟨b, hb, hbc, hbΩ, hbε⟩ :=
      exists_contDiff_compactSupport_integral_sub_lt k Ω (fun w => η w • e) hΩ hc ε hε
    let p : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := EuclideanSpace.proj i₀
    have hp : ∀ v : EuclideanSpace ℝ (Fin k), p v = v i₀ := fun v => rfl
    have hp0 : p 0 = 0 := map_zero p
    have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (p ∘ b) := p.contDiff.comp hb
    have hφc : HasCompactSupport (p ∘ b) := hbc.comp_left hp0
    refine ⟨p ∘ b, hφ, hφc, (tsupport_comp_subset hp0 b).trans hbΩ, ?_⟩
    have hbi : Integrable b := hb.continuous.integrable_of_hasCompactSupport hbc
    have hφi : Integrable (p ∘ b) := hφ.continuous.integrable_of_hasCompactSupport hφc
    have hptw : ∀ w, |η w - (p ∘ b) w| ≤ ‖η w • e - b w‖ := fun w => by
      have h1 : (η w • e - b w) i₀ = η w - (p ∘ b) w := by
        simp [Function.comp, hp, he]
      rw [← h1, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le _ _
    calc ∫ w in Ω, |η w - (p ∘ b) w| ≤ ∫ w in Ω, ‖η w • e - b w‖ :=
          setIntegral_mono (hη.sub hφi.integrableOn).abs (hc.sub hbi.integrableOn).norm hptw
      _ < ε := hbε
private theorem abs_det_le :
    ∀ (n : ℕ) (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ), (∀ i j, |A i j| ≤ c) →
      |Matrix.det A| ≤ (n.factorial : ℝ) * c ^ n := by
  intro n c A hA
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin n), |Equiv.Perm.sign σ • ∏ i, A (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ i, |A (σ i) i| := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
          simp [h, Finset.abs_prod]
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), c ^ n := by
        refine Finset.sum_le_sum fun σ _ => ?_
        calc ∏ i, |A (σ i) i| ≤ ∏ _i : Fin n, c :=
              Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hA _ _)
          _ = c ^ n := by simp
    _ = (n.factorial : ℝ) * c ^ n := by
        simp [Fintype.card_perm]
private theorem tendsto_integral_mul_det : ∀ (α : Type) [MeasurableSpace α] (μ : Measure α) (n : ℕ) (C : ℝ) (A : ℕ → Fin n → Fin n → α → ℝ) (A₀ : Fin n → Fin n → α → ℝ) (h : ℕ → α → ℝ) (h₀ H : α → ℝ), (∀ m t s, AEStronglyMeasurable (A m t s) μ) → (∀ m, AEStronglyMeasurable (h m) μ) → Integrable H μ → (∀ m t s x, |A m t s x| ≤ C) → (∀ᶠ m in atTop, ∀ x, |h m x| ≤ H x) → (∀ᵐ x ∂μ, Tendsto (fun m => h m x) atTop (𝓝 (h₀ x))) → (∀ᵐ x ∂μ, ∀ t s, Tendsto (fun m => A m t s x) atTop (𝓝 (A₀ t s x))) → Tendsto (fun m => ∫ x, h m x * Matrix.det (Matrix.of fun t s => A m t s x) ∂μ) atTop (𝓝 (∫ x, h₀ x * Matrix.det (Matrix.of fun t s => A₀ t s x) ∂μ)) := by
  intro α _ μ n C A A₀ h h₀ H hAm hhm hH hAb hhb hhl hAl
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => H x * ((n.factorial : ℝ) * C ^ n)) ?_ ?_ (hH.mul_const _) ?_
  · refine Eventually.of_forall fun m => (hhm m).mul ?_
    have hdet : (fun x => Matrix.det (Matrix.of fun t s => A m t s x)) =
        fun x => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A m (σ i) i x := by
      funext x
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
      rfl
    rw [hdet]
    refine Finset.aestronglyMeasurable_fun_sum _ fun σ _ => ?_
    exact aestronglyMeasurable_const.mul
      (Finset.aestronglyMeasurable_fun_prod _ fun i _ => hAm m _ _)
  · filter_upwards [hhb] with m hm
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hm x)
      (abs_det_le n C _ fun t s => hAb m t s x)
      (abs_nonneg _) ((abs_nonneg _).trans (hm x))
  · filter_upwards [hhl, hAl] with x hx1 hx2
    refine hx1.mul ?_
    have hc : Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) := continuous_id.matrix_det
    exact (hc.tendsto _).comp (tendsto_pi_nhds.2 fun t => tendsto_pi_nhds.2 fun s => hx2 t s)
private theorem det_contDiff :
    ∀ (k n : ℕ) (m : WithTop ℕ∞) (M : Fin n → Fin n → EuclideanSpace ℝ (Fin k) → ℝ),
      (∀ t s, ContDiff ℝ m (M t s)) →
        ContDiff ℝ m (fun w => Matrix.det (Matrix.of fun t s : Fin n => M t s w)) := by
  intro k n m M hM
  simp only [Matrix.det_apply', Matrix.of_apply]
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  exact hM _ _
private theorem cofactor_leibniz : ∀ (r : ℕ) (N : Fin r → Fin (r + 1) → ℝ) (q : Fin (r + 1)), (-1 : ℝ) ^ (q : ℕ) * Matrix.det (Matrix.of fun t s : Fin r => N t (q.succAbove s)) = ∑ σ : Equiv.Perm (Fin (r + 1)), (if σ 0 = q then ((Equiv.Perm.sign σ : ℤ) : ℝ) else 0) * ∏ t : Fin r, N t (σ t.succ) := by
  intro r N q
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := Matrix.of (Matrix.vecCons (Pi.single q 1) N)
  have h1 : A.det = (-1 : ℝ) ^ (q : ℕ) *
      Matrix.det (Matrix.of fun t s : Fin r => N t (q.succAbove s)) := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single q]
    · have hsub : A.submatrix Fin.succ q.succAbove =
          Matrix.of fun t s : Fin r => N t (q.succAbove s) := by
        ext t s
        simp [A]
      rw [hsub]
      simp [A]
    · intro j _ hj
      simp [A, hj]
    · intro h
      exact absurd (Finset.mem_univ q) h
  have h2 : A.det = ∑ σ : Equiv.Perm (Fin (r + 1)),
      (if σ 0 = q then ((Equiv.Perm.sign σ : ℤ) : ℝ) else 0) * ∏ t : Fin r, N t (σ t.succ) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [Fin.prod_univ_succ]
    simp only [A, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Pi.single_apply]
    split_ifs <;> ring
  rw [← h1, h2]
private theorem fderiv_sum_prod : ∀ (k r : ℕ) (ι : Type) [Fintype ι] (a : ι → ℝ) (g : ι → Fin r → EuclideanSpace ℝ (Fin k) → ℝ) (w v : EuclideanSpace ℝ (Fin k)), (∀ i t, DifferentiableAt ℝ (g i t) w) → fderiv ℝ (fun x : EuclideanSpace ℝ (Fin k) => ∑ i, a i * ∏ t, g i t x) w v = ∑ i, a i * ∑ u, fderiv ℝ (g i u) w v * ∏ t ∈ Finset.univ.erase u, g i t w := by
  intro k r ι _ a g w v hg
  have hs : HasFDerivAt (fun x => ∑ i, a i * ∏ t, g i t x)
      (∑ i, a i • ∑ u, (∏ t ∈ Finset.univ.erase u, g i t w) • fderiv ℝ (g i u) w) w :=
    HasFDerivAt.fun_sum fun i _ =>
      (HasFDerivAt.finsetProd fun t _ => (hg i t).hasFDerivAt).const_mul (a i)
  rw [hs.fderiv]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  ring
private theorem swap_cancel : ∀ (r : ℕ) (H : Fin r → Fin (r + 1) → Fin (r + 1) → ℝ) (N : Fin r → Fin (r + 1) → ℝ), (∀ u i j, H u i j = H u j i) → ∑ σ : Equiv.Perm (Fin (r + 1)), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ u : Fin r, H u (σ 0) (σ u.succ) * ∏ t ∈ Finset.univ.erase u, N t (σ t.succ) = 0 := by
  intro r H N hH
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun u _ => ?_)
  let τ : Equiv.Perm (Fin (r + 1)) := Equiv.swap 0 u.succ
  have hτne : (0 : Fin (r + 1)) ≠ u.succ := (Fin.succ_ne_zero u).symm
  let T : Equiv.Perm (Fin (r + 1)) → ℝ := fun σ =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * (H u (σ 0) (σ u.succ) * ∏ t ∈ Finset.univ.erase u, N t (σ t.succ))
  have hT : ∀ σ : Equiv.Perm (Fin (r + 1)), T (σ * τ) = - T σ := by
    intro σ
    have h0 : (σ * τ) 0 = σ u.succ := by simp [τ, Equiv.Perm.mul_apply]
    have h1 : (σ * τ) u.succ = σ 0 := by simp [τ, Equiv.Perm.mul_apply]
    have hprod : ∏ t ∈ Finset.univ.erase u, N t ((σ * τ) t.succ) =
        ∏ t ∈ Finset.univ.erase u, N t (σ t.succ) := by
      refine Finset.prod_congr rfl (fun t ht => ?_)
      have htu : t ≠ u := Finset.ne_of_mem_erase ht
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero t)
        (fun h => htu (Fin.succ_injective _ h))]
    have hsign : ((Equiv.Perm.sign (σ * τ) : ℤ) : ℝ) = - ((Equiv.Perm.sign σ : ℤ) : ℝ) := by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hτne]
      push_cast
      ring
    simp only [T]
    rw [h0, h1, hprod, hsign, hH u (σ u.succ) (σ 0)]
    ring
  have hS : ∑ σ, T σ = - ∑ σ, T σ :=
    calc ∑ σ, T σ = ∑ σ, T (σ * τ) := (Equiv.sum_comp (Equiv.mulRight τ) T).symm
      _ = ∑ σ, - T σ := Finset.sum_congr rfl (fun σ _ => hT σ)
      _ = - ∑ σ, T σ := Finset.sum_neg_distrib _
  linarith
private theorem piola_identity :
    ∀ (k r : ℕ) (W : Fin r → EuclideanSpace ℝ (Fin k) → ℝ) (b : Fin (r + 1) → Fin k), (∀ t, ContDiff ℝ 2 (W t)) →
      ∀ w : EuclideanSpace ℝ (Fin k), ∑ q : Fin (r + 1), fderiv ℝ (fun x : EuclideanSpace ℝ (Fin k) => (-1 : ℝ) ^ (q : ℕ) *
        Matrix.det (Matrix.of fun t s : Fin r =>
          fderiv ℝ (W t) x (EuclideanSpace.single (b (q.succAbove s)) 1))) w
          (EuclideanSpace.single (b q) 1) = 0 := by
  intro k r W b hW w
  let D : Fin r → Fin (r + 1) → EuclideanSpace ℝ (Fin k) → ℝ := fun t i x =>
    fderiv ℝ (W t) x (EuclideanSpace.single (b i) 1)
  have hD : ∀ t i, DifferentiableAt ℝ (D t i) w := fun t i =>
    (((hW t).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero w).clm_apply
      (differentiableAt_const _)
  let H : Fin r → Fin (r + 1) → Fin (r + 1) → ℝ := fun u i j =>
    fderiv ℝ (D u j) w (EuclideanSpace.single (b i) 1)
  have hH : ∀ u i j, H u i j = H u j i := fun u i j => by
    have h1 : ContDiff ℝ 1 (fderiv ℝ (W u)) := (hW u).fderiv_right (by norm_num)
    have hd : DifferentiableAt ℝ (fderiv ℝ (W u)) w := (h1.differentiable (by norm_num)) w
    have hs : IsSymmSndFDerivAt ℝ (W u) w := (hW u).contDiffAt.isSymmSndFDerivAt (by simp)
    dsimp only [D, H]
    rw [fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
    simpa using hs (EuclideanSpace.single (b i) 1) (EuclideanSpace.single (b j) 1)
  have hc : ∀ q : Fin (r + 1), fderiv ℝ (fun x : EuclideanSpace ℝ (Fin k) => (-1 : ℝ) ^ (q : ℕ) *
      Matrix.det (Matrix.of fun t s : Fin r =>
        fderiv ℝ (W t) x (EuclideanSpace.single (b (q.succAbove s)) 1))) w
        (EuclideanSpace.single (b q) 1) =
      ∑ σ : Equiv.Perm (Fin (r + 1)), (if σ 0 = q then ((Equiv.Perm.sign σ : ℤ) : ℝ) else 0) *
        ∑ u : Fin r, H u q (σ u.succ) * ∏ t ∈ Finset.univ.erase u, D t (σ t.succ) w := by
    intro q
    have hcof : (fun x : EuclideanSpace ℝ (Fin k) => (-1 : ℝ) ^ (q : ℕ) *
        Matrix.det (Matrix.of fun t s : Fin r =>
          fderiv ℝ (W t) x (EuclideanSpace.single (b (q.succAbove s)) 1))) =
        fun x => ∑ σ : Equiv.Perm (Fin (r + 1)),
          (if σ 0 = q then ((Equiv.Perm.sign σ : ℤ) : ℝ) else 0) * ∏ t : Fin r, D t (σ t.succ) x :=
      funext fun x => cofactor_leibniz r (fun t i => D t i x) q
    rw [hcof]
    exact fderiv_sum_prod k r (Equiv.Perm (Fin (r + 1)))
      (fun σ => if σ 0 = q then ((Equiv.Perm.sign σ : ℤ) : ℝ) else 0)
      (fun σ t => D t (σ t.succ)) w _ fun σ t => hD t (σ t.succ)
  refine Eq.trans ?_
    (swap_cancel r H (fun t i => D t i w) hH)
  rw [Fintype.sum_congr _ _ hc, Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun σ => ?_
  rw [Finset.sum_eq_single (σ 0) (fun q _ hq => by rw [ite_eq_right (Ne.symm hq), zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
private theorem minor_ibp_smooth :
    ∀ (k r : ℕ) (V : Fin (r + 1) → EuclideanSpace ℝ (Fin k) → ℝ) (b : Fin (r + 1) → Fin k) (φ : EuclideanSpace ℝ (Fin k) → ℝ),
      (∀ t, ContDiff ℝ 2 (V t)) → ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ w, φ w * Matrix.det (Matrix.of fun t s : Fin (r + 1) =>
          fderiv ℝ (V t) w (EuclideanSpace.single (b s) 1)) ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) =
        -∑ q : Fin (r + 1), ∫ w, V 0 w * ((-1 : ℝ) ^ (q : ℕ) *
          Matrix.det (Matrix.of fun t s : Fin r =>
            fderiv ℝ (V t.succ) w (EuclideanSpace.single (b (q.succAbove s)) 1))) *
          fderiv ℝ φ w (EuclideanSpace.single (b q) 1) ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) := by
  intro k r V b φ hV hφ hφc
  obtain ⟨C, hC⟩ : ∃ C : Fin (r + 1) → EuclideanSpace ℝ (Fin k) → ℝ, ∀ q w, C q w = (-1 : ℝ) ^ (q : ℕ) *
      Matrix.det (Matrix.of fun t s : Fin r =>
        fderiv ℝ (V t.succ) w (EuclideanSpace.single (b (q.succAbove s)) 1)) :=
    ⟨_, fun _ _ => rfl⟩
  have hCf : ∀ q, C q = fun w => (-1 : ℝ) ^ (q : ℕ) *
      Matrix.det (Matrix.of fun t s : Fin r =>
        fderiv ℝ (V t.succ) w (EuclideanSpace.single (b (q.succAbove s)) 1)) :=
    fun q => funext (hC q)
  have hLap : ∀ w, Matrix.det (Matrix.of fun t s : Fin (r + 1) =>
      fderiv ℝ (V t) w (EuclideanSpace.single (b s) 1)) =
      ∑ q, fderiv ℝ (V 0) w (EuclideanSpace.single (b q) 1) * C q w := by
    intro w
    rw [Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hC q w, Matrix.of_apply]
    have hsub : (Matrix.of fun t s : Fin (r + 1) =>
        fderiv ℝ (V t) w (EuclideanSpace.single (b s) 1)).submatrix Fin.succ q.succAbove =
        Matrix.of fun t s : Fin r =>
          fderiv ℝ (V t.succ) w (EuclideanSpace.single (b (q.succAbove s)) 1) := rfl
    rw [hsub]
    ring
  have hDV : ∀ t i, ContDiff ℝ 1 fun w => fderiv ℝ (V t) w (EuclideanSpace.single i 1) :=
    fun t i => ((hV t).fderiv_right (m := 1) one_add_one_eq_two.le).clm_apply contDiff_const
  have hV0 : ContDiff ℝ 1 (V 0) := (hV 0).of_le one_le_two
  have hCd : ∀ q, ContDiff ℝ 1 (C q) := by
    intro q
    rw [hCf q]
    exact contDiff_const.mul (det_contDiff k r 1
      (fun t s w => fderiv ℝ (V t.succ) w (EuclideanSpace.single (b (q.succAbove s)) 1))
      fun t s => hDV t.succ _)
  have hφ0 : ∀ w, w ∉ tsupport φ → φ w = 0 := fun w hw => image_eq_zero_of_notMem_tsupport hw
  have hdφ0 : ∀ w, w ∉ tsupport φ → fderiv ℝ φ w = 0 :=
    fun w hw => fderiv_of_notMem_tsupport ℝ hw
  have hcs : ∀ g : EuclideanSpace ℝ (Fin k) → ℝ, (∀ w, w ∉ tsupport φ → g w = 0) → HasCompactSupport g := by
    intro g hg0
    refine hφc.mono' fun w hw => ?_
    by_contra hw'
    exact (Function.mem_support.mp hw) (hg0 w hw')
  have hint : ∀ g : EuclideanSpace ℝ (Fin k) → ℝ, Continuous g → (∀ w, w ∉ tsupport φ → g w = 0) →
      Integrable g (volume : Measure (EuclideanSpace ℝ (Fin k))) :=
    fun g hg hg0 => hg.integrable_of_hasCompactSupport (hcs g hg0)
  have hcDφ : ∀ i, Continuous fun w => fderiv ℝ φ w (EuclideanSpace.single i 1) :=
    fun i => (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcDC : ∀ q i, Continuous fun w => fderiv ℝ (C q) w (EuclideanSpace.single i 1) :=
    fun q i => ((hCd q).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hT1 : ∀ q, Integrable (fun w => fderiv ℝ (V 0) w (EuclideanSpace.single (b q) 1) *
      φ w * C q w) (volume : Measure (EuclideanSpace ℝ (Fin k))) := fun q =>
    hint _ (((hDV 0 _).continuous.mul hφ.continuous).mul (hCd q).continuous)
      fun w hw => by rw [hφ0 w hw, mul_zero, zero_mul]
  have hT2 : ∀ q, Integrable (fun w => V 0 w * fderiv ℝ φ w (EuclideanSpace.single (b q) 1) *
      C q w) (volume : Measure (EuclideanSpace ℝ (Fin k))) := fun q =>
    hint _ ((hV0.continuous.mul (hcDφ _)).mul (hCd q).continuous)
      fun w hw => by rw [hdφ0 w hw, zero_apply, mul_zero, zero_mul]
  have hT3 : ∀ q, Integrable (fun w => V 0 w * φ w *
      fderiv ℝ (C q) w (EuclideanSpace.single (b q) 1)) (volume : Measure (EuclideanSpace ℝ (Fin k))) := fun q =>
    hint _ ((hV0.continuous.mul hφ.continuous).mul (hcDC q _))
      fun w hw => by rw [hφ0 w hw, mul_zero, zero_mul]
  have hq : ∀ q, ∫ w, fderiv ℝ (V 0) w (EuclideanSpace.single (b q) 1) * φ w * C q w =
      -(∫ w, V 0 w * fderiv ℝ φ w (EuclideanSpace.single (b q) 1) * C q w) -
        ∫ w, V 0 w * φ w * fderiv ℝ (C q) w (EuclideanSpace.single (b q) 1) := by
    intro q
    have hψ : ContDiff ℝ 1 (fun w => φ w * C q w) := hφ.mul (hCd q)
    have hψc : HasCompactSupport (fun w => φ w * C q w) := hφc.mul_right
    have hibp := LocallyLipschitzOn.integral_fderiv_mul_eq_neg_mul_fderiv (μ := volume) (Ω := univ)
      (f := V 0) (φ := fun w => φ w * C q w) hV0.locallyLipschitz.locallyLipschitzOn
      isOpen_univ hψ hψc (by simp) (EuclideanSpace.single (b q) 1)
    have hprodφ : ∀ w, fderiv ℝ (fun y => φ y * C q y) w (EuclideanSpace.single (b q) 1) =
        fderiv ℝ φ w (EuclideanSpace.single (b q) 1) * C q w +
          φ w * fderiv ℝ (C q) w (EuclideanSpace.single (b q) 1) := by
      intro w
      have hd : HasFDerivAt (fun y => φ y * C q y)
          (φ w • fderiv ℝ (C q) w + C q w • fderiv ℝ φ w) w :=
        (hφ.differentiable one_ne_zero w).hasFDerivAt.mul
          ((hCd q).differentiable one_ne_zero w).hasFDerivAt
      rw [hd.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    simp only [hprodφ] at hibp
    have hT2' : Integrable (fun w => V 0 w *
        (fderiv ℝ φ w (EuclideanSpace.single (b q) 1) * C q w))
        (volume : Measure (EuclideanSpace ℝ (Fin k))) := by
      simpa only [mul_assoc] using hT2 q
    have hT3' : Integrable (fun w => V 0 w *
        (φ w * fderiv ℝ (C q) w (EuclideanSpace.single (b q) 1)))
        (volume : Measure (EuclideanSpace ℝ (Fin k))) := by
      simpa only [mul_assoc] using hT3 q
    simp only [mul_add, integral_add hT2' hT3'] at hibp
    simpa only [mul_assoc, neg_add, sub_eq_add_neg] using hibp
  have hdivC : ∀ w, ∑ q, fderiv ℝ (C q) w (EuclideanSpace.single (b q) 1) = 0 := by
    intro w
    simp only [hCf]
    exact piola_identity k r (fun t => V t.succ) b
      (fun t => hV t.succ) w
  calc ∫ w, φ w * Matrix.det (Matrix.of fun t s : Fin (r + 1) =>
          fderiv ℝ (V t) w (EuclideanSpace.single (b s) 1)) ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))
      = ∫ w, ∑ q, fderiv ℝ (V 0) w (EuclideanSpace.single (b q) 1) * φ w * C q w := by
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        simp only [hLap w, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
    _ = ∑ q, ∫ w, fderiv ℝ (V 0) w (EuclideanSpace.single (b q) 1) * φ w * C q w :=
        integral_finsetSum _ fun q _ => hT1 q
    _ = ∑ q, (-(∫ w, V 0 w * fderiv ℝ φ w (EuclideanSpace.single (b q) 1) * C q w) -
          ∫ w, V 0 w * φ w * fderiv ℝ (C q) w (EuclideanSpace.single (b q) 1)) :=
        Finset.sum_congr rfl fun q _ => hq q
    _ = -(∑ q, ∫ w, V 0 w * fderiv ℝ φ w (EuclideanSpace.single (b q) 1) * C q w) -
          ∫ w, ∑ q, V 0 w * φ w * fderiv ℝ (C q) w (EuclideanSpace.single (b q) 1) := by
        rw [integral_finsetSum _ fun q _ => hT3 q, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    _ = -∑ q, ∫ w, V 0 w * fderiv ℝ φ w (EuclideanSpace.single (b q) 1) * C q w := by
        simp only [← Finset.mul_sum, hdivC, mul_zero, integral_zero, sub_zero]
    _ = -∑ q : Fin (r + 1), ∫ w, V 0 w * ((-1 : ℝ) ^ (q : ℕ) *
          Matrix.det (Matrix.of fun t s : Fin r =>
            fderiv ℝ (V t.succ) w (EuclideanSpace.single (b (q.succAbove s)) 1))) *
          fderiv ℝ φ w (EuclideanSpace.single (b q) 1) ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) := by
        congr 1
        refine Finset.sum_congr rfl fun q _ => integral_congr_ae (ae_of_all _ fun w => ?_)
        simp only [hC q w]
        ring
private theorem minor_ibp_lipschitz : ∀ (k Q r : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin k))) (C : ℝ≥0) (a : Fin (r + 1) → Fin Q) (b : Fin (r + 1) → Fin k) (v : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin Q)) (φ : EuclideanSpace ℝ (Fin k) → ℝ), IsOpen Ω → LipschitzOnWith C v Ω → ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω → ∫ w in Ω, φ w * Matrix.det (Matrix.of fun t s : Fin (r + 1) => EuclideanSpace.proj (a t) (fderiv ℝ v w (EuclideanSpace.single (b s) 1))) ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) = -∑ q : Fin (r + 1), ∫ w in Ω, EuclideanSpace.proj (a 0) (v w) * ((-1 : ℝ) ^ (q : ℕ) * Matrix.det (Matrix.of fun t s : Fin r => EuclideanSpace.proj (a t.succ) (fderiv ℝ v w (EuclideanSpace.single (b (q.succAbove s)) 1)))) * fderiv ℝ φ w (EuclideanSpace.single (b q) 1) ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) := by
  intro k Q r Ω C a b v φ hΩ hv hφ hφc hφΩ
  have hvc : ∀ c : Fin Q, LipschitzOnWith C (fun w => EuclideanSpace.proj c (v w)) Ω := by
    intro c
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    calc dist (EuclideanSpace.proj c (v x)) (EuclideanSpace.proj c (v y))
          = ‖(v x - v y) c‖ := by simp [dist_eq_norm]
      _ ≤ ‖v x - v y‖ := PiLp.norm_apply_le _ _
      _ = dist (v x) (v y) := (dist_eq_norm _ _).symm
      _ ≤ C * dist x y := hv.dist_le_mul x hx y hy
  choose vt hvtl hvteq using fun c => (hvc c).extend_real
  choose G hGs hGl hGu hGerr hGd hGint using fun c =>
    LipschitzWith.exists_contDiff_lipschitz_tendstoUniformly_fderiv (μ := volume) (hvtl c)
  have hS : ∀ m : ℕ, ∫ w, φ w * Matrix.det (Matrix.of fun t s : Fin (r + 1) =>
        fderiv ℝ (G (a t) m) w (EuclideanSpace.single (b s) 1)) =
      -∑ q : Fin (r + 1), ∫ w, G (a 0) m w * ((-1 : ℝ) ^ (q : ℕ) *
        Matrix.det (Matrix.of fun t s : Fin r =>
          fderiv ℝ (G (a t.succ) m) w (EuclideanSpace.single (b (q.succAbove s)) 1))) *
        fderiv ℝ φ w (EuclideanSpace.single (b q) 1) := fun m =>
    minor_ibp_smooth k r (fun t => G (a t) m) b φ
      (fun t => (hGs (a t) m).of_le (WithTop.coe_le_coe.2 le_top)) hφ hφc
  have hent : ∀ g : EuclideanSpace ℝ (Fin k) → ℝ, LipschitzWith C g → ∀ (i : Fin k) (w : EuclideanSpace ℝ (Fin k)),
      |fderiv ℝ g w (EuclideanSpace.single i 1)| ≤ C := by
    intro g hg i w
    calc |fderiv ℝ g w (EuclideanSpace.single i 1)|
        ≤ ‖fderiv ℝ g w‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
          (fderiv ℝ g w).le_opNorm _
      _ ≤ C := by simpa using norm_fderiv_le_of_lipschitz ℝ hg (x₀ := w)
  have hconv : ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin k))), ∀ (c : Fin Q) (i : Fin k),
      Tendsto (fun m => fderiv ℝ (G c m) w (EuclideanSpace.single i 1)) atTop
        (𝓝 (fderiv ℝ (vt c) w (EuclideanSpace.single i 1))) := by
    filter_upwards [ae_all_iff.2 hGd] with w hw c i
    exact ((continuous_id.clm_apply continuous_const).tendsto _).comp (hw c)
  have hφcont : Continuous φ := hφ.continuous
  have hL := tendsto_integral_mul_det (EuclideanSpace ℝ (Fin k)) volume (r + 1)
    C (fun m t s w => fderiv ℝ (G (a t) m) w (EuclideanSpace.single (b s) 1))
    (fun t s w => fderiv ℝ (vt (a t)) w (EuclideanSpace.single (b s) 1)) (fun _ => φ) φ
    (fun w => |φ w|) (fun m t s => (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable)
    (fun _ => hφcont.aestronglyMeasurable) (hφcont.integrable_of_hasCompactSupport hφc).abs
    (fun m t s w => hent _ (hGl _ m) _ w) (Eventually.of_forall fun _ _ => le_rfl)
    (ae_of_all _ fun _ => tendsto_const_nhds) (hconv.mono fun w hw t s => hw _ _)
  have hR : ∀ q : Fin (r + 1), Tendsto (fun m => ∫ w, G (a 0) m w * ((-1 : ℝ) ^ (q : ℕ) *
        Matrix.det (Matrix.of fun t s : Fin r =>
          fderiv ℝ (G (a t.succ) m) w (EuclideanSpace.single (b (q.succAbove s)) 1))) *
        fderiv ℝ φ w (EuclideanSpace.single (b q) 1)) atTop
      (𝓝 (∫ w, vt (a 0) w * ((-1 : ℝ) ^ (q : ℕ) *
        Matrix.det (Matrix.of fun t s : Fin r =>
          fderiv ℝ (vt (a t.succ)) w (EuclideanSpace.single (b (q.succAbove s)) 1))) *
        fderiv ℝ φ w (EuclideanSpace.single (b q) 1))) := by
    intro q
    have hdφ : Continuous fun w => fderiv ℝ φ w (EuclideanSpace.single (b q) 1) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdφs : HasCompactSupport fun w => fderiv ℝ φ w (EuclideanSpace.single (b q) 1) :=
      hφc.fderiv_apply ℝ _
    have hH : Integrable (fun w => (|vt (a 0) w| + 1) *
        |fderiv ℝ φ w (EuclideanSpace.single (b q) 1)|) (volume : Measure (EuclideanSpace ℝ (Fin k))) :=
      (((hvtl (a 0)).continuous.abs.add continuous_const).mul
        hdφ.abs).integrable_of_hasCompactSupport hdφs.abs.mul_left
    have hbd : ∀ᶠ m in atTop, ∀ w, |(-1 : ℝ) ^ (q : ℕ) * G (a 0) m w *
        fderiv ℝ φ w (EuclideanSpace.single (b q) 1)| ≤
        (|vt (a 0) w| + 1) * |fderiv ℝ φ w (EuclideanSpace.single (b q) 1)| := by
      filter_upwards [Metric.tendstoUniformly_iff.1 (hGu (a 0)) 1 one_pos] with m hm w
      have hd := hm w
      rw [Real.dist_eq, abs_sub_comm] at hd
      have h1 : |G (a 0) m w| ≤ |vt (a 0) w| + 1 := by
        linarith [abs_sub_abs_le_abs_sub (G (a 0) m w) (vt (a 0) w)]
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have key := tendsto_integral_mul_det (EuclideanSpace ℝ (Fin k)) volume r C
      (fun m t s w => fderiv ℝ (G (a t.succ) m) w (EuclideanSpace.single (b (q.succAbove s)) 1))
      (fun t s w => fderiv ℝ (vt (a t.succ)) w (EuclideanSpace.single (b (q.succAbove s)) 1))
      (fun m w => (-1 : ℝ) ^ (q : ℕ) * G (a 0) m w *
        fderiv ℝ φ w (EuclideanSpace.single (b q) 1))
      (fun w => (-1 : ℝ) ^ (q : ℕ) * vt (a 0) w * fderiv ℝ φ w (EuclideanSpace.single (b q) 1))
      _ (fun m t s => (measurable_fderiv_apply_const ℝ _ _).aestronglyMeasurable)
      (fun m => ((continuous_const.mul (hGs (a 0) m).continuous).mul hdφ).aestronglyMeasurable)
      hH (fun m t s w => hent _ (hGl _ m) _ w) hbd
      (ae_of_all _ fun w => (tendsto_const_nhds.mul ((hGu (a 0)).tendsto_at w)).mul
        tendsto_const_nhds)
      (hconv.mono fun w hw t s => hw _ _)
    convert key using 2 with m <;>
      exact integral_congr_ae (Eventually.of_forall fun w => by beta_reduce; ring)
  have hlim := tendsto_nhds_unique hL
    (((tendsto_finsetSum _ fun q _ => hR q).neg).congr fun m => (hS m).symm)
  have hae : ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin k))), w ∈ Ω → ∀ (c : Fin Q) (x : EuclideanSpace ℝ (Fin k)),
      fderiv ℝ (vt c) w x = EuclideanSpace.proj c (fderiv ℝ v w x) := by
    filter_upwards [ae_all_iff.2 fun c : Fin Q => hv.ae_differentiableWithinAt_of_mem (μ := volume)] with w hw hwΩ c x
    have hd : DifferentiableAt ℝ v w := (hw c hwΩ).differentiableAt (hΩ.mem_nhds hwΩ)
    have heq : vt c =ᶠ[𝓝 w] (fun w => EuclideanSpace.proj c (v w)) :=
      eventuallyEq_of_mem (hΩ.mem_nhds hwΩ) (hvteq c).symm
    have hcomp : HasFDerivAt (fun w => EuclideanSpace.proj c (v w))
        ((EuclideanSpace.proj c).comp (fderiv ℝ v w)) w :=
      (EuclideanSpace.proj c : EuclideanSpace ℝ (Fin Q) →L[ℝ] ℝ).hasFDerivAt.comp w hd.hasFDerivAt
    rw [heq.fderiv_eq, hcomp.fderiv]
    rfl
  have hφ0 : ∀ w, w ∉ Ω → φ w = 0 := fun w hw =>
    image_eq_zero_of_notMem_tsupport fun h => hw (hφΩ h)
  have hdφ0 : ∀ w, w ∉ Ω → fderiv ℝ φ w = 0 := fun w hw =>
    fderiv_of_notMem_tsupport ℝ fun h => hw (hφΩ h)
  have hΩint : ∀ F F' : EuclideanSpace ℝ (Fin k) → ℝ, (∀ w, w ∉ Ω → F' w = 0) →
      (∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin k))), w ∈ Ω → F w = F' w) → ∫ w in Ω, F w = ∫ w, F' w :=
    fun F F' h0 hFF' => (setIntegral_congr_ae hΩ.measurableSet hFF').trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero h0)
  refine (hΩint _ _ (fun w hw => ?_) ?_).trans (hlim.trans ?_)
  · simp [hφ0 w hw]
  · filter_upwards [hae] with w hw hwΩ
    simp only [hw hwΩ]
  · congr 1
    refine Finset.sum_congr rfl fun q _ => (hΩint _ _ (fun w hw => ?_) ?_).symm
    · simp [hdφ0 w hw]
    · filter_upwards [hae] with w hw hwΩ
      have h0 : vt (a 0) w = EuclideanSpace.proj (a 0) (v w) := (hvteq (a 0) hwΩ).symm
      simp only [hw hwΩ, h0]
private theorem test_density : ∀ (k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin k))) (B : ℝ) (f : ℕ → EuclideanSpace ℝ (Fin k) → ℝ) (f₀ : EuclideanSpace ℝ (Fin k) → ℝ), IsOpen Ω → (∀ j, AEStronglyMeasurable (f j) ((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict Ω)) → AEStronglyMeasurable f₀ ((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict Ω) → (∀ j, ∀ w ∈ Ω, |f j w| ≤ B) → (∀ w ∈ Ω, |f₀ w| ≤ B) → (∀ φ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω → Tendsto (fun j => ∫ w in Ω, φ w * f j w ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))) atTop (𝓝 (∫ w in Ω, φ w * f₀ w ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))))) → ∀ η : EuclideanSpace ℝ (Fin k) → ℝ, IntegrableOn η Ω (volume : Measure (EuclideanSpace ℝ (Fin k))) → Tendsto (fun j => ∫ w in Ω, η w * f j w ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))) atTop (𝓝 (∫ w in Ω, η w * f₀ w ∂(volume : Measure (EuclideanSpace ℝ (Fin k))))) := by
  intro k Ω B f f₀ hΩ hfm hf₀m hfB hf₀B hφ η hη
  have hint : ∀ ζ g : EuclideanSpace ℝ (Fin k) → ℝ, IntegrableOn ζ Ω (volume : Measure (EuclideanSpace ℝ (Fin k))) →
      AEStronglyMeasurable g ((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict Ω) → (∀ w ∈ Ω, |g w| ≤ B) →
      IntegrableOn (fun w => ζ w * g w) Ω (volume : Measure (EuclideanSpace ℝ (Fin k))) := fun ζ g hζ hg hgB =>
    Integrable.mul_bdd hζ hg (ae_restrict_of_forall_mem hΩ.measurableSet fun w hw =>
      (hgB w hw).trans (le_abs_self B))
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨ε, hε0, hBε⟩ : ∃ ε : ℝ, 0 < ε ∧ |B| * ε ≤ δ / 4 := by
    refine ⟨δ / (4 * (|B| + 1)), by positivity, ?_⟩
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [abs_nonneg B]
  obtain ⟨φ, hφs, hφc, hφΩ, hηφ⟩ :=
    scalar_smooth_dense k Ω η hΩ hη ε hε0
  have hφi : IntegrableOn φ Ω (volume : Measure (EuclideanSpace ℝ (Fin k))) :=
    (hφs.continuous.integrable_of_hasCompactSupport hφc).integrableOn
  have happrox : ∀ g : EuclideanSpace ℝ (Fin k) → ℝ,
      AEStronglyMeasurable g ((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict Ω) → (∀ w ∈ Ω, |g w| ≤ B) →
      dist (∫ w in Ω, η w * g w ∂(volume : Measure (EuclideanSpace ℝ (Fin k))))
        (∫ w in Ω, φ w * g w ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))) ≤ |B| * ε := by
    intro g hg hgB
    rw [dist_eq_norm, ← integral_sub (hint η g hη hg hgB) (hint φ g hφi hg hgB)]
    calc ‖∫ w in Ω, η w * g w - φ w * g w ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))‖
        ≤ ∫ w in Ω, |B| * |η w - φ w| ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) := by
          refine norm_integral_le_of_norm_le ((hη.sub hφi).abs.const_mul |B|)
            (ae_restrict_of_forall_mem hΩ.measurableSet fun w hw => ?_)
          rw [← sub_mul, Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right ((hgB w hw).trans (le_abs_self B)) (abs_nonneg _)
      _ = |B| * ∫ w in Ω, |η w - φ w| ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) := integral_const_mul _ _
      _ ≤ |B| * ε := mul_le_mul_of_nonneg_left hηφ.le (abs_nonneg B)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
    (hφ φ (hφs.of_le (WithTop.coe_le_coe.2 le_top)) hφc hφΩ) (δ / 2) (half_pos hδ)
  refine ⟨N, fun j hj => ?_⟩
  have h₁ := happrox (f j) (hfm j) (hfB j)
  have h₂ := hN j hj
  have h₃ := happrox f₀ hf₀m hf₀B
  rw [dist_comm] at h₃
  linarith [dist_triangle4 (∫ w in Ω, η w * f j w ∂(volume : Measure (EuclideanSpace ℝ (Fin k))))
    (∫ w in Ω, φ w * f j w ∂(volume : Measure (EuclideanSpace ℝ (Fin k))))
    (∫ w in Ω, φ w * f₀ w ∂(volume : Measure (EuclideanSpace ℝ (Fin k))))
    (∫ w in Ω, η w * f₀ w ∂(volume : Measure (EuclideanSpace ℝ (Fin k))))]
private theorem minor_weak_star :
    ∀ (k Q : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin k))) (C : ℝ≥0) (v : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin Q)) (v₀ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin Q)),
      IsOpen Ω → (∀ j, LipschitzOnWith C (v j) Ω) → LipschitzOnWith C v₀ Ω →
      TendstoUniformlyOn v v₀ atTop Ω → ∀ (r : ℕ) (a : Fin r → Fin Q) (b : Fin r → Fin k)
      (η : EuclideanSpace ℝ (Fin k) → ℝ), IntegrableOn η Ω (volume : Measure (EuclideanSpace ℝ (Fin k))) →
      Tendsto (fun j => ∫ w in Ω, η w * Matrix.det (Matrix.of fun t s : Fin r =>
          EuclideanSpace.proj (a t) (fderiv ℝ (v j) w (EuclideanSpace.single (b s) 1)))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))) atTop
        (𝓝 (∫ w in Ω, η w * Matrix.det (Matrix.of fun t s : Fin r =>
          EuclideanSpace.proj (a t) (fderiv ℝ v₀ w (EuclideanSpace.single (b s) 1)))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin k))))) := by
  intro k Q Ω C v v₀ hΩ hv hv₀ hconv r
  have abs_det_le : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ),
      (∀ t s, |A t s| ≤ c) → |A.det| ≤ (Nat.factorial n : ℝ) * c ^ n := by
    intro n A c hA
    rw [Matrix.det_apply]
    calc |∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, A (σ i) i|
        ≤ ∑ σ : Equiv.Perm (Fin n), |Equiv.Perm.sign σ • ∏ i, A (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin n), c ^ n := by
          gcongr with σ
          have hσ : |Equiv.Perm.sign σ • ∏ i, A (σ i) i| = |∏ i, A (σ i) i| := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hσ, Finset.abs_prod]
          calc ∏ i, |A (σ i) i| ≤ ∏ _i : Fin n, c := by
                gcongr with i
                exact hA _ _
            _ = c ^ n := by simp
      _ = (Nat.factorial n : ℝ) * c ^ n := by simp [Fintype.card_perm]
  have minor_facts : ∀ {n : ℕ} (a : Fin n → Fin Q) (b : Fin n → Fin k) (u : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin Q)),
      LipschitzOnWith C u Ω →
      (∀ w ∈ Ω, |Matrix.det (Matrix.of fun t s : Fin n => EuclideanSpace.proj (a t)
          (fderiv ℝ u w (EuclideanSpace.single (b s) 1)))| ≤ (Nat.factorial n : ℝ) * (C : ℝ) ^ n) ∧
      Measurable (fun w => Matrix.det (Matrix.of fun t s : Fin n => EuclideanSpace.proj (a t)
          (fderiv ℝ u w (EuclideanSpace.single (b s) 1)))) := by
    intro n a b u hu
    constructor
    · intro w hw
      refine abs_det_le _ C fun t s => ?_
      have hDu : ‖fderiv ℝ u w‖ ≤ C := norm_fderiv_le_of_lipschitzOn ℝ (hΩ.mem_nhds hw) hu
      calc |EuclideanSpace.proj (a t) (fderiv ℝ u w (EuclideanSpace.single (b s) 1))|
          = ‖fderiv ℝ u w (EuclideanSpace.single (b s) 1) (a t)‖ := by simp [Real.norm_eq_abs]
        _ ≤ ‖fderiv ℝ u w (EuclideanSpace.single (b s) 1)‖ := PiLp.norm_apply_le _ _
        _ ≤ ‖fderiv ℝ u w‖ * ‖EuclideanSpace.single (b s) (1 : ℝ)‖ :=
          (fderiv ℝ u w).le_opNorm _
        _ ≤ C := by simpa using hDu
    · have hdet : Continuous fun A : Fin n → Fin n → ℝ => (Matrix.of A).det :=
        Continuous.matrix_det continuous_id
      have hent : ∀ t s : Fin n, Measurable fun w =>
          EuclideanSpace.proj (a t) (fderiv ℝ u w (EuclideanSpace.single (b s) 1)) := fun t s =>
        (EuclideanSpace.proj (a t)).continuous.measurable.comp
          (measurable_fderiv_apply_const ℝ u _)
      exact hdet.measurable.comp
        (measurable_pi_iff.2 fun t => measurable_pi_iff.2 fun s => hent t s)
  induction r with
  | zero =>
    intro a b η hη
    simp only [Matrix.det_isEmpty, mul_one]
    exact tendsto_const_nhds
  | succ r ih =>
    intro a b η hη
    let M : (EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin Q)) → EuclideanSpace ℝ (Fin k) → ℝ := fun u w =>
      Matrix.det (Matrix.of fun t s : Fin (r + 1) =>
        EuclideanSpace.proj (a t) (fderiv ℝ u w (EuclideanSpace.single (b s) 1)))
    refine test_density k Ω
      ((Nat.factorial (r + 1) : ℝ) * (C : ℝ) ^ (r + 1)) (fun j => M (v j)) (M v₀) hΩ
      (fun j => (minor_facts a b (v j) (hv j)).2.aestronglyMeasurable)
      (minor_facts a b v₀ hv₀).2.aestronglyMeasurable
      (fun j => (minor_facts a b (v j) (hv j)).1) (minor_facts a b v₀ hv₀).1 ?_ η hη
    intro φ hφ hφc hφΩ
    let M' : Fin (r + 1) → (EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin Q)) → EuclideanSpace ℝ (Fin k) → ℝ := fun q u w =>
      Matrix.det (Matrix.of fun t s : Fin r => EuclideanSpace.proj (a t.succ)
        (fderiv ℝ u w (EuclideanSpace.single (b (q.succAbove s)) 1)))
    let dφ : Fin (r + 1) → EuclideanSpace ℝ (Fin k) → ℝ := fun q w => fderiv ℝ φ w (EuclideanSpace.single (b q) 1)
    let p : (EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin Q)) → EuclideanSpace ℝ (Fin k) → ℝ := fun u w => EuclideanSpace.proj (a 0) (u w)
    have hDu : ∀ u, LipschitzOnWith C u Ω →
        ∫ w in Ω, φ w * M u w ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) =
          -∑ q : Fin (r + 1), ∫ w in Ω, p u w * ((-1 : ℝ) ^ (q : ℕ) * M' q u w) * dφ q w
            ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) := fun u hu =>
      minor_ibp_lipschitz k Q r Ω C a b u φ hΩ hu hφ hφc hφΩ
    have hfun : (fun j => ∫ w in Ω, φ w * M (v j) w ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))) = fun j =>
        -∑ q : Fin (r + 1), ∫ w in Ω, p (v j) w * ((-1 : ℝ) ^ (q : ℕ) * M' q (v j) w) * dφ q w
          ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) := funext fun j => hDu _ (hv j)
    rw [hfun, hDu v₀ hv₀]
    refine (tendsto_finsetSum _ fun q _ => ?_).neg
    set K := tsupport φ with hK
    have hKc : IsCompact K := hφc
    have hdφc : Continuous (dφ q) :=
      (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdφ0 : ∀ w, w ∉ K → dφ q w = 0 := by
      intro w hw
      have : fderiv ℝ φ w = 0 := by
        by_contra h
        exact hw (support_fderiv_subset ℝ (Function.mem_support.2 h))
      simp [dφ, this]
    have hdφsupp : HasCompactSupport (dφ q) :=
      HasCompactSupport.of_support_subset_isCompact hKc fun w hw => by
        by_contra h; exact hw (hdφ0 w h)
    have hdφint : Integrable (dφ q) (volume : Measure (EuclideanSpace ℝ (Fin k))) :=
      hdφc.integrable_of_hasCompactSupport hdφsupp
    have hpbd : ∀ u, LipschitzOnWith C u Ω → ∃ P : ℝ, 0 ≤ P ∧ ∀ w ∈ K, |p u w| ≤ P := by
      intro u hu
      obtain ⟨P, hP⟩ := hKc.exists_bound_of_continuousOn
        (((EuclideanSpace.proj (a 0)).continuous.comp_continuousOn hu.continuousOn).mono hφΩ)
      refine ⟨max P 0, le_max_right _ _, fun w hw => le_trans ?_ (le_max_left _ _)⟩
      have := hP w hw
      simp only [Function.comp_apply, Real.norm_eq_abs] at this
      exact this
    have hpm : ∀ u, LipschitzOnWith C u Ω →
        AEStronglyMeasurable (p u) ((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict Ω) := fun u hu =>
      ((EuclideanSpace.proj (a 0)).continuous.comp_continuousOn
        hu.continuousOn).aestronglyMeasurable hΩ.measurableSet
    have hM'b : ∀ u, LipschitzOnWith C u Ω →
        ∀ w ∈ Ω, |M' q u w| ≤ (Nat.factorial r : ℝ) * (C : ℝ) ^ r :=
      fun u hu => (minor_facts (fun t => a t.succ) (fun s => b (q.succAbove s)) u hu).1
    have hM'm : ∀ u, LipschitzOnWith C u Ω → Measurable (M' q u) :=
      fun u hu => (minor_facts (fun t => a t.succ) (fun s => b (q.succAbove s)) u hu).2
    set B' : ℝ := (Nat.factorial r : ℝ) * (C : ℝ) ^ r with hB'
    have hB'0 : 0 ≤ B' := by positivity
    have hint : ∀ (F : EuclideanSpace ℝ (Fin k) → ℝ) (c : ℝ),
        AEStronglyMeasurable F ((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict Ω) →
        (∀ w ∈ Ω, |F w| ≤ c * |dφ q w|) → IntegrableOn F Ω (volume : Measure (EuclideanSpace ℝ (Fin k))) := by
      intro F c hFm hFb
      refine Integrable.mono' ((hdφint.abs.const_mul c).integrableOn) hFm ?_
      exact (ae_restrict_iff' hΩ.measurableSet).2 (ae_of_all _ fun w hw => by
        simpa [Real.norm_eq_abs] using hFb w hw)
    let ηq : EuclideanSpace ℝ (Fin k) → ℝ := fun w => p v₀ w * dφ q w
    obtain ⟨P0, hP00, hP0⟩ := hpbd v₀ hv₀
    have hηq : IntegrableOn ηq Ω (volume : Measure (EuclideanSpace ℝ (Fin k))) := by
      refine hint ηq P0 ((hpm v₀ hv₀).mul hdφc.aestronglyMeasurable.restrict) fun w hw => ?_
      by_cases hwK : w ∈ K
      · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hP0 w hwK) (abs_nonneg _)
      · simp [ηq, hdφ0 w hwK]
    have hI1 : ∀ j, IntegrableOn (fun w => (p (v j) w - p v₀ w) *
        ((-1 : ℝ) ^ (q : ℕ) * M' q (v j) w) * dφ q w) Ω (volume : Measure (EuclideanSpace ℝ (Fin k))) := by
      intro j
      obtain ⟨Pj, hPj0, hPj⟩ := hpbd (v j) (hv j)
      refine hint _ ((Pj + P0) * B') ((((hpm _ (hv j)).sub (hpm _ hv₀)).mul
        ((hM'm _ (hv j)).aestronglyMeasurable.const_mul _)).mul
          hdφc.aestronglyMeasurable.restrict) ?_
      intro w hw
      by_cases hwK : w ∈ K
      · rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        gcongr
        · exact (abs_sub _ _).trans (add_le_add (hPj w hwK) (hP0 w hwK))
        · exact hM'b _ (hv j) w hw
      · simp [hdφ0 w hwK]
    have hI2 : ∀ u, LipschitzOnWith C u Ω →
        IntegrableOn (fun w => ηq w * M' q u w) Ω (volume : Measure (EuclideanSpace ℝ (Fin k))) := by
      intro u hu
      refine hint _ (P0 * B') ((hpm v₀ hv₀).mul hdφc.aestronglyMeasurable.restrict
        |>.mul (hM'm _ hu).aestronglyMeasurable) ?_
      intro w hw
      by_cases hwK : w ∈ K
      · simp only [ηq, abs_mul]
        calc |p v₀ w| * |dφ q w| * |M' q u w| ≤ P0 * |dφ q w| * B' := by
              gcongr
              · exact hP0 w hwK
              · exact hM'b _ hu w hw
          _ = P0 * B' * |dφ q w| := by ring
      · simp [ηq, hdφ0 w hwK]
    have hsplit : ∀ j, ∫ w in Ω, p (v j) w * ((-1 : ℝ) ^ (q : ℕ) * M' q (v j) w) * dφ q w
        ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) =
        (∫ w in Ω, (p (v j) w - p v₀ w) * ((-1 : ℝ) ^ (q : ℕ) * M' q (v j) w) * dφ q w
          ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))) +
          (-1 : ℝ) ^ (q : ℕ) * ∫ w in Ω, ηq w * M' q (v j) w ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) := by
      intro j
      rw [← integral_const_mul, ← integral_add (hI1 j) ((hI2 _ (hv j)).const_mul _)]
      congr 1; funext w; simp only [ηq]; ring
    have hlim : ∫ w in Ω, p v₀ w * ((-1 : ℝ) ^ (q : ℕ) * M' q v₀ w) * dφ q w
        ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) =
        0 + (-1 : ℝ) ^ (q : ℕ) * ∫ w in Ω, ηq w * M' q v₀ w ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) := by
      rw [zero_add, ← integral_const_mul]
      congr 1; funext w; simp only [ηq]; ring
    have h1 : Tendsto (fun j => ∫ w in Ω, (p (v j) w - p v₀ w) *
        ((-1 : ℝ) ^ (q : ℕ) * M' q (v j) w) * dφ q w ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))) atTop
        (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      set I := ∫ w, |dφ q w| ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) with hI
      have hI0 : 0 ≤ I := integral_nonneg fun w => abs_nonneg _
      set δ := ε / (2 * (B' * I + 1)) with hδ
      have hδ0 : 0 < δ := by positivity
      obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hconv δ hδ0)
      refine ⟨N, fun j hj => ?_⟩
      rw [dist_zero_right]
      have hbound : ∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict Ω),
          ‖(p (v j) w - p v₀ w) * ((-1 : ℝ) ^ (q : ℕ) * M' q (v j) w) * dφ q w‖ ≤
            δ * B' * |dφ q w| := by
        refine (ae_restrict_iff' hΩ.measurableSet).2 (ae_of_all _ fun w hw => ?_)
        have e1 : |p (v j) w - p v₀ w| ≤ δ := by
          have h' := (hN j hj w hw).le
          rw [dist_comm, dist_eq_norm] at h'
          calc |p (v j) w - p v₀ w| = |EuclideanSpace.proj (a 0) (v j w - v₀ w)| := by
                simp [p]
            _ = ‖(v j w - v₀ w) (a 0)‖ := by simp [Real.norm_eq_abs]
            _ ≤ ‖v j w - v₀ w‖ := PiLp.norm_apply_le _ _
            _ ≤ δ := h'
        have e2 := hM'b _ (hv j) w hw
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          one_mul]
        gcongr
      calc ‖∫ w in Ω, (p (v j) w - p v₀ w) * ((-1 : ℝ) ^ (q : ℕ) * M' q (v j) w) * dφ q w
            ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))‖
          ≤ ∫ w in Ω, δ * B' * |dφ q w| ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) :=
            norm_integral_le_of_norm_le ((hdφint.abs.const_mul _).integrableOn) hbound
        _ ≤ ∫ w, δ * B' * |dφ q w| ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) :=
            setIntegral_le_integral (hdφint.abs.const_mul _) (ae_of_all _ fun w => by positivity)
        _ = δ * (B' * I) := by rw [integral_const_mul, hI]; ring
        _ < ε := by
            rw [hδ]
            have : 0 < B' * I + 1 := by positivity
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith
    have hih := ih (fun t => a t.succ) (fun s => b (q.succAbove s)) ηq hηq
    rw [hlim]
    exact (h1.add (hih.const_mul _)).congr fun j => (hsplit j).symm
private theorem coeff_minor_continuity :
    ∀ (k Q : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin k))) (ψ : EuclideanSpace ℝ (Fin k) → ℝ) (g : EuclideanSpace ℝ (Fin Q) → ℝ) (C : ℝ≥0)
      (u : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin Q)) (u₀ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin Q)) (r : ℕ) (a : Fin r → Fin Q)
      (b : Fin r → Fin k), IsOpen Ω → IntegrableOn ψ Ω (volume : Measure (EuclideanSpace ℝ (Fin k))) →
      Continuous g → HasCompactSupport g → (∀ j, LipschitzOnWith C (u j) Ω) →
      LipschitzOnWith C u₀ Ω → TendstoUniformlyOn u u₀ atTop Ω →
      Tendsto (fun j => ∫ w in Ω, ψ w * g (u j w) * Matrix.det (Matrix.of fun t s : Fin r =>
          EuclideanSpace.proj (a t) (fderiv ℝ (u j) w (EuclideanSpace.single (b s) 1)))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))) atTop
        (𝓝 (∫ w in Ω, ψ w * g (u₀ w) * Matrix.det (Matrix.of fun t s : Fin r =>
          EuclideanSpace.proj (a t) (fderiv ℝ u₀ w (EuclideanSpace.single (b s) 1)))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin k))))) := by
  intro k Q Ω ψ g C u u₀ r a b hΩ hψ hg hgc hu hu₀ hconv
  let M : (EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin Q)) → EuclideanSpace ℝ (Fin k) → ℝ := fun v w => Matrix.det (Matrix.of fun t s : Fin r =>
    EuclideanSpace.proj (a t) (fderiv ℝ v w (EuclideanSpace.single (b s) 1)))
  have abs_det_le : ∀ (A : Matrix (Fin r) (Fin r) ℝ) (c : ℝ), (∀ t s, |A t s| ≤ c) →
      |A.det| ≤ (Nat.factorial r : ℝ) * c ^ r := by
    intro A c hA
    rw [Matrix.det_apply]
    calc |∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i, A (σ i) i|
        ≤ ∑ σ : Equiv.Perm (Fin r), |Equiv.Perm.sign σ • ∏ i, A (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin r), c ^ r := by
          gcongr with σ
          have hσ : |Equiv.Perm.sign σ • ∏ i, A (σ i) i| = |∏ i, A (σ i) i| := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hσ, Finset.abs_prod]
          calc ∏ i, |A (σ i) i| ≤ ∏ _i : Fin r, c := by
                gcongr with i
                exact hA _ _
            _ = c ^ r := by simp
      _ = (Nat.factorial r : ℝ) * c ^ r := by simp [Fintype.card_perm]
  obtain ⟨B, hB0, hMb⟩ : ∃ B : ℝ, 0 ≤ B ∧
      ∀ v, LipschitzOnWith C v Ω → ∀ w ∈ Ω, |M v w| ≤ B := by
    refine ⟨(Nat.factorial r : ℝ) * (C : ℝ) ^ r, by positivity, fun v hv w hw => ?_⟩
    refine abs_det_le _ C fun t s => ?_
    have hD : ‖fderiv ℝ v w‖ ≤ C := norm_fderiv_le_of_lipschitzOn ℝ (hΩ.mem_nhds hw) hv
    calc |EuclideanSpace.proj (a t) (fderiv ℝ v w (EuclideanSpace.single (b s) 1))|
        = ‖fderiv ℝ v w (EuclideanSpace.single (b s) 1) (a t)‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ v w (EuclideanSpace.single (b s) 1)‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖fderiv ℝ v w‖ * ‖EuclideanSpace.single (b s) (1 : ℝ)‖ := (fderiv ℝ v w).le_opNorm _
      _ ≤ C := by simpa using hD
  have hMm : ∀ v, Measurable (M v) := by
    intro v
    have hdet : Continuous fun A : Fin r → Fin r → ℝ => (Matrix.of A).det :=
      Continuous.matrix_det continuous_id
    have hent : ∀ t s : Fin r, Measurable fun w =>
        EuclideanSpace.proj (a t) (fderiv ℝ v w (EuclideanSpace.single (b s) 1)) := fun t s =>
      (EuclideanSpace.proj (a t)).continuous.measurable.comp (measurable_fderiv_apply_const ℝ v _)
    exact hdet.measurable.comp (measurable_pi_iff.2 fun t => measurable_pi_iff.2 fun s => hent t s)
  have hMbd : ∀ j, ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).restrict Ω, ‖M (u j) w‖ ≤ B := fun j =>
    (ae_restrict_iff' hΩ.measurableSet).2 (ae_of_all _ fun w hw => by
      simpa [Real.norm_eq_abs] using hMb _ (hu j) w hw)
  obtain ⟨G, hG⟩ := hg.bounded_above_of_compact_support hgc
  have hgm : ∀ v, LipschitzOnWith C v Ω →
      AEStronglyMeasurable (fun w => g (v w)) ((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict Ω) :=
    fun v hv => (hg.comp_continuousOn hv.continuousOn).aestronglyMeasurable hΩ.measurableSet
  let η : EuclideanSpace ℝ (Fin k) → ℝ := fun w => ψ w * g (u₀ w)
  have hη : IntegrableOn η Ω (volume : Measure (EuclideanSpace ℝ (Fin k))) :=
    Integrable.mul_bdd hψ (hgm u₀ hu₀) (ae_of_all _ fun w => hG _)
  have hint₁ : ∀ j, IntegrableOn (fun w => ψ w * (g (u j w) - g (u₀ w)) * M (u j) w) Ω
      (volume : Measure (EuclideanSpace ℝ (Fin k))) := fun j =>
    Integrable.mul_bdd (Integrable.mul_bdd (c := G + G) hψ ((hgm _ (hu j)).sub (hgm _ hu₀))
      (ae_of_all _ fun w => (norm_sub_le _ _).trans (add_le_add (hG _) (hG _))))
      (hMm _).aestronglyMeasurable (hMbd j)
  have hint₂ : ∀ j, IntegrableOn (fun w => η w * M (u j) w) Ω (volume : Measure (EuclideanSpace ℝ (Fin k))) :=
    fun j => Integrable.mul_bdd hη (hMm _).aestronglyMeasurable (hMbd j)
  have hsplit : ∀ j, ∫ w in Ω, ψ w * g (u j w) * M (u j) w ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) =
      (∫ w in Ω, ψ w * (g (u j w) - g (u₀ w)) * M (u j) w ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))) +
        ∫ w in Ω, η w * M (u j) w ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) := by
    intro j
    rw [← integral_add (hint₁ j) (hint₂ j)]
    congr 1
    funext w
    simp only [η]
    ring
  have hunif : TendstoUniformlyOn (fun j w => g (u j w)) (fun w => g (u₀ w)) atTop Ω :=
    (hgc.uniformContinuous_of_continuous hg).comp_tendstoUniformlyOn hconv
  obtain ⟨I, hI0, hI⟩ : ∃ I : ℝ, 0 ≤ I ∧ ∫ w in Ω, |ψ w| ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) = I :=
    ⟨_, integral_nonneg fun w => abs_nonneg _, rfl⟩
  have hD₁ : Tendsto (fun j => ∫ w in Ω, ψ w * (g (u j w) - g (u₀ w)) * M (u j) w
      ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hBI : 0 < B * I + 1 := by positivity
    obtain ⟨δ, hδ0, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * (B * I + 1) = ε :=
      ⟨ε / (B * I + 1), div_pos hε hBI, div_mul_cancel₀ ε hBI.ne'⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hunif δ hδ0)
    refine ⟨N, fun j hj => ?_⟩
    have hbound : ∀ᵐ w ∂(volume : Measure (EuclideanSpace ℝ (Fin k))).restrict Ω,
        ‖ψ w * (g (u j w) - g (u₀ w)) * M (u j) w‖ ≤ δ * B * |ψ w| := by
      refine (ae_restrict_iff' hΩ.measurableSet).2 (ae_of_all _ fun w hw => ?_)
      have e₁ : |g (u j w) - g (u₀ w)| ≤ δ := by
        rw [← Real.dist_eq, dist_comm]
        exact (hN j hj w hw).le
      have e₂ := hMb _ (hu j) w hw
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |ψ w| * |g (u j w) - g (u₀ w)| * |M (u j) w| ≤ |ψ w| * δ * B := by gcongr
        _ = δ * B * |ψ w| := by ring
    rw [dist_zero_right]
    calc ‖∫ w in Ω, ψ w * (g (u j w) - g (u₀ w)) * M (u j) w ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))‖
        ≤ ∫ w in Ω, δ * B * |ψ w| ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) :=
          norm_integral_le_of_norm_le (hψ.abs.const_mul _) hbound
      _ = δ * (B * I) := by rw [integral_const_mul, hI]; ring
      _ < δ * (B * I + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ0
      _ = ε := hδε
  have hη₂ :=
    minor_weak_star k Q Ω C u u₀ hΩ hu hu₀ hconv r a b η hη
  have hlim := hD₁.add hη₂
  rw [zero_add] at hlim
  exact hlim.congr fun j => (hsplit j).symm
private theorem minor_weak_continuity : ∀ (k Q : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin k))) (ψ : EuclideanSpace ℝ (Fin k) → ℝ) (α : EuclideanSpace ℝ (Fin Q) → Covector (EuclideanSpace ℝ (Fin Q)) k) (C : ℝ≥0) (u : ℕ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin Q)) (u₀ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin Q)), IsOpen Ω → IntegrableOn ψ Ω (volume : Measure (EuclideanSpace ℝ (Fin k))) → Continuous α → HasCompactSupport α → (∀ j, LipschitzOnWith C (u j) Ω) → LipschitzOnWith C u₀ Ω → TendstoUniformlyOn u u₀ atTop Ω → Tendsto (fun j => ∫ w in Ω, ψ w * α (u j w) (fun b => fderiv ℝ (u j) w (EuclideanSpace.single b 1)) ∂(volume : Measure (EuclideanSpace ℝ (Fin k)))) atTop (𝓝 (∫ w in Ω, ψ w * α (u₀ w) (fun b => fderiv ℝ u₀ w (EuclideanSpace.single b 1)) ∂(volume : Measure (EuclideanSpace ℝ (Fin k))))) := by
  intro k Q Ω ψ α C u u₀ hΩ hψ hαc hαs hu hu₀ hlim
  have hexp : ∀ (y : EuclideanSpace ℝ (Fin Q)) (x : Fin k → EuclideanSpace ℝ (Fin Q)), α y x = ∑ γ : IncreasingMultiIndex k Q,
      euclideanCovectorCoordinate (α y) γ *
        Matrix.det (Matrix.of fun t s : Fin k => EuclideanSpace.proj (γ t) (x s)) := by
    intro y x
    conv_lhs => rw [covector_eq_sum_euclideanCovectorCoordinate_smul_wedge Q k (α y)]
    rw [ContinuousAlternatingMap.sum_apply]
    simp only [ContinuousAlternatingMap.smul_apply, wedgeCovectors_apply_det, smul_eq_mul]
  have hgc : ∀ γ : IncreasingMultiIndex k Q, Continuous fun y => euclideanCovectorCoordinate (α y) γ :=
    fun γ => hαc.eval_const _
  have hgs : ∀ γ : IncreasingMultiIndex k Q,
      HasCompactSupport fun y => euclideanCovectorCoordinate (α y) γ := by
    intro γ
    refine hαs.mono fun y hy => ?_
    rw [Function.mem_support] at hy ⊢
    intro h0
    apply hy
    simp [euclideanCovectorCoordinate, h0]
  have hminor : ∀ v : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin Q), LipschitzOnWith C v Ω → ∀ γ : IncreasingMultiIndex k Q,
      AEStronglyMeasurable (fun w => Matrix.det (Matrix.of fun t s : Fin k =>
          EuclideanSpace.proj (γ t) (fderiv ℝ v w (EuclideanSpace.single s 1))))
          ((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict Ω) ∧
        ∀ w ∈ Ω, ‖Matrix.det (Matrix.of fun t s : Fin k =>
            EuclideanSpace.proj (γ t) (fderiv ℝ v w (EuclideanSpace.single s 1)))‖ ≤
          ‖wedgeCovectors k (fun t => EuclideanSpace.proj (γ t))‖ * (C : ℝ) ^ k := by
    intro v hv γ
    set ω : Covector (EuclideanSpace ℝ (Fin Q)) k := wedgeCovectors k (fun t => EuclideanSpace.proj (γ t)) with hω
    have hM : ∀ w, Matrix.det (Matrix.of fun t s : Fin k =>
        EuclideanSpace.proj (γ t) (fderiv ℝ v w (EuclideanSpace.single s 1))) =
          ω (fun s => fderiv ℝ v w (EuclideanSpace.single s 1)) := by
      intro w
      rw [hω, wedgeCovectors_apply_det]
    simp only [hM]
    refine ⟨?_, fun w hw => ?_⟩
    · have hcont : Continuous fun L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin Q) =>
          ω (fun s => L (EuclideanSpace.single s 1)) :=
        ω.coe_continuous.comp (continuous_pi fun s => continuous_id.clm_apply continuous_const)
      exact (hcont.measurable.comp (measurable_fderiv ℝ v)).aestronglyMeasurable
    · have hD : ‖fderiv ℝ v w‖ ≤ C := norm_fderiv_le_of_lipschitzOn ℝ (hΩ.mem_nhds hw) hv
      calc ‖ω (fun s => fderiv ℝ v w (EuclideanSpace.single s 1))‖
          ≤ ‖ω‖ * ∏ s, ‖fderiv ℝ v w (EuclideanSpace.single s 1)‖ := ω.le_opNorm _
        _ ≤ ‖ω‖ * ∏ _s : Fin k, (C : ℝ) := by
            gcongr with s
            calc ‖fderiv ℝ v w (EuclideanSpace.single s 1)‖
                ≤ ‖fderiv ℝ v w‖ * ‖(EuclideanSpace.single s (1 : ℝ) : EuclideanSpace ℝ (Fin k))‖ :=
                  (fderiv ℝ v w).le_opNorm _
              _ = ‖fderiv ℝ v w‖ := by simp
              _ ≤ C := hD
        _ = ‖ω‖ * (C : ℝ) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hint : ∀ v : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin Q), LipschitzOnWith C v Ω → ∀ γ : IncreasingMultiIndex k Q,
      IntegrableOn (fun w => ψ w * euclideanCovectorCoordinate (α (v w)) γ *
        Matrix.det (Matrix.of fun t s : Fin k =>
          EuclideanSpace.proj (γ t) (fderiv ℝ v w (EuclideanSpace.single s 1))))
        Ω (volume : Measure (EuclideanSpace ℝ (Fin k))) := by
    intro v hv γ
    obtain ⟨B, hB⟩ := (hgc γ).bounded_above_of_compact_support (hgs γ)
    obtain ⟨hmeas, hbd⟩ := hminor v hv γ
    have hgm : AEStronglyMeasurable (fun w => euclideanCovectorCoordinate (α (v w)) γ)
        ((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict Ω) :=
      ((hgc γ).comp_continuousOn hv.continuousOn).aestronglyMeasurable hΩ.measurableSet
    have hm : AEStronglyMeasurable (fun w => euclideanCovectorCoordinate (α (v w)) γ *
        Matrix.det (Matrix.of fun t s : Fin k =>
          EuclideanSpace.proj (γ t) (fderiv ℝ v w (EuclideanSpace.single s 1))))
        ((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict Ω) := hgm.mul hmeas
    have hb : ∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin k))).restrict Ω),
        ‖euclideanCovectorCoordinate (α (v w)) γ * Matrix.det (Matrix.of fun t s : Fin k =>
          EuclideanSpace.proj (γ t) (fderiv ℝ v w (EuclideanSpace.single s 1)))‖ ≤
          B * (‖wedgeCovectors k (fun t => EuclideanSpace.proj (γ t))‖ * (C : ℝ) ^ k) := by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with w hw
      rw [norm_mul]
      exact mul_le_mul (hB _) (hbd w hw) (norm_nonneg _) ((norm_nonneg _).trans (hB (v w)))
    exact (Integrable.mul_bdd hψ hm hb).congr
      (Eventually.of_forall fun w => (mul_assoc _ _ _).symm)
  have hrw : ∀ v : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin Q), LipschitzOnWith C v Ω →
      ∫ w in Ω, ψ w * α (v w) (fun b => fderiv ℝ v w (EuclideanSpace.single b 1))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) =
        ∑ γ : IncreasingMultiIndex k Q, ∫ w in Ω, ψ w * euclideanCovectorCoordinate (α (v w)) γ *
          Matrix.det (Matrix.of fun t s : Fin k =>
            EuclideanSpace.proj (γ t) (fderiv ℝ v w (EuclideanSpace.single s 1)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin k))) := by
    intro v hv
    rw [← integral_finsetSum _ fun γ _ => hint v hv γ]
    congr 1
    funext w
    rw [hexp (v w), Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ => (mul_assoc _ _ _).symm
  rw [hrw u₀ hu₀]
  refine Tendsto.congr (fun j => (hrw (u j) (hu j)).symm) ?_
  exact tendsto_finsetSum _ fun γ _ =>
    coeff_minor_continuity k Q Ω ψ
      (fun y => euclideanCovectorCoordinate (α y) γ) C u u₀ k γ (fun s => s)
      hΩ hψ (hgc γ) (hgs γ) hu hu₀ hlim
theorem chart_convergence : ∀ (P Q k : ℕ) (M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k) (g : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (Λ : ℝ≥0) (L : EuclideanSpace ℝ (Fin P) → (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q))), IsRectifiableTriple (univ : Set (EuclideanSpace ℝ (Fin P))) k M θ ξ → LipschitzWith Λ g → (∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), ∀ Tx : Submodule ℝ (EuclideanSpace ℝ (Fin P)), HasWeightedApproximateTangentSpaceAt k M θ x Tx → ∀ v ∈ Tx, HasDerivAt (fun t : ℝ => g (x + t • v)) (L x v) 0) → (∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → IntegrableOn θ (M ∩ g ⁻¹' K) (μHE[k] : Measure (EuclideanSpace ℝ (Fin P)))) → ∀ (gj : ℕ → EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (Λ' : ℝ≥0), (∀ j, ContDiff ℝ 1 (gj j)) → (∀ j, LipschitzWith Λ' (gj j)) → TendstoUniformly gj g atTop → ∀ ω : EuclideanSpace ℝ (Fin Q) → Covector (EuclideanSpace ℝ (Fin Q)) k, Continuous ω → HasCompactSupport ω → Tendsto (fun j => ∫ x in M, θ x * nVectorPushforward k (fderiv ℝ (gj j) x) (ξ x) (ω (gj j x)) ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P)))) atTop (𝓝 (∫ x in M, θ x * nVectorPushforward k (L x) (ξ x) (ω (g x)) ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))))) := by
  intro P Q k M θ ξ g Λ L hT hg hL hθK gj Λ' hgjC1 hgjLip hconv ω hωc hωs
  have hK₀ : IsCompact (tsupport ω) := hωs
  set K : Set (EuclideanSpace ℝ (Fin Q)) := Metric.cthickening 1 (tsupport ω) with hKdef
  have hK : IsCompact K := hK₀.cthickening
  have hKm : MeasurableSet (g ⁻¹' K) := hg.continuous.measurable hK.isClosed.measurableSet
  have hev : ∀ᶠ j in atTop, ∀ x, dist (g x) (gj j x) < 1 :=
    Metric.tendstoUniformly_iff.mp hconv 1 one_pos
  have hvan_j : ∀ j, (∀ x, dist (g x) (gj j x) < 1) → ∀ x, g x ∉ K → ω (gj j x) = 0 := by
    intro j hj x hx
    by_contra hne
    apply hx
    have hmem : gj j x ∈ tsupport ω := subset_tsupport _ hne
    exact Metric.mem_cthickening_of_dist_le (g x) (gj j x) 1 (tsupport ω) hmem (hj x).le
  have hvan : ∀ x, g x ∉ K → ω (g x) = 0 := by
    intro x hx
    by_contra hne
    exact hx (Metric.self_subset_cthickening _ (subset_tsupport _ hne))
  have hgjloc : ∀ j, LocallyLipschitzOn univ (gj j) :=
    fun j => (hgjLip j).locallyLipschitz.locallyLipschitzOn
  have hgloc : LocallyLipschitzOn univ g := hg.locallyLipschitz.locallyLipschitzOn
  have hgjdiff : ∀ j, Differentiable ℝ (gj j) := fun j => (hgjC1 j).differentiable one_ne_zero
  have hgjderiv : ∀ j x (v : EuclideanSpace ℝ (Fin P)),
      HasDerivAt (fun t : ℝ => gj j (x + t • v)) (fderiv ℝ (gj j) x v) 0 := by
    intro j x v
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
    have h2 : HasFDerivAt (gj j) (fderiv ℝ (gj j) x) (x + (0:ℝ) • v) := by
      simpa using (hgjdiff j x).hasFDerivAt
    exact h2.comp_hasDerivAt (0:ℝ) h1
  have hEj : ∀ j, AEStronglyMeasurable
      (fun x => θ x * nVectorPushforward k (fderiv ℝ (gj j) x) (ξ x) (ω (gj j x)))
        ((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) ∧
      ∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M),
        |θ x * nVectorPushforward k (fderiv ℝ (gj j) x) (ξ x) (ω (gj j x))| ≤
          (Λ' : ℝ) ^ k * ‖ω (gj j x)‖ * θ x := by
    intro j
    refine pushforward_integrand_bound P Q k univ M θ ξ
      (fun x => fderiv ℝ (gj j) x) (fun x => ω (gj j x)) Λ' isOpen_univ hT ?_ ?_ ?_
    · exact tangential_pushforward_aestronglyMeasurable P Q k univ M θ ξ
        (gj j) (fun x => fderiv ℝ (gj j) x) isOpen_univ hT (hgjloc j)
        (Filter.Eventually.of_forall fun x Tx _ v _ => hgjderiv j x v)
    · exact (hωc.comp (hgjC1 j).continuous).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x Tx _ v _ => ?_
      exact (fderiv ℝ (gj j) x).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ (hgjLip j)) v
  have hLbound : ∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), ∀ Tx : Submodule ℝ (EuclideanSpace ℝ (Fin P)),
      HasWeightedApproximateTangentSpaceAt k M θ x Tx → ∀ v ∈ Tx, ‖L x v‖ ≤ (Λ : ℝ) * ‖v‖ := by
    filter_upwards [hL] with x hx Tx hTx v hv
    have hd := hx Tx hTx v hv
    have hlip : LipschitzWith (Λ * ‖v‖₊) (fun t : ℝ => g (x + t • v)) := by
      refine LipschitzWith.of_dist_le_mul fun s t => ?_
      calc dist (g (x + s • v)) (g (x + t • v)) ≤ Λ * dist (x + s • v) (x + t • v) :=
            hg.dist_le_mul _ _
        _ = (Λ * ‖v‖₊ : ℝ≥0) * dist s t := by
            rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.dist_eq]
            push_cast
            rw [Real.norm_eq_abs]
            ring
    have := hd.le_of_lipschitz hlip
    simpa using this
  have hE0 := pushforward_integrand_bound P Q k univ M θ ξ L
    (fun x => ω (g x)) Λ isOpen_univ hT
    (tangential_pushforward_aestronglyMeasurable P Q k univ M θ ξ g L
      isOpen_univ hT hgloc hL)
    (hωc.comp hg.continuous).aestronglyMeasurable hLbound
  obtain ⟨W, hW⟩ : ∃ W, ∀ y, ‖ω y‖ ≤ W := hωs.exists_bound_of_continuous hωc
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 0)
  set C₀ : ℝ := (max (Λ : ℝ) (Λ' : ℝ)) ^ k * W with hC₀
  set Gd : EuclideanSpace ℝ (Fin P) → ℝ := fun x => C₀ * (g ⁻¹' K).indicator θ x with hGd_def
  have hGd : IntegrableOn Gd M (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) := by
    have h1 : IntegrableOn θ (M ∩ g ⁻¹' K) (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) := hθK K hK
    have h2 : Integrable ((g ⁻¹' K).indicator θ) ((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) := by
      rw [integrable_indicator_iff hKm, IntegrableOn, Measure.restrict_restrict hKm,
        Set.inter_comm]
      exact h1
    exact h2.const_mul C₀
  have hmemM : ∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), x ∈ M :=
    ae_restrict_mem₀ hT.nullMeasurableSet
  have hmaxΛ : (Λ : ℝ) ≤ max (Λ : ℝ) (Λ' : ℝ) := le_max_left _ _
  have hmaxΛ' : (Λ' : ℝ) ≤ max (Λ : ℝ) (Λ' : ℝ) := le_max_right _ _
  have hboundj : ∀ᶠ j in atTop, ∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M),
      |θ x * nVectorPushforward k (fderiv ℝ (gj j) x) (ξ x) (ω (gj j x))| ≤ Gd x := by
    filter_upwards [hev] with j hj
    filter_upwards [(hEj j).2, hmemM] with x hx hxM
    have hθ : 0 < θ x := hT.pos x hxM
    by_cases hgx : g x ∈ K
    · have hind : (g ⁻¹' K).indicator θ x = θ x :=
        Set.indicator_of_mem (show x ∈ g ⁻¹' K from hgx) _
      simp only [hGd_def, hind, hC₀]
      calc _ ≤ (Λ' : ℝ) ^ k * ‖ω (gj j x)‖ * θ x := hx
        _ ≤ (max (Λ : ℝ) (Λ' : ℝ)) ^ k * W * θ x := by
            gcongr
            · exact hW _
    · have h0 := hvan_j j hj x hgx
      have hind : (g ⁻¹' K).indicator θ x = 0 :=
        Set.indicator_of_notMem (show x ∉ g ⁻¹' K from hgx) _
      simp [hGd_def, hind, h0]
  have hbound0 : ∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M),
      |θ x * nVectorPushforward k (L x) (ξ x) (ω (g x))| ≤ Gd x := by
    filter_upwards [hE0.2, hmemM] with x hx hxM
    have hθ : 0 < θ x := hT.pos x hxM
    by_cases hgx : g x ∈ K
    · have hind : (g ⁻¹' K).indicator θ x = θ x :=
        Set.indicator_of_mem (show x ∈ g ⁻¹' K from hgx) _
      simp only [hGd_def, hind, hC₀]
      calc _ ≤ (Λ : ℝ) ^ k * ‖ω (g x)‖ * θ x := hx
        _ ≤ (max (Λ : ℝ) (Λ' : ℝ)) ^ k * W * θ x := by
            gcongr
            · exact hW _
    · have h0 := hvan x hgx
      have hind : (g ⁻¹' K).indicator θ x = 0 :=
        Set.indicator_of_notMem (show x ∉ g ⁻¹' K from hgx) _
      simp [hGd_def, hind, h0]
  have hintj : ∀ᶠ j in atTop, IntegrableOn
      (fun x => θ x * nVectorPushforward k (fderiv ℝ (gj j) x) (ξ x) (ω (gj j x))) M
        (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) := by
    filter_upwards [hboundj] with j hj
    exact Integrable.mono' hGd (hEj j).1 (by simpa [Real.norm_eq_abs] using hj)
  have hint0 : IntegrableOn (fun x => θ x * nVectorPushforward k (L x) (ξ x) (ω (g x))) M
      (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) :=
    Integrable.mono' hGd hE0.1 (by simpa [Real.norm_eq_abs] using hbound0)
  obtain ⟨Φ, Ω, hΩo, hΦC1, hΦLip, hΦanti, hcov⟩ :=
    countably_rectifiable_c1_cover P k M hT.countablyRectifiable
  set Ep : ℕ → Set (EuclideanSpace ℝ (Fin P)) := disjointed (fun i => M ∩ Φ i '' Ω i) with hEp
  have hEsub : ∀ i, Ep i ⊆ M ∩ Φ i '' Ω i := fun i => disjointed_subset _ i
  have himgm : ∀ i, MeasurableSet (Φ i '' Ω i) :=
    fun i => (chart_image_measurable_locally_finite P k (Φ i) (Ω i) (hΩo i)
      (hΦC1 i) (hΦanti i)).1
  have hEm : ∀ i, NullMeasurableSet (Ep i) (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) :=
    NullMeasurableSet.disjointed fun i => hT.nullMeasurableSet.inter (himgm i).nullMeasurableSet
  have hEdisj : Pairwise (Function.onFun Disjoint Ep) := disjoint_disjointed _
  have hMeq : M =ᵐ[(μHE[k] : Measure (EuclideanSpace ℝ (Fin P)))] (⋃ i, Ep i) := by
    rw [hEp, iUnion_disjointed, ← Set.inter_iUnion]
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · rw [Set.sdiff_self_inter]; exact hcov
    · rw [Set.sdiff_eq_empty.mpr Set.inter_subset_left]; exact measure_empty
  have hpiece : ∀ i, Tendsto
      (fun j => ∫ x in Ep i, θ x * nVectorPushforward k (fderiv ℝ (gj j) x) (ξ x) (ω (gj j x))
        ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P)))) atTop
      (𝓝 (∫ x in Ep i, θ x * nVectorPushforward k (L x) (ξ x) (ω (g x))
        ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))))) := by
    intro i
    set G' : Set (EuclideanSpace ℝ (Fin P)) := Ep i ∩ g ⁻¹' K with hG'
    have hG'M : G' ⊆ M := fun x hx => (hEsub i hx.1).1
    have hG'Φ : G' ⊆ Φ i '' Ω i := fun x hx => (hEsub i hx.1).2
    have hG'm : NullMeasurableSet G' (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) :=
      (hEm i).inter hKm.nullMeasurableSet
    have hθG' : IntegrableOn θ G' (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) :=
      (hθK K hK).mono_set (fun x hx => ⟨hG'M hx, hx.2⟩)
    obtain ⟨ψ, hψ, hrep⟩ :=
      chart_integral_representation P Q k univ M θ ξ (Φ i) (Ω i) G'
        isOpen_univ hT (hΩo i) (hΦC1 i) (hΦLip i) (hΦanti i) hG'M hG'Φ hG'm hθG'
    obtain ⟨KΦ, hKΦ⟩ := hΦLip i
    have hrepj : ∀ᶠ j in atTop,
        ∫ x in Ep i, θ x * nVectorPushforward k (fderiv ℝ (gj j) x) (ξ x) (ω (gj j x))
          ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) =
        ∫ w in Ω i, ψ w * ω ((gj j ∘ Φ i) w)
          (fun b => fderiv ℝ (gj j ∘ Φ i) w (EuclideanSpace.single b 1)) := by
      filter_upwards [hev, hintj] with j hj hintMj
      have hzero : ∀ x, x ∉ g ⁻¹' K →
          θ x * nVectorPushforward k (fderiv ℝ (gj j) x) (ξ x) (ω (gj j x)) = 0 := by
        intro x hx
        simp [hvan_j j hj x hx]
      have hcut : ∫ x in Ep i, θ x * nVectorPushforward k (fderiv ℝ (gj j) x) (ξ x) (ω (gj j x))
            ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) =
          ∫ x in G', θ x * nVectorPushforward k (fderiv ℝ (gj j) x) (ξ x) (ω (gj j x))
            ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) := by
        rw [hG', ← setIntegral_indicator hKm]
        refine setIntegral_congr_fun₀ (hEm i) fun x _ => ?_
        by_cases hx : x ∈ g ⁻¹' K
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, hzero x hx]
      rw [hcut]
      refine hrep (gj j) (fun x => fderiv ℝ (gj j) x) ω ?_ (hintMj.mono_set hG'M)
      refine Filter.Eventually.of_forall fun w => ?_
      exact (hgjdiff j (Φ i w)).hasFDerivAt.comp w
        (((hΦC1 i).differentiable one_ne_zero) w).hasFDerivAt
    have hrep0 : ∫ x in Ep i, θ x * nVectorPushforward k (L x) (ξ x) (ω (g x))
          ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) =
        ∫ w in Ω i, ψ w * ω ((g ∘ Φ i) w)
          (fun b => fderiv ℝ (g ∘ Φ i) w (EuclideanSpace.single b 1)) := by
      have hzero : ∀ x, x ∉ g ⁻¹' K → θ x * nVectorPushforward k (L x) (ξ x) (ω (g x)) = 0 := by
        intro x hx
        simp [hvan x hx]
      have hcut : ∫ x in Ep i, θ x * nVectorPushforward k (L x) (ξ x) (ω (g x))
            ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) =
          ∫ x in G', θ x * nVectorPushforward k (L x) (ξ x) (ω (g x))
            ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) := by
        rw [hG', ← setIntegral_indicator hKm]
        refine setIntegral_congr_fun₀ (hEm i) fun x _ => ?_
        by_cases hx : x ∈ g ⁻¹' K
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, hzero x hx]
      rw [hcut]
      refine hrep g L ω ?_ (hint0.mono_set hG'M)
      have hcc := chart_chain_rule P Q k univ M θ ξ g L (Φ i) (Ω i) isOpen_univ hT
        hgloc hL (hΩo i) (hΦC1 i) (hΦanti i)
      have hsub : Ω i ∩ Φ i ⁻¹' G' ⊆ Ω i ∩ Φ i ⁻¹' M :=
        fun w hw => ⟨hw.1, hG'M hw.2⟩
      exact (ae_restrict_of_ae_restrict_of_subset hsub hcc).mono fun w hw => hw.2
    have hlim := minor_weak_continuity k Q (Ω i) ψ ω ((max Λ Λ') * KΦ)
      (fun j => gj j ∘ Φ i) (g ∘ Φ i) (hΩo i) hψ hωc hωs
      (fun j => ((hgjLip j).comp_lipschitzOnWith hKΦ).weaken
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
      ((hg.comp_lipschitzOnWith hKΦ).weaken
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      ((hconv.comp (Φ i)).tendstoUniformlyOn)
    rw [hrep0]
    exact hlim.congr' (hrepj.mono fun j hj => hj.symm)
  exact tendsto_setIntegral_of_partition (EuclideanSpace ℝ (Fin P))
    (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) M Ep
    (fun j x => θ x * nVectorPushforward k (fderiv ℝ (gj j) x) (ξ x) (ω (gj j x)))
    (fun x => θ x * nVectorPushforward k (L x) (ξ x) (ω (g x))) Gd
    hEm hEdisj hMeq hGd (fun j => (hEj j).1) hE0.1 hboundj hbound0 hpiece

end

end DifferentialGeometry.Analysis.GeometricMeasure.Currents
