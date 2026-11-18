/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Basic
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.FormsDuality
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.LocalEquality
public import DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.Integrality
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.CoareaPieces

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz

open Currents
open CurrentOn
open AreaFormula Rectifiable

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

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

private theorem chart_directional_deriv :
    ∀ (P Q n : ℕ) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P)) (w : EuclideanSpace ℝ (Fin n))
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin P)) (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin Q)) (K : ℝ≥0) (ρ : ℝ), 0 < ρ →
      LipschitzOnWith K f (ball (Φ w) ρ) → HasFDerivAt Φ A w → HasFDerivAt (f ∘ Φ) B w →
      ∀ s : EuclideanSpace ℝ (Fin n), HasDerivAt (fun t : ℝ => f (Φ w + t • A s)) (B s) 0 ∧
        ‖B s‖ ≤ (K : ℝ) * ‖A s‖ := by
  intro P Q n f Φ w A B K ρ hρ hf hΦ hfΦ s
  have hℓ : HasDerivAt (fun t : ℝ => w + t • s) s 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const s).const_add w
  have hγ : HasDerivAt (fun t : ℝ => Φ (w + t • s)) (A s) 0 :=
    hΦ.comp_hasDerivAt_of_eq 0 hℓ (by simp)
  have hg : HasDerivAt (fun t : ℝ => f (Φ (w + t • s))) (B s) 0 :=
    hfΦ.comp_hasDerivAt_of_eq 0 hℓ (by simp)
  have hball : ball (Φ w) ρ ∈ 𝓝 (Φ w) := ball_mem_nhds (Φ w) hρ
  have hline : ∀ᶠ t in 𝓝 (0 : ℝ), Φ w + t • A s ∈ ball (Φ w) ρ := by
    have hc : Continuous (fun t : ℝ => Φ w + t • A s) := by fun_prop
    have : Tendsto (fun t : ℝ => Φ w + t • A s) (𝓝 0) (𝓝 (Φ w)) := by
      simpa using hc.tendsto 0
    exact this.eventually_mem hball
  have hcurve : ∀ᶠ t in 𝓝 (0 : ℝ), Φ (w + t • s) ∈ ball (Φ w) ρ := by
    have : Tendsto (fun t : ℝ => Φ (w + t • s)) (𝓝 0) (𝓝 (Φ w)) := by
      simpa using hγ.continuousAt.tendsto
    exact this.eventually_mem hball
  have hd : HasDerivAt (fun t : ℝ => f (Φ w + t • A s) - f (Φ (w + t • s))) 0 0 := by
    refine HasDerivAt.of_isLittleO ?_
    have hO : Asymptotics.IsBigO (𝓝 0) (fun t : ℝ => f (Φ w + t • A s) - f (Φ (w + t • s)))
        fun t : ℝ => Φ (w + t • s) - Φ (w + (0 : ℝ) • s) - (t - 0) • A s := by
      refine Asymptotics.IsBigO.of_bound (K : ℝ) ?_
      filter_upwards [hline, hcurve] with t h₁ h₂
      calc ‖f (Φ w + t • A s) - f (Φ (w + t • s))‖
          ≤ K * ‖Φ w + t • A s - Φ (w + t • s)‖ := hf.norm_sub_le h₁ h₂
        _ = K * ‖Φ (w + t • s) - Φ (w + (0 : ℝ) • s) - (t - 0) • A s‖ := by
          rw [zero_smul, add_zero, sub_zero, norm_sub_rev, sub_add_eq_sub_sub]
    simpa using hO.trans_isLittleO hγ.isLittleO
  have hh : HasDerivAt (fun t : ℝ => f (Φ w + t • A s)) (B s) 0 := by
    convert hg.add hd using 1
    · funext t
      simp
    · simp
  refine ⟨hh, hh.le_of_lip' (by positivity) ?_⟩
  have h₀ : Φ w + (0 : ℝ) • A s ∈ ball (Φ w) ρ := by
    rw [zero_smul, add_zero]
    exact mem_ball_self hρ
  filter_upwards [hline] with t ht
  calc ‖f (Φ w + t • A s) - f (Φ w + (0 : ℝ) • A s)‖
      ≤ K * ‖Φ w + t • A s - (Φ w + (0 : ℝ) • A s)‖ := hf.norm_sub_le ht h₀
    _ = K * ‖A s‖ * ‖t - 0‖ := by
      rw [zero_smul, add_zero, add_sub_cancel_left, norm_smul, sub_zero]; ring

private theorem exists_uniform_lipschitz_near_compact : ∀ (P Q : ℕ) (U K : Set (EuclideanSpace ℝ (Fin P))) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)), IsOpen U → LocallyLipschitzOn U f → IsCompact K → K ⊆ U → ∃ (C : ℝ≥0) (ρ : ℝ), 0 < ρ ∧ ∀ x ∈ K, ball x ρ ⊆ U ∧ LipschitzOnWith C f (ball x ρ) := by
  intro P Q U K f hU hf hK hKU
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨C, hC⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK.cthickening (hf.mono hδU)
  refine ⟨C, δ, hδ, fun x hx => ?_⟩
  have hball : ball x δ ⊆ cthickening δ K :=
    ball_subset_closedBall.trans (closedBall_subset_cthickening hx δ)
  exact ⟨hball.trans hδU, hC.mono hball⟩

private theorem chart_nondiff_image_null :
    ∀ (P Q n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin P))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) (K : ℝ≥0), IsOpen U → LocallyLipschitzOn U f → IsOpen Ω →
      LipschitzOnWith K Φ Ω →
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin P)))
        (Φ '' {w | w ∈ Ω ∧ Φ w ∈ U ∧ ¬ DifferentiableAt ℝ (f ∘ Φ) w}) = 0 := by
  intro P Q n U f Φ Ω K hU hf hΩ hΦ
  have hloc : ∀ w ∈ Ω ∩ Φ ⁻¹' U, ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ w ∈ V ∧ V ⊆ Ω ∧
      ∃ C : ℝ≥0, LipschitzOnWith C (f ∘ Φ) V := by
    rintro w ⟨hwΩ, hwU⟩
    obtain ⟨C, t, ht, hft⟩ := hf hwU
    rw [hU.nhdsWithin_eq hwU] at ht
    have hcont : ContinuousAt Φ w := hΦ.continuousOn.continuousAt (hΩ.mem_nhds hwΩ)
    have hmem : Ω ∩ Φ ⁻¹' t ∈ 𝓝 w := inter_mem (hΩ.mem_nhds hwΩ) (hcont.preimage_mem_nhds ht)
    obtain ⟨V, hVsub, hVo, hwV⟩ := _root_.mem_nhds_iff.1 hmem
    exact ⟨V, hVo, hwV, fun y hy => (hVsub hy).1,
      C * K, hft.comp (hΦ.mono fun y hy => (hVsub hy).1) fun y hy => (hVsub hy).2⟩
  choose! V hVo hwV hVΩ C hC using hloc
  obtain ⟨T, hTsub, hTc, hTU⟩ :=
    TopologicalSpace.isOpen_biUnion_countable (Ω ∩ Φ ⁻¹' U) V fun w hw => hVo w hw
  have hZ : (volume : Measure (EuclideanSpace ℝ (Fin n)))
      {w | w ∈ Ω ∧ Φ w ∈ U ∧ ¬ DifferentiableAt ℝ (f ∘ Φ) w} = 0 := by
    have hcover : {w | w ∈ Ω ∧ Φ w ∈ U ∧ ¬ DifferentiableAt ℝ (f ∘ Φ) w} ⊆
        ⋃ w ∈ T, {y | y ∈ V w ∧ ¬ DifferentiableAt ℝ (f ∘ Φ) y} := by
      rintro y ⟨hyΩ, hyU, hyd⟩
      have hy : y ∈ ⋃ w ∈ T, V w := hTU ▸ mem_biUnion ⟨hyΩ, hyU⟩ (hwV y ⟨hyΩ, hyU⟩)
      obtain ⟨w, hwT, hyV⟩ := mem_iUnion₂.1 hy
      exact mem_biUnion hwT ⟨hyV, hyd⟩
    refine measure_mono_null hcover ((measure_biUnion_null_iff hTc).2 fun w hwT => ?_)
    have hw := hTsub hwT
    have hR := (hC w hw).ae_differentiableWithinAt_of_mem (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
    rw [ae_iff] at hR
    refine measure_mono_null (fun y hy => ?_) hR
    obtain ⟨hyV, hyd⟩ := hy
    exact fun h => hyd ((h hyV).differentiableAt ((hVo w hw).mem_nhds hyV))
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hZ
  have himage := LipschitzOnWith.euclideanHausdorffMeasure_image_le
    (Y := EuclideanSpace ℝ (Fin P)) n (hΦ.mono fun w (hw : w ∈ {w | w ∈ Ω ∧ Φ w ∈ U ∧
      ¬ DifferentiableAt ℝ (f ∘ Φ) w}) => hw.1)
  rw [hZ, mul_zero] at himage
  exact nonpos_iff_eq_zero.1 himage

theorem tangential_differential_exists : ∀ (P Q n : ℕ) (U M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)), IsOpen U → IsRectifiableTriple U n M θ ξ → LocallyLipschitzOn U f → ∃ L : EuclideanSpace ℝ (Fin P) → (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q)), (∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), ∀ Tx : Submodule ℝ (EuclideanSpace ℝ (Fin P)), HasWeightedApproximateTangentSpaceAt n M θ x Tx → ∀ v ∈ Tx, HasDerivAt (fun t : ℝ => f (x + t • v)) (L x v) 0) ∧ AEStronglyMeasurable L ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) ∧ ∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ M ∩ K, ‖L x‖ ≤ C := by
  intro P Q n U M θ ξ f hU hM hf
  obtain ⟨Φ, Ω, hΩ, hΦ, hΦlip, hΦanti, hcov⟩ :=
    countably_rectifiable_c1_cover P n M hM.countablyRectifiable
  choose KΦ hKΦ using hΦlip
  have hΦd : ∀ j w, HasFDerivAt (Φ j) (fderiv ℝ (Φ j) w) w := fun j w =>
    ((hΦ j).differentiable one_ne_zero w).hasFDerivAt
  obtain ⟨L, hLm, hL0, hLc⟩ :=
    measurable_chart_differential P Q n Φ Ω f hΩ hΦ hΦanti
  refine ⟨L, ?_, hLm.aestronglyMeasurable, ?_⟩
  · have h₁ : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), x ∈ ⋃ j, Φ j '' Ω j := by
      rw [ae_restrict_iff'₀ hM.nullMeasurableSet, ae_iff]
      exact measure_mono_null (fun x hx => not_imp.1 hx) hcov
    have h₂ : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), ∀ j,
        x ∉ Φ j '' {w | w ∈ Ω j ∧ Φ j w ∈ U ∧ ¬ DifferentiableAt ℝ (f ∘ Φ j) w} :=
      ae_restrict_of_ae (ae_all_iff.2 fun j => measure_eq_zero_iff_ae_notMem.1
        (chart_nondiff_image_null P Q n U f (Φ j) (Ω j) (KΦ j) hU hf (hΩ j)
          (hKΦ j)))
    have h₃ : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), ∀ j, ∀ w ∈ Ω j, Φ j w = x →
        HasWeightedApproximateTangentSpaceAt n M θ x
          (LinearMap.range (fderiv ℝ (Φ j) w).toLinearMap) := by
      refine ae_all_iff.2 fun j => ?_
      have h := weighted_tangent_on_c1_chart P n U M θ (Φ j) (Ω j) hU hM.subset
        hM.nullMeasurableSet hM.pos hM.integrableOn (hΩ j) (hΦ j) (hΦanti j)
      rw [ae_iff] at h ⊢
      rw [Measure.restrict_apply₀' hM.nullMeasurableSet]
      refine measure_mono_null ?_
        (nonpos_iff_eq_zero.1 ((Measure.le_restrict_apply _ _).trans h.le))
      intro x hx
      refine ⟨hx.1, hx.2, ?_⟩
      by_contra hxS
      exact hx.1 fun w hw hwx => (hxS ⟨w, hw, hwx⟩).elim
    filter_upwards [h₁, h₂, h₃, ae_restrict_mem₀ hM.nullMeasurableSet] with x hx₁ hx₂ hx₃ hxM
    intro Tx hTx v hv
    obtain ⟨j, w, hwΩ, hwx, hLs, -⟩ := hLc x hx₁
    have hxU : x ∈ U := hM.subset hxM
    rw [hTx.unique (hM.pos x hxM).ne' (hx₃ j w hwΩ hwx)] at hv
    obtain ⟨s, rfl⟩ := hv
    have hd : DifferentiableAt ℝ (f ∘ Φ j) w := by
      by_contra hnd
      exact hx₂ j ⟨w, ⟨hwΩ, by rw [hwx]; exact hxU, hnd⟩, hwx⟩
    obtain ⟨C, ρ, hρ, hCρ⟩ := exists_uniform_lipschitz_near_compact P Q U {x} f hU hf
      isCompact_singleton (singleton_subset_iff.2 hxU)
    have hlip : LipschitzOnWith C f (ball (Φ j w) ρ) := by
      rw [hwx]
      exact (hCρ x (mem_singleton x)).2
    have hDD := (chart_directional_deriv P Q n f (Φ j) w _ _ C ρ hρ hlip
      (hΦd j w) hd.hasFDerivAt s).1
    rw [hwx] at hDD
    rw [ContinuousLinearMap.coe_coe, hLs s]
    exact hDD
  · intro K hK hKU
    obtain ⟨C, ρ, hρ, hCρ⟩ :=
      exists_uniform_lipschitz_near_compact P Q U K f hU hf hK hKU
    refine ⟨(C : ℝ), fun x hx => ?_⟩
    by_cases hx₁ : x ∈ ⋃ j, Φ j '' Ω j
    · obtain ⟨j, w, hwΩ, hwx, -, hLv⟩ := hLc x hx₁
      have hlip : LipschitzOnWith C f (ball (Φ j w) ρ) := by
        rw [hwx]
        exact (hCρ x hx.2).2
      refine ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg fun v => ?_
      obtain ⟨s, hs, hLvs⟩ := hLv v
      rw [hLvs]
      by_cases hd : DifferentiableAt ℝ (f ∘ Φ j) w
      · calc ‖fderiv ℝ (f ∘ Φ j) w s‖ ≤ C * ‖fderiv ℝ (Φ j) w s‖ :=
              (chart_directional_deriv P Q n f (Φ j) w _ _ C ρ hρ hlip
                (hΦd j w) hd.hasFDerivAt s).2
          _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_left hs C.coe_nonneg
      · rw [fderiv_zero_of_not_differentiableAt hd, _root_.zero_apply, norm_zero]
        positivity
    · rw [hL0 x hx₁, norm_zero]
      exact C.coe_nonneg

theorem current_of_dominated_density :
    ∀ (P Q n : ℕ) (V : Set (EuclideanSpace ℝ (Fin Q))) (μ : Measure (EuclideanSpace ℝ (Fin P))) (g : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (w : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin Q)) n), AEMeasurable g μ → AEStronglyMeasurable w μ → (∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → K ⊆ V → ∃ h : EuclideanSpace ℝ (Fin P) → ℝ, Integrable h μ ∧ ∀ᵐ x ∂μ, g x ∈ K → ‖w x‖ ≤ h x) → ∃ S : CurrentOn V n, ∀ ω : TestFormOn V n, S ω = ∫ x, w x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) (g x)) ∂μ := by
  intro P Q n V μ g w hg hw hdom
  have hmeas : ∀ η : EuclideanSpace ℝ (Fin Q) → Covector (EuclideanSpace ℝ (Fin Q)) n, Continuous η →
      AEStronglyMeasurable (fun x => w x (η (g x))) μ := by
    intro η hη
    have hηg : AEStronglyMeasurable (fun x => η (g x)) μ :=
      hη.comp_aestronglyMeasurable hg.aestronglyMeasurable
    have hev : Continuous (Function.uncurry
        fun (φ : NVector (EuclideanSpace ℝ (Fin Q)) n) (v : Covector (EuclideanSpace ℝ (Fin Q)) n) => φ v) :=
      continuous_fst.clm_apply continuous_snd
    exact hev.comp_aestronglyMeasurable₂ hw hηg
  have hkey : ∀ (η : EuclideanSpace ℝ (Fin Q) → Covector (EuclideanSpace ℝ (Fin Q)) n) (K : Set (EuclideanSpace ℝ (Fin Q))) (h : EuclideanSpace ℝ (Fin P) → ℝ) (B : ℝ),
      Continuous η → tsupport η ⊆ K → Integrable h μ → (∀ᵐ x ∂μ, g x ∈ K → ‖w x‖ ≤ h x) →
      (∀ y, ‖η y‖ ≤ B) →
      Integrable (fun x => w x (η (g x))) μ ∧
        ‖∫ x, w x (η (g x)) ∂μ‖ ≤ B * ∫ x, ‖h x‖ ∂μ := by
    intro η K h B hη hK hh hwh hB
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    have hbound : ∀ᵐ x ∂μ, ‖w x (η (g x))‖ ≤ B * ‖h x‖ := by
      filter_upwards [hwh] with x hx
      by_cases hgx : g x ∈ K
      · calc ‖w x (η (g x))‖ ≤ ‖w x‖ * ‖η (g x)‖ := (w x).le_opNorm _
          _ ≤ ‖h x‖ * B :=
            mul_le_mul ((hx hgx).trans (Real.le_norm_self _)) (hB _) (norm_nonneg _)
              (norm_nonneg _)
          _ = B * ‖h x‖ := mul_comm _ _
      · rw [image_eq_zero_of_notMem_tsupport fun hx' => hgx (hK hx'), map_zero, norm_zero]
        exact mul_nonneg hB0 (norm_nonneg _)
    have hint : Integrable (fun x => B * ‖h x‖) μ := hh.norm.const_mul B
    refine ⟨hint.mono' (hmeas η hη) hbound, ?_⟩
    calc ‖∫ x, w x (η (g x)) ∂μ‖ ≤ ∫ x, B * ‖h x‖ ∂μ := norm_integral_le_of_norm_le hint hbound
      _ = B * ∫ x, ‖h x‖ ∂μ := integral_const_mul B _
  have hintω : ∀ ω : TestFormOn V n,
      Integrable (fun x => w x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) (g x))) μ := by
    intro ω
    have hcont : Continuous (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) := ContDiff.continuous ω.property.1.1
    have hcs : HasCompactSupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) := ω.property.1.2
    obtain ⟨h, hh, hwh⟩ := hdom (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n)) hcs ω.property.2
    obtain ⟨B, hB⟩ := hcont.bounded_above_of_compact_support hcs
    exact (hkey _ _ h B hcont subset_rfl hh hwh hB).1
  let S₀ : TestFormOn V n →ₗ[ℝ] ℝ :=
    { toFun := fun ω => ∫ x, w x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) (g x)) ∂μ
      map_add' := by
        intro ω₁ ω₂
        simp only [Submodule.coe_add, Pi.add_apply, map_add]
        exact integral_add (hintω ω₁) (hintω ω₂)
      map_smul' := by
        intro c ω
        simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul c _ }
  refine ⟨⟨S₀, ?_⟩, fun ω => rfl⟩
  intro ωs hconv
  obtain ⟨K, hKc, hKV, hsupp, -, hunif⟩ := hconv
  obtain ⟨h, hh, hwh⟩ := hdom K hKc hKV
  set I := ∫ x, ‖h x‖ ∂μ
  have hI0 : 0 ≤ I := integral_nonneg fun x => norm_nonneg _
  have h0 := Metric.tendstoUniformlyOn_iff.1 (hunif 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (I + 1) := div_pos hε (by linarith)
  filter_upwards [h0 _ hδ] with j hj
  have hBj : ∀ y, ‖(ωs j : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) y‖ ≤ ε / (I + 1) := by
    intro y
    by_cases hy : y ∈ K
    · have h1 := hj y hy
      have h2 : iteratedFDeriv ℝ 0 ((0 : TestFormOn V n) : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) y = 0 := by
        rw [← norm_eq_zero, norm_iteratedFDeriv_zero]
        simp
      rw [h2, dist_zero_left, norm_iteratedFDeriv_zero] at h1
      exact h1.le
    · rw [image_eq_zero_of_notMem_tsupport fun hy' => hy (hsupp j hy'), norm_zero]
      exact hδ.le
  have hcont : Continuous (ωs j : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) :=
    ContDiff.continuous (ωs j).property.1.1
  have hle := (hkey _ K h _ hcont (hsupp j) hh hwh hBj).2
  rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
  refine lt_of_le_of_lt hle ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  nlinarith

private theorem density_aestronglyMeasurable : ∀ (P Q n : ℕ) (U M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n) (L : EuclideanSpace ℝ (Fin P) → (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q))), IsOpen U → IsRectifiableTriple U n M θ ξ → AEStronglyMeasurable L ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) → AEStronglyMeasurable (fun x => θ x • nVectorPushforward n (L x) (ξ x)) ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) := by
  intro P Q n U M θ ξ L hU hT hL
  have hloc : LocallyIntegrableOn θ M (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := by
    intro x hx
    obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU (hT.subset hx)
    exact ⟨M ∩ K, inter_mem_nhdsWithin M (mem_interior_iff_mem_nhds.mp hxK),
      hT.integrableOn K hK hKU⟩
  have hθ : AEStronglyMeasurable θ ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) :=
    hloc.aestronglyMeasurable
  have hΦ : Continuous fun p : (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q)) × NVector (EuclideanSpace ℝ (Fin P)) n =>
      nVectorPushforward n p.1 p.2 :=
    continuous_snd.clm_comp
      (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp continuous_fst)
  exact hθ.smul (hΦ.comp_aestronglyMeasurable (hL.prodMk hT.aestronglyMeasurable))

private theorem density_dominated : ∀ (P Q n : ℕ) (U Z M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (L : EuclideanSpace ℝ (Fin P) → (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q))) (K : Set (EuclideanSpace ℝ (Fin Q))), IsRectifiableTriple U n M θ ξ → Z ⊆ U → (μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) (M \ Z) = 0 → IsCompact (f ⁻¹' K ∩ Z) → (∃ C : ℝ, ∀ x ∈ M ∩ (f ⁻¹' K ∩ Z), ‖L x‖ ≤ C) → ∃ h : EuclideanSpace ℝ (Fin P) → ℝ, Integrable h ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) ∧ ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), f x ∈ K → ‖θ x • nVectorPushforward n (L x) (ξ x)‖ ≤ h x := by
  rintro P Q n U Z M θ ξ f L K hR hZU hMZ hK ⟨C, hC⟩
  have hpush : ∀ (A : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q)) (v : NVector (EuclideanSpace ℝ (Fin P)) n),
      ‖nVectorPushforward n A v‖ ≤ ‖A‖ ^ n * ‖v‖ := by
    intro A v
    let cp : Covector (EuclideanSpace ℝ (Fin Q)) n →L[ℝ] Covector (EuclideanSpace ℝ (Fin P)) n :=
      ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin n) (F := ℝ) A
    have hA : ‖cp‖ ≤ ‖A‖ ^ n := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun β => ?_
      simpa [cp, Fintype.card_fin, mul_comm] using
        ContinuousAlternatingMap.norm_compContinuousLinearMap_le β A
    calc ‖nVectorPushforward n A v‖ = ‖v.comp cp‖ := rfl
      _ ≤ ‖v‖ * ‖cp‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖v‖ * ‖A‖ ^ n := by gcongr
      _ = ‖A‖ ^ n * ‖v‖ := mul_comm _ _
  have hξ : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), ‖ξ x‖ ≤ 1 := by
    filter_upwards [hR.orients] with x hx
    obtain ⟨τ, hτ, -, hx⟩ := hx
    have hs : ‖simpleNVector τ‖ ≤ 1 :=
      calc ‖simpleNVector τ‖ ≤ ∏ i, ‖τ i‖ :=
            LinearMap.mkContinuous_norm_le _ (Finset.prod_nonneg fun i _ => norm_nonneg _) _
        _ = 1 := Finset.prod_eq_one fun i _ => hτ.1 i
    rcases hx with hx | hx
    · rw [hx]
      exact hs
    · rw [hx, norm_neg (simpleNVector τ)]
      exact hs
  have hM : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), x ∈ M :=
    ae_restrict_mem₀ hR.nullMeasurableSet
  have hZ : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), x ∈ Z := by
    rw [ae_iff, Measure.restrict_apply₀' hR.nullMeasurableSet]
    have hset : {a | ¬a ∈ Z} ∩ M = M \ Z := by
      ext a
      simp [and_comm]
    rw [hset, hMZ]
  have hKm : MeasurableSet (f ⁻¹' K ∩ Z) := hK.isClosed.measurableSet
  have hθK : IntegrableOn (fun x => C ^ n * θ x) (f ⁻¹' K ∩ Z)
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) := by
    rw [IntegrableOn, Measure.restrict_restrict hKm, inter_comm]
    exact (hR.integrableOn _ hK fun x hx => hZU hx.2).const_mul _
  refine ⟨(f ⁻¹' K ∩ Z).indicator fun x => C ^ n * θ x, hθK.integrable_indicator hKm, ?_⟩
  filter_upwards [hξ, hM, hZ] with x hξx hxM hxZ hfx
  have hxK : x ∈ f ⁻¹' K ∩ Z := ⟨hfx, hxZ⟩
  have hLC : ‖L x‖ ≤ C := hC x ⟨hxM, hxK⟩
  have hθx : 0 < θ x := hR.pos x hxM
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hLC
  rw [indicator_of_mem hxK]
  calc ‖θ x • nVectorPushforward n (L x) (ξ x)‖
      = ‖θ x‖ * ‖nVectorPushforward n (L x) (ξ x)‖ :=
        (NormedSpace.toNormSMulClass).norm_smul (θ x) (nVectorPushforward n (L x) (ξ x))
    _ = θ x * ‖nVectorPushforward n (L x) (ξ x)‖ := by
        rw [Real.norm_eq_abs, abs_of_pos hθx]
    _ ≤ θ x * (‖L x‖ ^ n * ‖ξ x‖) := by
        gcongr
        exact hpush _ _
    _ ≤ θ x * (C ^ n * 1) := by gcongr
    _ = C ^ n * θ x := by ring

private theorem pushforward_is_current : ∀ (P Q n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (V : Set (EuclideanSpace ℝ (Fin Q))), IsOpen U → IsOpen V → ∀ (T : CurrentOn U n) (M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (L : EuclideanSpace ℝ (Fin P) → (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q))), IsRectifiableTriple U n M θ ξ → (∀ ω : TestFormOn U n, T ω = rectifiableCurrentIntegral n M θ ξ ω) → ContinuousOn f U → (∀ K, IsCompact K → K ⊆ V → IsCompact (f ⁻¹' K ∩ T.support)) → AEStronglyMeasurable L ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) → (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → ∃ C : ℝ, ∀ x ∈ M ∩ K, ‖L x‖ ≤ C) → ∃ S : CurrentOn V n, ∀ ω : TestFormOn V n, S ω = ∫ x in M, θ x * nVectorPushforward n (L x) (ξ x) ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) (f x)) ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin P))) := by
  intro P Q n U V hU hV T M θ ξ f L hT hTrep hf hprop hLm hLb
  have hnull := rectifiable_support_null P n U T M θ ξ hT hTrep
  have hfm : AEMeasurable f ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) :=
    (hf.aemeasurable hU.measurableSet).mono_set hT.subset
  have hwm := density_aestronglyMeasurable P Q n U M θ ξ L hU hT hLm
  have hdom : ∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → K ⊆ V → ∃ h : EuclideanSpace ℝ (Fin P) → ℝ,
      Integrable h ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) ∧
        ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), f x ∈ K →
          ‖θ x • nVectorPushforward n (L x) (ξ x)‖ ≤ h x := fun K hK hKV =>
    density_dominated P Q n U T.support M θ ξ f L K hT
      T.support_subset_domain hnull (hprop K hK hKV)
      (hLb _ (hprop K hK hKV) (inter_subset_right.trans T.support_subset_domain))
  obtain ⟨S, hS⟩ := current_of_dominated_density P Q n V
    ((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M) f
    (fun x => θ x • nVectorPushforward n (L x) (ξ x)) hfm hwm hdom
  exact ⟨S, hS⟩

theorem lipschitz_pushforward_isIntegerMultiplicity : ∀ (P Q n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (V : Set (EuclideanSpace ℝ (Fin Q))),
      IsOpen U → IsOpen V → ∀ (T : CurrentOn U n) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)),
      T.IsIntegerMultiplicity → LocallyLipschitzOn U f → MapsTo f U V →
      (∀ K, IsCompact K → K ⊆ V → IsCompact (f ⁻¹' K ∩ T.support)) →
      ∃ S : CurrentOn V n, T.IsLipschitzPushforward f S ∧ S.IsIntegerMultiplicity := by
  intro P Q n U V hU hV T f hT hf hfUV hproper
  obtain ⟨M, θ, ξ, hMθξ, hθ, hTrep⟩ := hT
  obtain ⟨L, hLderiv, hLmeas, hLbdd⟩ :=
    tangential_differential_exists P Q n U M θ ξ f hU hMθξ hf
  obtain ⟨S, hS⟩ := pushforward_is_current P Q n U V hU hV T M θ ξ f L hMθξ hTrep
    hf.continuousOn hproper hLmeas hLbdd
  exact ⟨S, ⟨M, θ, ξ, L, hMθξ, hTrep, hLderiv, hS⟩,
    pushforward_integrality P Q n U V hU hV T M θ ξ f L S hMθξ hθ hTrep hf hfUV
      hproper hLderiv hLmeas hS⟩

end

end DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz
