/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.Calculus.ContDiff.Lipschitz
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.RectifiableAreaFormula
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.BesicovitchFederer
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.SubmanifoldCover

@[expose] public section

open Filter MeasureTheory Module Set
open scoped CompactlySupported ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

noncomputable def coordinateProjection {N : ℕ} (J : Finset (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (Submodule.span ℝ ((fun j ↦ EuclideanSpace.single j (1 : ℝ)) '' (J : Set (Fin N)))).starProjection

private theorem exists_nhds_antilipschitz_of_hasStrictFDerivAt_injective : ∀ (n p : ℕ)
    (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p)) (u₀ : EuclideanSpace ℝ (Fin n)),
    HasStrictFDerivAt Φ A u₀ → Function.Injective A → ∃ s ∈ 𝓝 u₀, ∃ K : ℝ≥0, ∀ x ∈ s, ∀ y ∈ s,
      ‖x - y‖ ≤ K * ‖Φ x - Φ y‖ := by
  intro n p Φ A u₀ hΦ hA
  obtain ⟨K₀, hK₀, hAK₀⟩ :=
    LinearMap.exists_antilipschitzWith (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
      (LinearMap.ker_eq_bot.mpr hA)
  have hK₀' : (0 : ℝ) < K₀ := hK₀
  have h1 (v : EuclideanSpace ℝ (Fin n)) : ‖v‖ ≤ K₀ * ‖A v‖ := by
    simpa [dist_eq_norm] using hAK₀.le_mul_dist v 0
  obtain ⟨s, hs, hΦs⟩ := hΦ.approximates_deriv_on_nhds (c := (2 * K₀)⁻¹) (Or.inr (by positivity))
  refine ⟨s, hs, 2 * K₀, fun x hx y hy ↦ ?_⟩
  have h2 : ‖Φ x - Φ y - A (x - y)‖ ≤ (2 * K₀ : ℝ)⁻¹ * ‖x - y‖ := by
    exact_mod_cast hΦs x hx y hy
  have h3 : ‖A (x - y)‖ ≤ ‖Φ x - Φ y‖ + ‖Φ x - Φ y - A (x - y)‖ := by
    calc ‖A (x - y)‖ = ‖(Φ x - Φ y) - (Φ x - Φ y - A (x - y))‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  have h4 : ‖x - y‖ ≤ K₀ * ‖Φ x - Φ y‖ + ‖x - y‖ / 2 :=
    calc ‖x - y‖ ≤ K₀ * ‖A (x - y)‖ := h1 (x - y)
      _ ≤ K₀ * (‖Φ x - Φ y‖ + (2 * K₀ : ℝ)⁻¹ * ‖x - y‖) := by gcongr; linarith
      _ = K₀ * ‖Φ x - Φ y‖ + ‖x - y‖ / 2 := by field_simp
  push_cast
  linarith

private theorem volume_le_mul_euclideanHausdorffMeasure_image_of_antilipschitzOn : ∀ (n p : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (S : Set (EuclideanSpace ℝ (Fin n)))
    (K : ℝ≥0), (∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ K * ‖f x - f y‖) →
    volume S ≤ (K : ℝ≥0∞) ^ n * μHE[n] (f '' S) := by
  intro n p f S K hf
  have hg : AntilipschitzWith K (S.domRestrict f) :=
    AntilipschitzWith.of_le_mul_dist fun a b => by
      simpa only [Subtype.dist_eq, dist_eq_norm, domRestrict_apply] using hf a a.2 b b.2
  have h3 := hg.le_hausdorffMeasure_image (Nat.cast_nonneg n) univ
  rw [image_univ, range_domRestrict, ENNReal.rpow_natCast] at h3
  have h4 := isometry_subtype_coe.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg n))
    (univ : Set S)
  rw [image_univ, Subtype.range_coe] at h4
  rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume, Measure.euclideanHausdorffMeasure_def,
    Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, Measure.smul_apply, h4,
    ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_left_comm]
  gcongr

private theorem exists_coordinateProjection_injOn :
    ∀ (N n : ℕ) (L : Submodule ℝ (EuclideanSpace ℝ (Fin N))), finrank ℝ L = n →
      ∃ J : Finset (Fin N), J.card = n ∧
        Set.InjOn (coordinateProjection J) (L : Set (EuclideanSpace ℝ (Fin N))) := by
  intro N n L hL
  have hcoord : ∀ (J : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin N)), ∀ i ∈ J,
      coordinateProjection J x i = x i := by
    intro J x i hi
    have hmem : EuclideanSpace.single i (1 : ℝ) ∈
        Submodule.span ℝ ((fun j ↦ EuclideanSpace.single j (1 : ℝ)) '' (J : Set (Fin N))) :=
      Submodule.subset_span ⟨i, hi, rfl⟩
    have h := Submodule.starProjection_inner_eq_zero x _ hmem
    rw [inner_sub_left, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right,
      one_mul, one_mul, conj_trivial, conj_trivial, sub_eq_zero] at h
    exact h.symm
  let φ : Fin N → Module.Dual ℝ L := fun j ↦ (EuclideanSpace.projₗ j).comp L.subtype
  have hspan : Submodule.span ℝ (Set.range φ) = ⊤ := by
    refine Submodule.span_eq_top_of_ne_zero fun z hz ↦ ?_
    obtain ⟨j, hj⟩ : ∃ j, (z : EuclideanSpace ℝ (Fin N)) j ≠ 0 := by
      by_contra! h
      exact hz (Subtype.ext (PiLp.ext h))
    exact ⟨φ j, Set.mem_range_self j, hj⟩
  obtain ⟨f, hf_mem, hf_span, hf_indep⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range φ)
  choose j hj using hf_mem
  have hj_inj : Function.Injective j := fun a b hab ↦
    hf_indep.injective (by rw [← hj a, ← hj b, hab])
  have hcard : finrank ℝ (Submodule.span ℝ (Set.range φ)) = n := by
    rw [hspan, finrank_top, Subspace.dual_finrank_eq, hL]
  have hzero : ∀ z : L, (∀ i, (z : EuclideanSpace ℝ (Fin N)) (j i) = 0) → z = 0 := by
    intro z hz
    refine (Module.forall_dual_apply_eq_zero_iff ℝ z).mp fun g ↦ ?_
    have hle : Submodule.span ℝ (Set.range f) ≤ LinearMap.ker (Module.Dual.eval ℝ L z) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, Module.Dual.eval_apply, ← hj i]
      exact hz i
    have hg : g ∈ Submodule.span ℝ (Set.range f) := by
      rw [hf_span, hspan]
      exact Submodule.mem_top
    simpa using hle hg
  refine ⟨Finset.univ.image j, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hj_inj, Finset.card_univ, Fintype.card_fin, hcard]
  · intro x hx y hy hxy
    have hsel : ∀ i, (x - y) (j i) = 0 := fun i ↦ by
      have hi : j i ∈ Finset.univ.image j := Finset.mem_image_of_mem j (Finset.mem_univ i)
      rw [PiLp.sub_apply, ← hcoord _ x (j i) hi, ← hcoord _ y (j i) hi, hxy, sub_self]
    exact sub_eq_zero.mp (congrArg Subtype.val (hzero ⟨x - y, L.sub_mem hx hy⟩ hsel))

private theorem exists_coordinateProjection_image_pos_of_volume_pos :
    ∀ (n ℓ : ℕ) (V T : Set (EuclideanSpace ℝ (Fin n)))
      (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ))), IsOpen V →
      ContDiffOn ℝ 1 ψ V → (∀ u ∈ V, Function.Injective (fderiv ℝ ψ u)) → T ⊆ V →
      0 < volume T → ∃ J : Finset (Fin (n + ℓ)), J.card = n ∧
        0 < μHE[n] (coordinateProjection J '' (ψ '' T)) := by
  intro n ℓ V T ψ hV hψ hDψ hTV hT
  obtain ⟨u₀, hu₀, hdens⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure hT.ne'
  set D := fderiv ℝ ψ u₀
  have hD : Function.Injective D := hDψ u₀ (hTV hu₀)
  obtain ⟨J, hJ, hJinj⟩ := exists_coordinateProjection_injOn (n + ℓ) n
    (LinearMap.range (D : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))))
    (by rw [LinearMap.finrank_range_of_inj
      (f := (D : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))) hD,
      finrank_euclideanSpace_fin])
  set A := (coordinateProjection J).comp D
  have hA : Function.Injective A := fun v w hvw ↦
    hD (hJinj (LinearMap.mem_range_self _ v) (LinearMap.mem_range_self _ w) hvw)
  have hΦ : HasStrictFDerivAt (coordinateProjection J ∘ ψ) A u₀ :=
    (coordinateProjection J).hasStrictFDerivAt.comp u₀
      ((hψ.contDiffAt (hV.mem_nhds (hTV hu₀))).hasStrictFDerivAt one_ne_zero)
  obtain ⟨s, hs, K, hK⟩ := exists_nhds_antilipschitz_of_hasStrictFDerivAt_injective
    n (n + ℓ) (coordinateProjection J ∘ ψ) A u₀ hΦ hA
  have hbound := volume_le_mul_euclideanHausdorffMeasure_image_of_antilipschitzOn
    n (n + ℓ) (coordinateProjection J ∘ ψ) (T ∩ s) K fun x hx y hy ↦ hK x hx.2 y hy.2
  have himage : μHE[n] ((coordinateProjection J ∘ ψ) '' (T ∩ s)) ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hbound
    exact (hdens _ (inter_mem_nhdsWithin T hs)).ne' (nonpos_iff_eq_zero.mp hbound)
  refine ⟨J, hJ, (pos_iff_ne_zero.mpr himage).trans_le (measure_mono ?_)⟩
  rw [Set.image_comp]
  exact Set.image_mono (Set.image_mono Set.inter_subset_left)

theorem purelyUnrectifiable_of_coordinateProjection_image_null :
    ∀ (n ℓ : ℕ) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))),
      (∀ J : Finset (Fin (n + ℓ)), J.card = n → μHE[n] (coordinateProjection J '' S) = 0) →
      PurelyUnrectifiable n S := by
  intro n ℓ S hS R hRS hR
  obtain ⟨N₀, N, hN₀, hN, hRN⟩ := (countablyRectifiable_iff_submanifold_cover n ℓ R).1 hR
  have hRN_null : ∀ j, μHE[n] (R ∩ N j) = 0 := by
    intro j
    refine measure_null_of_locally_null _ fun x hx ↦ ?_
    obtain ⟨V, W, ψ, hxW, hV, hW, hψ, -, himage, -, hD⟩ := (hN j).2 x hx.2
    refine ⟨R ∩ N j ∩ W, inter_mem_nhdsWithin _ (hW.mem_nhds hxW), ?_⟩
    have hψ1 : ContDiffOn ℝ 1 ψ V := hψ
    have hTV : V ∩ ψ ⁻¹' R ⊆ V := inter_subset_left
    have hsub : R ∩ N j ∩ W ⊆ ψ '' (V ∩ ψ ⁻¹' R) := by
      rw [image_inter_preimage, himage]
      exact fun z hz ↦ ⟨⟨hz.2, hz.1.2⟩, hz.1.1⟩
    refine measure_mono_null hsub ?_
    by_cases hT : volume (V ∩ ψ ⁻¹' R) = 0
    · refine AreaFormula.euclideanHausdorffMeasure_image_eq_zero_of_locallyLipschitzOn n (n + ℓ) n
        V (V ∩ ψ ⁻¹' R) ψ (hψ1.locallyLipschitzOn_of_isOpen hV) hTV ?_
      rwa [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    · obtain ⟨J, hJ, hpos⟩ := exists_coordinateProjection_image_pos_of_volume_pos n ℓ V
        (V ∩ ψ ⁻¹' R) ψ hV hψ1 hD hTV (pos_iff_ne_zero.2 hT)
      have hψS : ψ '' (V ∩ ψ ⁻¹' R) ⊆ S := (image_subset_iff.2 inter_subset_right).trans hRS
      exact absurd (measure_mono_null (image_mono hψS) (hS J hJ)) hpos.ne'
  have hnull : μHE[n] (N₀ ∪ ⋃ j, R ∩ N j) = 0 :=
    measure_union_null hN₀ (measure_iUnion_null hRN_null)
  refine measure_mono_null (fun x hx ↦ ?_) hnull
  rcases hRN hx with h | h
  · exact Or.inl h
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact Or.inr (mem_iUnion.2 ⟨j, hx, hj⟩)

theorem countablyRectifiable_of_projection_image_pos :
    ∀ (n ℓ : ℕ) (A : Set (EuclideanSpace ℝ (Fin (n + ℓ)))),
      (∃ Aj : ℕ → Set (EuclideanSpace ℝ (Fin (n + ℓ))), A = ⋃ j, Aj j ∧ ∀ j, μHE[n] (Aj j) < ∞) →
      (∀ B ⊆ A, 0 < μHE[n] B →
        ¬ ∀ᵐ P : EuclideanSpace ℝ (Fin (n + ℓ)) →L[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))
          ∂grassmannianMeasure (n + ℓ) n, μHE[n] (P '' B) = 0) →
      CountablyRectifiable n A := by
  rintro n ℓ A ⟨Aj, hAeq, hAj⟩ hpos
  obtain ⟨R, P, hRP, -, hR, hP⟩ :=
    rectifiable_purelyUnrectifiable_decomposition Aj hAeq.subset hAj
  have hPA : P ⊆ A := hRP ▸ subset_union_right
  have hPproj := besicovitch_federer_projection n ℓ P hP ⟨fun j ↦ P ∩ Aj j, ?_, fun j ↦ ?_⟩
  · have hP0 : μHE[n] P = 0 := by
      by_contra hne
      exact hpos P hPA (pos_iff_ne_zero.mpr hne) hPproj
    obtain ⟨M₀, hM₀, F, hF, hRcover⟩ := hR
    refine ⟨M₀ ∪ P, measure_union_null hM₀ hP0, F, hF, ?_⟩
    calc A = R ∪ P := hRP
      _ ⊆ (M₀ ∪ ⋃ j, range (F j)) ∪ P := union_subset_union_left P hRcover
      _ = M₀ ∪ P ∪ ⋃ j, range (F j) := union_right_comm _ _ _
  · rw [← inter_iUnion, ← hAeq, inter_eq_left.mpr hPA]
  · exact (measure_mono inter_subset_right).trans_lt (hAj j)

end DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
