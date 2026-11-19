/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.Basic
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.Lipschitz
public import DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.Basic

@[expose] public section

open Filter Function MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable

noncomputable section

variable {n ℓ : ℕ}

private theorem exists_lower_lipschitz_bound_near_injective_fderiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : EuclideanSpace ℝ (Fin n) → F) (w : EuclideanSpace ℝ (Fin n))
    (hf : DifferentiableAt ℝ f w) (hinj : Function.Injective (fderiv ℝ f w)) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ ≤ c →
      c * ‖u‖ ≤ ‖f (w + u) - f w‖ := by
  obtain ⟨K, hK, hKL⟩ :=
    (fderiv ℝ f w : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] F).exists_antilipschitzWith
      (LinearMap.ker_eq_bot.2 hinj)
  have hK' : (0 : ℝ) < K := hK
  have hm : ∀ u, (K : ℝ)⁻¹ * ‖u‖ ≤ ‖fderiv ℝ f w u‖ := fun u ↦
    (inv_mul_le_iff₀ hK').2 (ZeroHomClass.bound_of_antilipschitz _ hKL u)
  have hm2 : 0 < (K : ℝ)⁻¹ / 2 := half_pos (inv_pos.2 hK')
  obtain ⟨r, hr, hfr⟩ := Metric.eventually_nhds_iff.1
    ((hasFDerivAt_iff_isLittleO_nhds_zero.1 hf.hasFDerivAt).bound hm2)
  refine ⟨min ((K : ℝ)⁻¹ / 2) (r / 2), lt_min hm2 (half_pos hr), fun u hu ↦ ?_⟩
  have hur : dist u 0 < r := by
    rw [dist_zero_right]
    exact hu.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr))
  have h2 : ‖f (w + u) - f w - fderiv ℝ f w u‖ ≤ (K : ℝ)⁻¹ / 2 * ‖u‖ := hfr hur
  have h3 : ‖fderiv ℝ f w u‖ ≤ ‖f (w + u) - f w‖ +
      ‖f (w + u) - f w - fderiv ℝ f w u‖ := by
    simpa only [sub_sub_cancel] using
      norm_sub_le (f (w + u) - f w) (f (w + u) - f w - fderiv ℝ f w u)
  calc min ((K : ℝ)⁻¹ / 2) (r / 2) * ‖u‖ ≤ (K : ℝ)⁻¹ / 2 * ‖u‖ :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg u)
    _ ≤ ‖f (w + u) - f w‖ := by linarith [hm u]

private theorem lower_lipschitz_cover_of_local_bound {F : Type*} [NormedAddCommGroup F]
    (f : EuclideanSpace ℝ (Fin n) → F) (R : Set (EuclideanSpace ℝ (Fin n)))
    (hf : Continuous f) (hR : MeasurableSet R)
    (hloc : ∀ w ∈ R, ∃ c : ℝ, 0 < c ∧ ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ ≤ c →
      c * ‖u‖ ≤ ‖f (w + u) - f w‖) :
    ∃ T : ℕ → Set (EuclideanSpace ℝ (Fin n)),
      R ⊆ ⋃ p, T p ∧ ∀ p, MeasurableSet (T p) ∧ Bornology.IsBounded (T p) ∧ T p ⊆ R ∧
        ∃ c : ℝ, 0 < c ∧ ∀ v ∈ T p, ∀ w ∈ T p, c * ‖v - w‖ ≤ ‖f v - f w‖ := by
  obtain ⟨r, hr, hrc⟩ : ∃ r : ℕ → ℝ, (∀ k, 0 < r k) ∧ ∀ c : ℝ, 0 < c → ∃ k, r k < c :=
    ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun _ ↦ Nat.one_div_pos_of_nat, fun _ hc ↦ exists_nat_one_div_lt hc⟩
  obtain ⟨G, hG, hGmem⟩ : ∃ G : ℕ → Set (EuclideanSpace ℝ (Fin n)), (∀ k, IsClosed (G k)) ∧
      ∀ k w, w ∈ G k ↔ ∀ u, ‖u‖ ≤ r k → r k * ‖u‖ ≤ ‖f (w + u) - f w‖ :=
    ⟨fun k ↦ ⋂ u ∈ closedBall 0 (r k), {w | r k * ‖u‖ ≤ ‖f (w + u) - f w‖},
      fun k ↦ isClosed_biInter fun u _ ↦ isClosed_le continuous_const
        ((hf.comp (continuous_id.add continuous_const)).sub hf).norm,
      fun k w ↦ by simp only [mem_iInter₂, mem_closedBall_zero_iff, mem_ofPred_eq]⟩
  have hRG : ∀ w ∈ R, ∃ k, w ∈ G k := fun w hw ↦ by
    obtain ⟨c, hc, hcw⟩ := hloc w hw
    obtain ⟨k, hk⟩ := hrc c hc
    exact ⟨k, (hGmem k w).2 fun u hu ↦
      (mul_le_mul_of_nonneg_right hk.le (norm_nonneg u)).trans (hcw u (hu.trans hk.le))⟩
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin n))
  refine ⟨fun p ↦ R ∩ G p.unpair.1 ∩ closedBall (q p.unpair.2) (r p.unpair.1 / 2), ?_,
    fun p ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · intro w hw
    obtain ⟨k, hk⟩ := hRG w hw
    obtain ⟨m, hm⟩ := hq.exists_dist_lt w (half_pos (hr k))
    refine mem_iUnion.2 ⟨Nat.pair k m, ?_⟩
    rw [Nat.unpair_pair]
    exact ⟨⟨hw, hk⟩, mem_closedBall.2 hm.le⟩
  · exact (hR.inter (hG _).measurableSet).inter measurableSet_closedBall
  · exact isBounded_closedBall.subset inter_subset_right
  · exact inter_subset_left.trans inter_subset_left
  · refine ⟨r p.unpair.1, hr _, fun v hv w hw ↦ ?_⟩
    have hvw : ‖v - w‖ ≤ r p.unpair.1 := by
      rw [← dist_eq_norm]
      calc dist v w ≤ dist v (q p.unpair.2) + dist w (q p.unpair.2) := dist_triangle_right _ _ _
        _ ≤ r p.unpair.1 / 2 + r p.unpair.1 / 2 :=
          add_le_add (mem_closedBall.1 hv.2) (mem_closedBall.1 hw.2)
        _ = r p.unpair.1 := add_halves _
    simpa only [add_sub_cancel] using (hGmem _ w).1 hw.1.2 (v - w) hvw

private theorem regular_set_lower_lipschitz_cover
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ))) (hf : Continuous f) :
    ∃ T : ℕ → Set (EuclideanSpace ℝ (Fin n)),
      {w | DifferentiableAt ℝ f w ∧ Function.Injective (fderiv ℝ f w)} ⊆ ⋃ p, T p ∧
      ∀ p, MeasurableSet (T p) ∧ Bornology.IsBounded (T p) ∧
        (∀ w ∈ T p, DifferentiableAt ℝ f w ∧ Function.Injective (fderiv ℝ f w)) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ v ∈ T p, ∀ w ∈ T p, c * ‖v - w‖ ≤ ‖f v - f w‖ := by
  obtain ⟨T, hRT, hT⟩ := lower_lipschitz_cover_of_local_bound f
    {w | DifferentiableAt ℝ f w ∧ Function.Injective (fderiv ℝ f w)} hf
    (AreaFormula.measurableSet_regularSet f)
    (fun w hw ↦ exists_lower_lipschitz_bound_near_injective_fderiv f w hw.1 hw.2)
  refine ⟨T, hRT, fun p ↦ ?_⟩
  obtain ⟨hmeas, hbdd, hsub, hlower⟩ := hT p
  exact ⟨hmeas, hbdd, fun w hw ↦ hsub hw, hlower⟩

theorem exists_compact_continuousOn_exhaustion {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → Y)
    (hA : NullMeasurableSet A μ) (hAfin : μ A ≠ ⊤)
    (hg : AEStronglyMeasurable g (μ.restrict A)) :
    ∃ K : ℕ → Set (EuclideanSpace ℝ (Fin n)),
      (∀ k, IsCompact (K k) ∧ K k ⊆ A ∧ ContinuousOn g (K k)) ∧ μ (A \ ⋃ k, K k) = 0 := by
  obtain ⟨A', hA'A, hA'm, hA'eq⟩ := hA.exists_measurable_subset_ae_eq
  have hAA' : μ (A \ A') = 0 := (ae_eq_set.1 hA'eq).2
  obtain ⟨g', hg'm, hgg'⟩ := hg.aemeasurable
  obtain ⟨S, hgS, hSm, hS0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgg')
  have hSA : μ (S ∩ A) = 0 := by rwa [Measure.restrict_apply hSm] at hS0
  set A'' := A' \ S
  have hA''m : MeasurableSet A'' := hA'm.diff hSm
  have hA''A : A'' ⊆ A := sdiff_subset.trans hA'A
  have hgA'' : ∀ y ∈ A'', g y = g' y := fun y hy ↦ by
    by_contra h
    exact hy.2 (hgS h)
  have hAA'' : μ (A \ A'') = 0 := by
    refine measure_mono_null (fun y ⟨hyA, hy⟩ ↦ ?_) (measure_union_null hAA' hSA)
    by_cases h : y ∈ A'
    · exact Or.inr ⟨by_contra fun hS ↦ hy ⟨h, hS⟩, hyA⟩
    · exact Or.inl ⟨hyA, h⟩
  set ν := μ.restrict A''
  have : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.2 (ne_top_of_le_ne_top hAfin (measure_mono hA''A))
  have hb := TopologicalSpace.isBasis_countableBasis Y
  have : Countable (TopologicalSpace.countableBasis Y) :=
    (TopologicalSpace.countable_countableBasis Y).to_subtype
  have key : ∀ ε : ℝ≥0∞, ε ≠ 0 →
      ∃ K, IsCompact K ∧ K ⊆ A'' ∧ ContinuousOn g' K ∧ μ (A'' \ K) < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.half_pos hε).ne'
      (TopologicalSpace.countableBasis Y)
    choose O hgO hO _ hOδ using fun U : TopologicalSpace.countableBasis Y ↦
      (hg'm (hb.isOpen U.2).measurableSet).exists_isOpen_sdiff_lt (μ := ν)
        (measure_ne_top _ _) (ENNReal.coe_ne_zero.2 (hδ U).ne')
    set B := ⋃ U, (O U \ g' ⁻¹' U)
    have hBm : MeasurableSet B :=
      MeasurableSet.iUnion fun U ↦ (hO U).measurableSet.diff (hg'm (hb.isOpen U.2).measurableSet)
    have hνB : ν B < ε / 2 :=
      calc ν B ≤ ∑' U, ν (O U \ g' ⁻¹' U) := measure_iUnion_le _
        _ ≤ ∑' U, (δ U : ℝ≥0∞) := ENNReal.tsum_le_tsum fun U ↦ (hOδ U).le
        _ < ε / 2 := hδε
    obtain ⟨K, hKAB, hK, hKε⟩ := (hA''m.diff hBm).exists_isCompact_sdiff_lt (μ := ν)
      (measure_ne_top _ _) (ENNReal.half_pos hε).ne'
    refine ⟨K, hK, hKAB.trans sdiff_subset, fun x _ ↦ ?_, ?_⟩
    · refine hb.nhds_hasBasis.tendsto_right_iff.2 fun U ⟨hUb, hxU⟩ ↦
        mem_nhdsWithin.2 ⟨O ⟨U, hUb⟩, hO _, hgO _ hxU, fun y ⟨hyO, hyK⟩ ↦ ?_⟩
      by_contra hyU
      exact (hKAB hyK).2 (mem_iUnion.2 ⟨⟨U, hUb⟩, hyO, hyU⟩)
    · calc μ (A'' \ K) = ν (A'' \ K) := (Measure.restrict_eq_self μ sdiff_subset).symm
        _ ≤ ν B + ν ((A'' \ B) \ K) :=
            (measure_mono (show A'' \ K ⊆ B ∪ ((A'' \ B) \ K) from fun y ⟨hyA, hyK⟩ ↦ by
              by_cases hyB : y ∈ B
              · exact Or.inl hyB
              · exact Or.inr ⟨⟨hyA, hyB⟩, hyK⟩)).trans (measure_union_le _ _)
        _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hνB hKε
        _ = ε := ENNReal.add_halves ε
  choose K hK hKA hKg hKε using fun k : ℕ ↦
    key (k : ℝ≥0∞)⁻¹ (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top k))
  refine ⟨K, fun k ↦ ⟨hK k, (hKA k).trans hA''A, (hKg k).congr fun y hy ↦ hgA'' y (hKA k hy)⟩, ?_⟩
  have hA''K : μ (A'' \ ⋃ k, K k) = 0 := by
    by_contra h
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt h
    exact lt_asymm hk
      ((measure_mono (sdiff_subset_sdiff_right (subset_iUnion K k))).trans_lt (hKε k))
  refine measure_mono_null (fun y ⟨hyA, hyK⟩ ↦ ?_) (measure_union_null hAA'' hA''K)
  by_cases h : y ∈ A''
  · exact Or.inr ⟨h, hyK⟩
  · exact Or.inl ⟨hyA, h⟩

private theorem lusin_compact_exhaustion_of_measurable {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    (n : ℕ) (g : EuclideanSpace ℝ (Fin n) → Y) (S : Set (EuclideanSpace ℝ (Fin n)))
    (hg : Measurable g) (hS : MeasurableSet S) (hSfin : volume S ≠ ⊤) :
    ∃ C : ℕ → Set (EuclideanSpace ℝ (Fin n)),
      (∀ j, IsCompact (C j) ∧ C j ⊆ S ∧ ContinuousOn g (C j)) ∧
        volume (S \ ⋃ j, C j) = 0 :=
  exists_compact_continuousOn_exhaustion (Y := Y) n volume S g hS.nullMeasurableSet hSfin
    hg.aestronglyMeasurable

private theorem lipschitz_range_piece_cover (f : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin (n + ℓ))) {K : ℝ≥0} (hf : LipschitzWith K f) :
    ∃ (Y : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
      (C : ℕ → Set (EuclideanSpace ℝ (Fin n))),
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) Y = 0 ∧
        Set.range f ⊆ Y ∪ ⋃ i, f '' C i ∧
      ∀ i, IsCompact (C i) ∧
        (∀ w ∈ C i, DifferentiableAt ℝ f w ∧ Function.Injective (fderiv ℝ f w)) ∧
        ContinuousOn (fderiv ℝ f) (C i) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ v ∈ C i, ∀ w ∈ C i, c * ‖v - w‖ ≤ ‖f v - f w‖ := by
  obtain ⟨T, hRT, hT⟩ := regular_set_lower_lipschitz_cover f hf.continuous
  choose D hD hDnull using fun p ↦
    lusin_compact_exhaustion_of_measurable n (fderiv ℝ f) (T p)
      (measurable_fderiv ℝ f) (hT p).1 (hT p).2.1.measure_lt_top.ne
  refine ⟨f '' (univ \ {w | DifferentiableAt ℝ f w ∧ Function.Injective (fderiv ℝ f w)}) ∪
      f '' ⋃ p, (T p \ ⋃ q, D p q), fun i ↦ D (Nat.unpair i).1 (Nat.unpair i).2, ?_, ?_,
      fun i ↦ ?_⟩
  · refine measure_union_null ?_ ?_
    · have h := AreaFormula.image_compl_regularSet_eq_zero hf univ
      rwa [finrank_euclideanSpace_fin] at h
    · have h := (hf.lipschitzOnWith (s := ⋃ p, (T p \ ⋃ q, D p q))).euclideanHausdorffMeasure_image_le n
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume n, measure_iUnion_null hDnull,
        mul_zero] at h
      exact nonpos_iff_eq_zero.1 h
  · rintro _ ⟨w, rfl⟩
    by_cases hw : w ∈ {w | DifferentiableAt ℝ f w ∧ Function.Injective (fderiv ℝ f w)}
    · obtain ⟨p, hp⟩ := mem_iUnion.1 (hRT hw)
      by_cases hq : w ∈ ⋃ q, D p q
      · obtain ⟨q, hq⟩ := mem_iUnion.1 hq
        refine mem_union_right _ (mem_iUnion.2 ⟨Nat.pair p q, ?_⟩)
        simpa only [Nat.unpair_pair] using mem_image_of_mem f hq
      · exact mem_union_left _ (mem_union_right _
          (mem_image_of_mem f (mem_iUnion.2 ⟨p, mem_sdiff_of_mem hp hq⟩)))
    · exact mem_union_left _ (mem_union_left _
        (mem_image_of_mem f (mem_sdiff_of_mem (mem_univ w) hw)))
  · obtain ⟨hcpt, hsub, hcont⟩ := hD (Nat.unpair i).1 (Nat.unpair i).2
    obtain ⟨-, -, hreg, c, hc, hlow⟩ := hT (Nat.unpair i).1
    exact ⟨hcpt, fun w hw ↦ hreg w (hsub hw), hcont, c, hc,
      fun v hv w hw ↦ hlow v (hsub hv) w (hsub hw)⟩

theorem CountablyRectifiable.exists_compact_lipschitz_piece_cover
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} (hM : CountablyRectifiable n M) :
    ∃ (N₀ : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
      (C : ℕ → Set (EuclideanSpace ℝ (Fin n)))
      (F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ))),
      MeasurableSet N₀ ∧ (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) N₀ = 0 ∧
        M ⊆ N₀ ∪ ⋃ i, F i '' C i ∧
      ∀ i, IsCompact (C i) ∧ (∃ K : ℝ≥0, LipschitzWith K (F i)) ∧
        (∀ w ∈ C i, DifferentiableAt ℝ (F i) w ∧ Function.Injective (fderiv ℝ (F i) w)) ∧
        ContinuousOn (fderiv ℝ (F i)) (C i) ∧
        ∃ c : ℝ, 0 < c ∧ ∀ v ∈ C i, ∀ w ∈ C i, c * ‖v - w‖ ≤ ‖F i v - F i w‖ := by
  obtain ⟨M₀, hM₀, G, hG, hMcover⟩ := hM
  choose K hK using hG
  choose Y D hY hrange hD using fun j ↦ lipschitz_range_piece_cover (G j) (hK j)
  obtain ⟨N₀, hN₀sub, hN₀meas, hN₀null⟩ :=
    exists_measurable_superset_of_null (measure_union_null hM₀ (measure_iUnion_null hY))
  refine ⟨N₀, fun i ↦ D (Nat.unpair i).1 (Nat.unpair i).2, fun i ↦ G (Nat.unpair i).1,
    hN₀meas, hN₀null, ?_, fun i ↦ ?_⟩
  · intro x hx
    rcases hMcover hx with hx₀ | hx
    · exact mem_union_left _ (hN₀sub (mem_union_left _ hx₀))
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    rcases hrange j hj with hxY | hxD
    · exact mem_union_left _ (hN₀sub (mem_union_right _ (mem_iUnion.2 ⟨j, hxY⟩)))
    obtain ⟨q, hq⟩ := mem_iUnion.mp hxD
    refine mem_union_right _ (mem_iUnion.2 ⟨Nat.pair j q, ?_⟩)
    simpa only [Nat.unpair_pair] using hq
  · obtain ⟨hcpt, hdiff, hcont, hlower⟩ := hD (Nat.unpair i).1 (Nat.unpair i).2
    exact ⟨hcpt, ⟨K _, hK _⟩, hdiff, hcont, hlower⟩

end

end DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
