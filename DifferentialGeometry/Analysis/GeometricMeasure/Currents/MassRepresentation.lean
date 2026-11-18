/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Basic
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Forms
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.FormsDuality
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.LocalEquality
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Mass
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Currents

noncomputable section
private theorem euclideanCovectorCoordinate_sum_smul_wedgeCovectors :
    ∀ (P k : ℕ) (c : IncreasingMultiIndex k P → ℝ) (J : IncreasingMultiIndex k P),
      euclideanCovectorCoordinate (∑ I : IncreasingMultiIndex k P,
        c I • wedgeCovectors k (fun j => EuclideanSpace.proj (I j)) : Covector (EuclideanSpace ℝ (Fin P)) k) J = c J := by
  intro P k c J
  classical
  have hK : ∀ I : IncreasingMultiIndex k P, wedgeCovectors k (fun j => EuclideanSpace.proj (I j))
      (fun j => EuclideanSpace.single (J j) (1 : ℝ)) = if I = J then 1 else 0 := by
    intro I
    rw [wedgeCovectors_apply_det]
    split_ifs with hIJ
    · subst hIJ
      convert Matrix.det_one (n := Fin k) (R := ℝ)
      ext i j
      simp [Matrix.one_apply, PiLp.single_apply, I.injective.eq_iff]
    · obtain ⟨i, hi⟩ : ∃ i, ∀ j, I i ≠ J j := by
        by_contra! h
        apply hIJ
        rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
        have hsub : Set.range I ⊆ Set.range J := by
          rintro _ ⟨i, rfl⟩
          obtain ⟨j, hj⟩ := h i
          exact ⟨j, hj.symm⟩
        refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.finite_range J)
        rw [Set.ncard_range_of_injective J.injective, Set.ncard_range_of_injective I.injective]
      exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [PiLp.single_apply, hi j]
  rw [euclideanCovectorCoordinate, ContinuousAlternatingMap.sum_apply]
  simp only [ContinuousAlternatingMap.smul_apply, hK, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
private theorem euclideanCovectorNorm_eq_sqrt_sum_coordinate_sq :
    ∀ (P k : ℕ) (α : Covector (EuclideanSpace ℝ (Fin P)) k), euclideanCovectorNorm α =
      Real.sqrt (∑ I : IncreasingMultiIndex k P, euclideanCovectorCoordinate α I ^ 2) := by
  intro P k α
  unfold euclideanCovectorNorm
  congr 1
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij' (fun I _ => ⇑I)
    (fun f hf => OrderEmbedding.ofStrictMono f (Finset.mem_filter.1 hf).2)
    (fun I _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, I.strictMono⟩)
    (fun _ _ => Finset.mem_univ _) (fun I _ => ?_) (fun f _ => ?_) (fun I _ => ?_)
  · exact RelEmbedding.ext fun _ => rfl
  · exact OrderEmbedding.coe_ofStrictMono _
  · simp only [euclideanCovectorCoordinate, EuclideanSpace.basisFun_apply]
private theorem exists_unit_vector_field_of_inner_representation :
    ∀ (P k N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin P))) (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k)
      (J : Covector (EuclideanSpace ℝ (Fin P)) k ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)),
      (∀ α : Covector (EuclideanSpace ℝ (Fin P)) k, euclideanCovectorNorm α = ‖J α‖) →
      (∀ (x : EuclideanSpace ℝ (Fin P)) (α : Covector (EuclideanSpace ℝ (Fin P)) k), |v x α| ≤ euclideanCovectorNorm α) →
      (∀ α : Covector (EuclideanSpace ℝ (Fin P)) k, Measurable (fun x => v x α)) →
      (∀ᵐ x ∂μ, ∃ α : Covector (EuclideanSpace ℝ (Fin P)) k, euclideanCovectorNorm α ≤ 1 ∧ v x α = 1) →
      ∃ u : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N), Measurable u ∧ (∀ x, ‖u x‖ ≤ 1) ∧
        (∀ᵐ x ∂μ, ‖u x‖ = 1) ∧
        ∀ (x : EuclideanSpace ℝ (Fin P)) (α : Covector (EuclideanSpace ℝ (Fin P)) k), v x α = inner ℝ (J α) (u x) := by
  intro P k N μ v J hJ hv hmeas hae
  let u : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N) := fun x =>
    WithLp.toLp 2 (fun i => v x (J.symm (EuclideanSpace.single i 1)))
  have hpair : ∀ (x : EuclideanSpace ℝ (Fin P)) (α : Covector (EuclideanSpace ℝ (Fin P)) k), v x α = inner ℝ (J α) (u x) := by
    intro x α
    have hexp : J α = ∑ i, (J α) i • EuclideanSpace.single i (1 : ℝ) := by
      simpa [EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin N) ℝ).sum_repr (J α)).symm
    conv_lhs => rw [← J.symm_apply_apply α, hexp]
    simp [map_sum, map_smul, PiLp.inner_apply, u, mul_comm]
  have hle : ∀ x, ‖u x‖ ≤ 1 := by
    intro x
    have h1 : ‖u x‖ ^ 2 ≤ ‖u x‖ := by
      have := hv x (J.symm (u x))
      rw [hpair, hJ, LinearEquiv.apply_symm_apply, real_inner_self_eq_norm_sq] at this
      exact (le_abs_self _).trans this
    by_contra h
    nlinarith [norm_nonneg (u x), not_le.mp h]
  refine ⟨u, ?_, hle, ?_, hpair⟩
  · exact (WithLp.measurable_toLp 2 (Fin N → ℝ)).comp (measurable_pi_iff.mpr fun i => hmeas _)
  · filter_upwards [hae] with x ⟨α, hα, hvα⟩
    refine le_antisymm (hle x) ?_
    have h2 : (1 : ℝ) ≤ ‖J α‖ * ‖u x‖ := by
      rw [← hvα, hpair]
      exact real_inner_le_norm _ _
    rw [← hJ] at h2
    nlinarith [norm_nonneg (u x), euclideanCovectorNorm_nonneg α]
private theorem exists_isCompact_subset_measure_gt : ∀ (P : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (μ : Measure (EuclideanSpace ℝ (Fin P))), (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → μ K < ∞) → ∀ E : Set (EuclideanSpace ℝ (Fin P)), MeasurableSet E → ∀ W : Set (EuclideanSpace ℝ (Fin P)), IsOpen W → W ⊆ U → ∀ c : ℝ≥0∞, c < μ (W ∩ E) → ∃ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K ∧ K ⊆ W ∩ E ∧ c < μ K := by
  intro P U μ hfin E hE W hW hWU c hc
  obtain ⟨F, hFc, hFW, hFU, hFm⟩ := hW.exists_iUnion_isClosed
  set K : ℕ → Set (EuclideanSpace ℝ (Fin P)) := fun j => F j ∩ closedBall 0 j
  have hKc : ∀ j, IsCompact (K j) := fun j => (isCompact_closedBall 0 (j : ℝ)).inter_left (hFc j)
  have hKW : ∀ j, K j ⊆ W := fun j => inter_subset_left.trans (hFW j)
  have hKm : Monotone K := fun i j hij =>
    inter_subset_inter (hFm hij) (closedBall_subset_closedBall (Nat.cast_le.2 hij))
  have hKU : ⋃ j, K j = W := by
    refine Subset.antisymm (iUnion_subset hKW) fun x hx => ?_
    rw [← hFU] at hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    refine mem_iUnion.2 ⟨max i n, hFm (le_max_left i n) hi, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    exact hn.trans (Nat.cast_le.2 (le_max_right i n))
  have hlim : Tendsto (fun j => μ (E ∩ K j)) atTop (𝓝 (μ (W ∩ E))) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ) (s := fun j => E ∩ K j)
      (fun i j hij => inter_subset_inter_right E (hKm hij))
    rwa [← inter_iUnion, hKU, inter_comm E W] at h
  obtain ⟨j, hj⟩ := ((tendsto_order.1 hlim).1 c hc).exists
  set E' := E ∩ K j
  have hE'm : MeasurableSet E' := hE.inter (hKc j).isClosed.measurableSet
  have hE'W : E' ⊆ W ∩ E := fun x hx => ⟨hKW j hx.2, hx.1⟩
  have hE'fin : μ E' < ∞ :=
    (measure_mono inter_subset_right).trans_lt (hfin _ (hKc j) ((hKW j).trans hWU))
  have : IsFiniteMeasure (μ.restrict E') :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hE'fin⟩
  have hcE' : c < μ.restrict E' E' := by rwa [Measure.restrict_apply_self]
  obtain ⟨L, hLE', hLc, hL⟩ :=
    hE'm.exists_lt_isCompact_of_ne_top (μ := μ.restrict E') (measure_ne_top _ E') hcE'
  refine ⟨L, hLc, hLE'.trans hE'W, ?_⟩
  rwa [Measure.restrict_eq_self μ hLE'] at hL
private theorem exists_isCompact_continuousOn_of_measurable : ∀ (P N : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin P))) (u : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)), Measurable u → ∀ A : Set (EuclideanSpace ℝ (Fin P)), MeasurableSet A → μ A ≠ ∞ → ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ C : Set (EuclideanSpace ℝ (Fin P)), IsCompact C ∧ C ⊆ A ∧ μ (A \ C) < ε ∧ ContinuousOn u C := by
  intro P N μ u hu A hA hAfin ε hε
  have hreg : ∀ S : Set (EuclideanSpace ℝ (Fin P)), MeasurableSet S → μ S ≠ ∞ → ∀ δ : ℝ≥0∞, δ ≠ 0 →
      ∃ F ⊆ S, IsCompact F ∧ IsClosed F ∧ μ (S \ F) < δ := by
    intro S hS hSfin δ hδ
    have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hSfin
    have : (μ.restrict S).Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
    obtain ⟨F, hFS, hFc, hFcl, hFlt⟩ :=
      hS.exists_isCompact_isClosed_sdiff_lt (μ := μ.restrict S) (measure_ne_top _ _) hδ
    refine ⟨F, hFS, hFc, hFcl, ?_⟩
    rwa [Measure.restrict_apply (hS.diff hFcl.measurableSet), inter_eq_left.2 sdiff_subset]
      at hFlt
  obtain ⟨η, hη0, hηε⟩ :=
    ENNReal.exists_pos_mul_lt (a := ((N + 1 : ℕ) : ℝ≥0∞)) (ENNReal.natCast_ne_top _) hε
  have hηtop : η ≠ ∞ := by
    rintro rfl
    rw [ENNReal.top_mul (by exact_mod_cast Nat.succ_ne_zero N)] at hηε
    exact not_top_lt hηε
  have hui : ∀ i : Fin N, Measurable fun x => u x i := fun i =>
    (EuclideanSpace.proj i).continuous.measurable.comp hu
  have hlusin : ∀ f : EuclideanSpace ℝ (Fin P) → ℝ, Measurable f →
      ∃ F ⊆ A, IsClosed F ∧ μ (A \ F) < η ∧ ContinuousOn f F := by
    intro f hf
    obtain ⟨b, hb⟩ := TopologicalSpace.exists_seq_basis ℝ
    have hbo : ∀ k, IsOpen (b k) := fun k => hb.isOpen (mem_range_self k)
    obtain ⟨δ, hδ0, hδη⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.half_pos hη0.ne').ne' ℕ
    have hδ : ∀ k, ((δ k : ℝ≥0) : ℝ≥0∞) ≠ 0 := fun k => ENNReal.coe_ne_zero.2 (hδ0 k).ne'
    choose G hGA hGc hGcl hGlt using fun k =>
      hreg _ (hA.inter (hf (hbo k).measurableSet))
        (ne_top_of_le_ne_top hAfin (measure_mono inter_subset_left)) (δ k) (hδ k)
    choose H hHA hHc hHcl hHlt using fun k =>
      hreg _ (hA.diff (hf (hbo k).measurableSet))
        (ne_top_of_le_ne_top hAfin (measure_mono sdiff_subset)) (δ k) (hδ k)
    refine ⟨⋂ k, (G k ∪ H k), ?_, isClosed_iInter fun k => (hGcl k).union (hHcl k), ?_, ?_⟩
    · exact (iInter_subset _ 0).trans
        (union_subset ((hGA 0).trans inter_subset_left) ((hHA 0).trans sdiff_subset))
    · calc μ (A \ ⋂ k, (G k ∪ H k))
          ≤ μ (⋃ k, ((A ∩ f ⁻¹' b k) \ G k ∪ (A \ f ⁻¹' b k) \ H k)) := by
            refine measure_mono fun x hx => ?_
            obtain ⟨k, hk⟩ : ∃ k, x ∉ G k ∪ H k := by
              by_contra! h
              exact hx.2 (mem_iInter.2 h)
            refine mem_iUnion.2 ⟨k, ?_⟩
            by_cases hxb : f x ∈ b k
            · exact Or.inl ⟨⟨hx.1, hxb⟩, fun h => hk (Or.inl h)⟩
            · exact Or.inr ⟨⟨hx.1, hxb⟩, fun h => hk (Or.inr h)⟩
        _ ≤ ∑' k, μ ((A ∩ f ⁻¹' b k) \ G k ∪ (A \ f ⁻¹' b k) \ H k) := measure_iUnion_le _
        _ ≤ ∑' k, ((δ k : ℝ≥0∞) + δ k) := ENNReal.tsum_le_tsum fun k =>
            (measure_union_le _ _).trans (add_le_add (hGlt k).le (hHlt k).le)
        _ = ∑' k, (δ k : ℝ≥0∞) + ∑' k, (δ k : ℝ≥0∞) := ENNReal.tsum_add
        _ < η / 2 + η / 2 := ENNReal.add_lt_add hδη hδη
        _ = η := ENNReal.add_halves η
    · rw [hb.continuousOn_iff]
      rintro t ⟨k, rfl⟩
      refine ⟨(H k)ᶜ, (hHcl k).isOpen_compl, ?_⟩
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff]
      constructor
      · rintro ⟨hxb, hxF⟩
        exact ⟨fun hxH => ((hHA k) hxH).2 hxb, hxF⟩
      · rintro ⟨hxH, hxF⟩
        refine ⟨?_, hxF⟩
        rcases mem_iInter.1 hxF k with hxG | hxH'
        · exact ((hGA k) hxG).2
        · exact absurd hxH' hxH
  choose F hFA hFcl hFlt hFcont using fun i => hlusin _ (hui i)
  obtain ⟨K, hKA, hKc, -, hKlt⟩ := hreg A hA hAfin η hη0.ne'
  refine ⟨K ∩ ⋂ i, F i, hKc.inter_right (isClosed_iInter hFcl), inter_subset_left.trans hKA,
    ?_, ?_⟩
  · have hsum : ∑ i, μ (A \ F i) ≤ ∑ _i : Fin N, η :=
      Finset.sum_le_sum fun i _ => (hFlt i).le
    have hsum_ne_top : ∑ i, μ (A \ F i) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun _ _ => hηtop) hsum
    calc μ (A \ (K ∩ ⋂ i, F i))
        ≤ μ ((A \ K) ∪ ⋃ i, (A \ F i)) := by
          refine measure_mono fun x hx => ?_
          by_cases hxK : x ∈ K
          · obtain ⟨i, hi⟩ : ∃ i, x ∉ F i := by
              by_contra! h
              exact hx.2 ⟨hxK, mem_iInter.2 h⟩
            exact Or.inr (mem_iUnion.2 ⟨i, hx.1, hi⟩)
          · exact Or.inl ⟨hx.1, hxK⟩
      _ ≤ μ (A \ K) + ∑ i, μ (A \ F i) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_fintype_le _ _))
      _ < η + ∑ _i : Fin N, η := ENNReal.add_lt_add_of_lt_of_le hsum_ne_top hKlt hsum
      _ = η * ((N + 1 : ℕ) : ℝ≥0∞) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
      _ < ε := hηε
  · have h : ContinuousOn (fun x => WithLp.ofLp (u x)) (K ∩ ⋂ i, F i) :=
      continuousOn_pi.2 fun i => (hFcont i).mono (inter_subset_right.trans (iInter_subset _ i))
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn h
private theorem exists_isCompact_continuousOn_subset :
    ∀ (P N : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (μ : Measure (EuclideanSpace ℝ (Fin P))) (u : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)),
      (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → μ K < ∞) → Measurable u →
      ∀ E : Set (EuclideanSpace ℝ (Fin P)), MeasurableSet E → ∀ W : Set (EuclideanSpace ℝ (Fin P)), IsOpen W → W ⊆ U →
      ∀ c : ℝ≥0∞, c < μ (W ∩ E) →
        ∃ C : Set (EuclideanSpace ℝ (Fin P)), IsCompact C ∧ C ⊆ W ∩ E ∧ c < μ C ∧ ContinuousOn u C := by
  intro P N U μ u hfin hu E hE W hW hWU c hc
  obtain ⟨C₀, hC₀, hC₀WE, hcC₀⟩ :=
    exists_isCompact_subset_measure_gt P U μ hfin E hE W hW hWU c hc
  have hC₀fin : μ C₀ ≠ ∞ := (hfin C₀ hC₀ (hC₀WE.trans (inter_subset_left.trans hWU))).ne
  obtain ⟨C, hC, hCC₀, hC₀C, hu_cont⟩ :=
    exists_isCompact_continuousOn_of_measurable P N μ u hu C₀ hC₀.measurableSet hC₀fin (μ C₀ - c)
      (tsub_pos_iff_lt.2 hcC₀).ne'
  exact ⟨C, hC, hCC₀.trans hC₀WE, lt_of_tsub_lt_tsub_left (le_measure_sdiff.trans_lt hC₀C),
    hu_cont⟩
private theorem exists_continuous_extension_norm_le_one :
    ∀ (P N : ℕ) (C : Set (EuclideanSpace ℝ (Fin P))) (u : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)), IsClosed C →
      ContinuousOn u C → (∀ x ∈ C, ‖u x‖ ≤ 1) →
      ∃ w : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N), Continuous w ∧ (∀ x, ‖w x‖ ≤ 1) ∧
        ∀ x ∈ C, w x = u x := by
  intro P N C u hC hu hu1
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, continuous_const, fun x => by simp, fun x hx => hx.elim⟩
  set t : (Cᶜ : Set (EuclideanSpace ℝ (Fin P))) → Set (EuclideanSpace ℝ (Fin N)) := fun y =>
    convexHull ℝ (u '' (C ∩ ball (y : EuclideanSpace ℝ (Fin P)) (3 * infDist (y : EuclideanSpace ℝ (Fin P)) C)))
  have htc : ∀ y, Convex ℝ (t y) := fun y => convex_convexHull ℝ _
  have hpos : ∀ y : (Cᶜ : Set (EuclideanSpace ℝ (Fin P))), 0 < infDist (y : EuclideanSpace ℝ (Fin P)) C := fun y =>
    (hC.notMem_iff_infDist_pos hne).1 y.2
  have hloc : ∀ y : (Cᶜ : Set (EuclideanSpace ℝ (Fin P))), ∃ v, ∀ᶠ z in 𝓝 y, v ∈ t z := by
    intro y
    obtain ⟨c, hcC, hc⟩ := (infDist_lt_iff hne).1
      (by linarith [hpos y] : infDist (y : EuclideanSpace ℝ (Fin P)) C < 2 * infDist (y : EuclideanSpace ℝ (Fin P)) C)
    refine ⟨u c, ?_⟩
    have h1 : ContinuousAt (fun z : (Cᶜ : Set (EuclideanSpace ℝ (Fin P))) => dist (z : EuclideanSpace ℝ (Fin P)) c) y :=
      (continuous_subtype_val.dist continuous_const).continuousAt
    have h2 : ContinuousAt (fun z : (Cᶜ : Set (EuclideanSpace ℝ (Fin P))) => 3 * infDist (z : EuclideanSpace ℝ (Fin P)) C) y :=
      (continuous_const.mul ((continuous_infDist_pt C).comp continuous_subtype_val)).continuousAt
    filter_upwards [h1.eventually_lt h2 (by linarith [hpos y])] with z hz
    exact subset_convexHull ℝ _ ⟨c, ⟨hcC, by rw [mem_ball, dist_comm]; exact hz⟩, rfl⟩
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const htc hloc
  have htB : ∀ y, t y ⊆ closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 := fun y =>
    convexHull_min (by rintro _ ⟨c, hc, rfl⟩; simpa using hu1 c hc.1) (convex_closedBall 0 1)
  classical
  refine ⟨fun x => if hx : x ∈ C then u x else g ⟨x, hx⟩, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ C
    · rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδu⟩ := Metric.continuousOn_iff.1 hu x hx (ε / 2) (half_pos hε)
      filter_upwards [ball_mem_nhds x (by positivity : 0 < δ / 4)] with y hy
      have hyx : dist y x < δ / 4 := mem_ball.1 hy
      rw [dite_eq_left hx]
      by_cases hyC : y ∈ C
      · rw [dite_eq_left hyC]
        exact (hδu y hyC (by linarith)).trans (half_lt_self hε)
      · rw [dite_eq_right hyC]
        have hsub : t ⟨y, hyC⟩ ⊆ closedBall (u x) (ε / 2) := by
          refine convexHull_min ?_ (convex_closedBall _ _)
          rintro _ ⟨c, ⟨hcC, hcy⟩, rfl⟩
          have hcy' : dist c y < 3 * infDist y C := mem_ball.1 hcy
          have hinf : infDist y C ≤ dist y x := infDist_le_dist_of_mem hx
          have hcx : dist c x < δ := by
            calc dist c x ≤ dist c y + dist y x := dist_triangle _ _ _
              _ < δ := by linarith
          exact mem_closedBall.2 (hδu c hcC hcx).le
        exact lt_of_le_of_lt (mem_closedBall.1 (hsub (hg ⟨y, hyC⟩))) (half_lt_self hε)
    · have hcont : ContinuousOn (fun x => if hx : x ∈ C then u x else g ⟨x, hx⟩) Cᶜ := by
        rw [continuousOn_iff_continuous_domRestrict]
        convert g.continuous using 1
        funext y
        have hy : (y : EuclideanSpace ℝ (Fin P)) ∉ C := y.2
        simp [hy]
      exact hcont.continuousAt (hC.isOpen_compl.mem_nhds hx)
  · intro x
    dsimp only
    by_cases hx : x ∈ C
    · rw [dite_eq_left hx]
      exact hu1 x hx
    · rw [dite_eq_right hx]
      simpa using htB _ (hg ⟨x, hx⟩)
  · intro x hx
    exact dite_eq_left hx
private theorem exists_cutoff_measure_sdiff_lt : ∀ (P : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (μ : Measure (EuclideanSpace ℝ (Fin P))), (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → μ K < ∞) → ∀ C W : Set (EuclideanSpace ℝ (Fin P)), IsCompact C → IsOpen W → C ⊆ W → W ⊆ U → ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ ψ : EuclideanSpace ℝ (Fin P) → ℝ, Continuous ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ W ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∀ x ∈ C, ψ x = 1) ∧ μ (Function.support ψ \ C) < ε := by
  intro P U μ hfin C W hC hW hCW hWU ε hε
  obtain ⟨r, hr, hrW⟩ := hC.exists_cthickening_subset_open hW hCW
  have hKfin : μ (cthickening r C) < ∞ := hfin _ hC.cthickening (hrW.trans hWU)
  set δ : ℕ → ℝ := fun j => r / ((j : ℝ) + 1) with hδ_def
  set O : ℕ → Set (EuclideanSpace ℝ (Fin P)) := fun j => thickening (δ j) C with hO_def
  have hδ_pos : ∀ j, 0 < δ j := fun j => div_pos hr (by positivity)
  have hδ_le : ∀ j, δ j ≤ r := fun j =>
    div_le_self hr.le (le_add_of_nonneg_left (Nat.cast_nonneg j))
  have hCO : ∀ j, C ⊆ O j := fun j => self_subset_thickening (hδ_pos j) C
  have hOK : ∀ j, closure (O j) ⊆ cthickening r C := fun j =>
    (closure_thickening_subset_cthickening _ _).trans (cthickening_mono (hδ_le j) C)
  have hO_anti : Antitone O := fun i j hij =>
    thickening_mono (div_le_div_of_nonneg_left hr.le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hij)) C
  have hO_inter : (⋂ j, O j) ⊆ C := by
    intro x hx
    rw [← hC.isClosed.closure_eq, closure_eq_iInter_thickening, mem_iInter₂]
    intro t ht
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (div_pos ht hr)
    have hjt : δ j ≤ t := by
      have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      rw [one_div, inv_lt_iff_one_lt_mul₀ h1, div_mul_eq_mul_div, one_lt_div hr] at hj
      rw [hδ_def, div_le_iff₀ h1]
      exact hj.le
    exact thickening_mono hjt C (mem_iInter.1 hx j)
  have hD_meas : ∀ j, NullMeasurableSet (O j \ C) μ := fun j =>
    (isOpen_thickening.measurableSet.diff hC.isClosed.measurableSet).nullMeasurableSet
  have hD_anti : Antitone fun j => O j \ C := fun i j hij => sdiff_subset_sdiff_left (hO_anti hij)
  have hD_fin : ∃ j, μ (O j \ C) ≠ ∞ :=
    ⟨0, ((measure_mono (sdiff_subset.trans (subset_closure.trans (hOK 0)))).trans_lt hKfin).ne⟩
  have hD_empty : (⋂ j, O j \ C) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    rw [mem_iInter] at hx
    exact (hx 0).2 (hO_inter (mem_iInter.2 fun j => (hx j).1))
  have hT := tendsto_measure_iInter_atTop hD_meas hD_anti hD_fin
  rw [hD_empty, measure_empty] at hT
  obtain ⟨j, hj⟩ := (hT.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hε))).exists
  obtain ⟨f, hf1, hf0, hfc, hf01⟩ := exists_continuous_one_zero_of_isCompact hC
    isOpen_thickening.isClosed_compl (disjoint_compl_right_iff_subset.2 (hCO j))
  have hsupp : Function.support f ⊆ O j := fun x hx => by
    by_contra h
    exact hx (hf0 h)
  refine ⟨f, f.continuous, hfc, (closure_mono hsupp).trans ((hOK j).trans hrW),
    fun x => hf01 x, fun x hx => hf1 hx, ?_⟩
  exact (measure_mono (sdiff_subset_sdiff_left hsupp)).trans_lt hj
private theorem lt_ofReal_integral_of_measure_sdiff_add_lt :
    ∀ (P : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin P))) (g : EuclideanSpace ℝ (Fin P) → ℝ) (A C S : Set (EuclideanSpace ℝ (Fin P))) (c : ℝ≥0∞), MeasurableSet A → MeasurableSet C → MeasurableSet S → C ⊆ A → μ S < ∞ → Measurable g → (∀ x, |g x| ≤ 1) → (∀ x ∈ C, g x = 1) → (∀ x, x ∉ S → g x = 0) → c + μ (S \ C) < μ C → c < ENNReal.ofReal (∫ x in A, g x ∂μ) := by
  intro P μ g A C S c hA hC hS hCA hSfin hg hg1 hgC hgS hc
  have hCS : C ⊆ S := fun x hx => by
    by_contra hxS
    have h := hgC x hx
    rw [hgS x hxS] at h
    exact zero_ne_one h
  have hCfin : μ C ≠ ∞ := ((measure_mono hCS).trans_lt hSfin).ne
  have hsum : c + μ (S \ C) ≠ ∞ := ne_top_of_lt hc
  have hcfin : c ≠ ∞ := (ENNReal.add_ne_top.1 hsum).1
  have hSCfin : μ (S \ C) ≠ ∞ := (ENNReal.add_ne_top.1 hsum).2
  have hreal : c.toReal + μ.real (S \ C) < μ.real C := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add hcfin hSCfin]
    exact (ENNReal.toReal_lt_toReal hsum hCfin).2 hc
  have hgint : Integrable g μ := by
    refine ((integrable_indicator_iff hS).2 (integrableOn_const (C := (1 : ℝ)) hSfin.ne)).mono'
      hg.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ S
    · simpa [hx, Real.norm_eq_abs] using hg1 x
    · simp [hx, hgS x hx]
  have hsplit : ∫ x in A, g x ∂μ = μ.real C + ∫ x in A \ C, g x ∂μ := by
    have hCint : ∫ x in C, g x ∂μ = ∫ _ in C, (1 : ℝ) ∂μ := setIntegral_congr_fun hC hgC
    rw [← integral_inter_add_sdiff (s := A) hC hgint.integrableOn, inter_eq_right.2 hCA, hCint,
      setIntegral_const, smul_eq_mul, mul_one]
  have hsub : (A \ C) ∩ S ⊆ S \ C := fun x hx => ⟨hx.2, hx.1.2⟩
  have hrem : |∫ x in A \ C, g x ∂μ| ≤ μ.real (S \ C) := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := (A \ C) ∩ S) (hA.diff hC)
      inter_subset_left fun x hx => hgS x fun hxS => hx.2 ⟨hx.1, hxS⟩]
    have h1 : ‖∫ x in (A \ C) ∩ S, g x ∂μ‖ ≤ 1 * μ.real ((A \ C) ∩ S) :=
      norm_setIntegral_le_of_norm_le_const
        ((measure_mono hsub).trans_lt (lt_top_iff_ne_top.2 hSCfin))
        fun x _ => (Real.norm_eq_abs (g x)).trans_le (hg1 x)
    rw [one_mul, Real.norm_eq_abs] at h1
    exact h1.trans (measureReal_mono hsub hSCfin)
  rw [ENNReal.lt_ofReal_iff_toReal_lt hcfin, hsplit]
  have := neg_abs_le (∫ x in A \ C, g x ∂μ)
  linarith
private theorem eq_zero_of_euclideanCovectorCoordinate_eq_zero :
    ∀ (P k : ℕ) (α : Covector (EuclideanSpace ℝ (Fin P)) k),
      (∀ I : IncreasingMultiIndex k P, euclideanCovectorCoordinate α I = 0) → α = 0 := by
  intro P k α hα
  classical
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  refine Module.Basis.ext_alternating (EuclideanSpace.basisFun (Fin P) ℝ).toBasis fun v hv => ?_
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousAlternatingMap.coe_toAlternatingMap, ContinuousAlternatingMap.toAlternatingMap_zero,
    AlternatingMap.zero_apply]
  have hsm : StrictMono (v ∘ Tuple.sort v) :=
    (Tuple.monotone_sort v).strictMono_of_injective (hv.comp (Tuple.sort v).injective)
  have h := hα (OrderEmbedding.ofStrictMono _ hsm)
  have heq : (fun j => EuclideanSpace.single (OrderEmbedding.ofStrictMono _ hsm j) (1 : ℝ)) =
      (fun i => EuclideanSpace.single (v i) (1 : ℝ)) ∘ Tuple.sort v := rfl
  rw [euclideanCovectorCoordinate, heq, ← ContinuousAlternatingMap.coe_toAlternatingMap α,
    AlternatingMap.map_perm] at h
  exact (smul_eq_zero_iff_eq _).mp h
private theorem exists_linearEquiv_euclideanCovectorNorm_eq :
    ∀ (P k : ℕ), ∃ (N : ℕ) (J : Covector (EuclideanSpace ℝ (Fin P)) k ≃ₗ[ℝ] EuclideanSpace ℝ (Fin N)),
      ∀ α : Covector (EuclideanSpace ℝ (Fin P)) k, euclideanCovectorNorm α = ‖J α‖ := by
  intro P k
  let σ : Fin (Fintype.card (IncreasingMultiIndex k P)) ≃ IncreasingMultiIndex k P :=
    (Fintype.equivFin (IncreasingMultiIndex k P)).symm
  obtain ⟨J, hJ⟩ : ∃ J : Covector (EuclideanSpace ℝ (Fin P)) k →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Fintype.card (IncreasingMultiIndex k P))),
      ∀ α n, J α n = euclideanCovectorCoordinate α (σ n) :=
    ⟨{ toFun := fun α => WithLp.toLp 2 fun n => euclideanCovectorCoordinate α (σ n)
       map_add' := fun α β => by
         ext n
         simp [euclideanCovectorCoordinate]
       map_smul' := fun c α => by
         ext n
         simp [euclideanCovectorCoordinate] }, fun _ _ => rfl⟩
  have hbij : Function.Bijective J := by
    refine ⟨(injective_iff_map_eq_zero J).2 fun α hα => ?_, fun y => ?_⟩
    · refine eq_zero_of_euclideanCovectorCoordinate_eq_zero P k α fun I => ?_
      rw [← σ.apply_symm_apply I, ← hJ, hα, PiLp.zero_apply]
    · refine ⟨∑ I : IncreasingMultiIndex k P,
        y (σ.symm I) • wedgeCovectors k (fun j => EuclideanSpace.proj (I j)), ?_⟩
      ext n
      rw [hJ, euclideanCovectorCoordinate_sum_smul_wedgeCovectors, σ.symm_apply_apply]
  refine ⟨_, LinearEquiv.ofBijective J hbij, fun α => ?_⟩
  rw [euclideanCovectorNorm_eq_sqrt_sum_coordinate_sq, LinearEquiv.ofBijective_apply,
    EuclideanSpace.norm_eq, ← σ.sum_comp]
  simp only [hJ, Real.norm_eq_abs, sq_abs]
private theorem exists_testForm_norm_sub_le : ∀ (P k : ℕ) (U V : Set (EuclideanSpace ℝ (Fin P))) (φ : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k), IsOpen V → V ⊆ U → Continuous φ → HasCompactSupport φ → tsupport φ ⊆ V → ∀ ε : ℝ, 0 < ε → ∃ η : TestFormOn U k, tsupport (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ V ∧ ∀ x, euclideanCovectorNorm (φ x - (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ ε := by
  intro P k U V φ hV hVU hφ hφc hφV ε hε
  set C : ℝ := Real.sqrt (Fintype.card (Fin k → Fin P)) with hC_def
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hcmp : ∀ α : Covector (EuclideanSpace ℝ (Fin P)) k, euclideanCovectorNorm α ≤ C * ‖α‖ := by
    intro α
    unfold euclideanCovectorNorm
    rw [hC_def, ← Real.sqrt_sq (norm_nonneg α), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    calc ∑ I : Fin k → Fin P,
          (if StrictMono I then (α fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i)) ^ 2 else 0)
        ≤ ∑ _I : Fin k → Fin P, ‖α‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro I _
          split_ifs
          · have h := α.le_opNorm fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i)
            simp only [EuclideanSpace.basisFun_apply, PiLp.norm_single, norm_one,
              Finset.prod_const_one, mul_one, Real.norm_eq_abs] at h
            exact sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg α)] using h)
          · positivity
      _ = (Fintype.card (Fin k → Fin P) : ℝ) * ‖α‖ ^ 2 := by simp
  have hC1 : 0 < C + 1 := by linarith
  set ε' : ℝ := ε / (C + 1) with hε'_def
  have hε' : 0 < ε' := div_pos hε hC1
  obtain ⟨V', hV'o, hKV', hV'V, hV'c⟩ :=
    exists_open_between_and_isCompact_closure hφc.isCompact hV hφV
  obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV'o (isClosed_tsupport φ) hKV'
  obtain ⟨δ, hδ, hφδ⟩ :=
    Metric.uniformContinuous_iff.mp (hφc.uniformContinuous_of_continuous hφ) ε' hε'
  obtain ⟨b, hbs, hbc, hbd, hbr, hb0⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (ball_mem_nhds (0 : EuclideanSpace ℝ (Fin P)) hδ)
  have hbnn : ∀ y, 0 ≤ b y := fun y => (hbr (mem_range_self y)).1
  have hbint : 0 < ∫ y, b y :=
    hbd.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hbc (fun y => hbnn y)
      (hb0.symm ▸ one_ne_zero : b 0 ≠ 0)
  set ψ : EuclideanSpace ℝ (Fin P) → ℝ := fun y => (∫ z, b z)⁻¹ * b y with hψ_def
  have hψd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := contDiff_const.mul hbd
  have hψc : HasCompactSupport ψ := hbc.mul_left
  have hψnn : ∀ y, 0 ≤ ψ y := fun y => mul_nonneg (inv_nonneg.mpr hbint.le) (hbnn y)
  have hψs : Function.support ψ ⊆ ball 0 δ :=
    (Function.support_mul_subset_right _ _).trans ((subset_tsupport b).trans hbs)
  have hψ1 : ∫ y, ψ y = 1 := by
    rw [hψ_def, integral_const_mul, inv_mul_cancel₀ hbint.ne']
  obtain ⟨g, hg, hgd⟩ : ∃ g : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧ ∀ x, dist (g x) (φ x) ≤ ε' :=
    ⟨convolution ψ φ (ContinuousLinearMap.lsmul ℝ ℝ) volume,
      hψc.contDiff_convolution_left _ hψd hφ.locallyIntegrable,
      fun x => dist_convolution_le hε'.le hψs hψnn hψ1 hφ.aestronglyMeasurable
        fun y hy => (hφδ (mem_ball.mp hy)).le⟩
  have hη_supp : tsupport (fun x => χ x • g x) ⊆ closure V' := by
    refine (tsupport_smul_subset_left χ g).trans ?_
    rw [tsupport, hχs]
  have hη_cpt : HasCompactSupport (fun x => χ x • g x) :=
    hV'c.of_isClosed_subset (isClosed_tsupport _) hη_supp
  refine ⟨⟨fun x => χ x • g x, ⟨⟨hχ.smul hg, hη_cpt⟩, hη_supp.trans (hV'V.trans hVU)⟩⟩,
    hη_supp.trans hV'V, fun x => ?_⟩
  have hle : ‖φ x - χ x • g x‖ ≤ ε' := by
    by_cases hx : x ∈ tsupport φ
    · rw [(hχ1 x).1 hx, one_smul, ← dist_eq_norm, dist_comm]
      exact hgd x
    · have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hχx := hχr (mem_range_self x)
      have hgx : ‖g x‖ ≤ ε' := by simpa [h0, dist_eq_norm] using hgd x
      rw [h0, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hχx.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hχx.2).trans hgx
  calc euclideanCovectorNorm (φ x - χ x • g x) ≤ C * ‖φ x - χ x • g x‖ := hcmp _
    _ ≤ C * ε' := mul_le_mul_of_nonneg_left hle hC
    _ ≤ ε := by
      rw [hε'_def, mul_div_assoc', div_le_iff₀ hC1]
      nlinarith
private theorem exists_continuous_extension_of_massOn_lt_top :
    ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ X : CurrentOn U k,
      (∀ W, IsCompactlyContainedOpen W U → X.massOn W < ∞) →
      ∃ L : (EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k) → ℝ,
        (∀ ω : TestFormOn U k, L (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) = X ω) ∧
        (∀ φ ψ : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k, Continuous φ → HasCompactSupport φ →
          tsupport φ ⊆ U → Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
          L (φ + ψ) = L φ + L ψ) ∧
        (∀ (c : ℝ) (φ : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k), Continuous φ → HasCompactSupport φ →
          tsupport φ ⊆ U → L (c • φ) = c * L φ) ∧
        ∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → ∃ B : ℝ,
          ∀ φ : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k, Continuous φ → tsupport φ ⊆ K →
            (∀ x, euclideanCovectorNorm (φ x) ≤ 1) → |L φ| ≤ B := by
  intro P k U hU X hX
  obtain ⟨N, J, hJ⟩ := exists_linearEquiv_euclideanCovectorNorm_eq P k
  have hle : ∀ α β : Covector (EuclideanSpace ℝ (Fin P)) k,
      euclideanCovectorNorm β ≤ euclideanCovectorNorm α + euclideanCovectorNorm (α - β) := by
    intro α β
    simp only [hJ, map_sub]
    exact norm_le_norm_add_norm_sub _ _
  have htri : ∀ α β γ : Covector (EuclideanSpace ℝ (Fin P)) k, euclideanCovectorNorm (β - γ) ≤
      euclideanCovectorNorm (α - β) + euclideanCovectorNorm (α - γ) := by
    intro α β γ
    simp only [hJ, map_sub]
    calc ‖J β - J γ‖ ≤ ‖J β - J α‖ + ‖J α - J γ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖J α - J β‖ + ‖J α - J γ‖ := by rw [norm_sub_rev (J β)]
  have hadd : ∀ α β γ δ : Covector (EuclideanSpace ℝ (Fin P)) k, euclideanCovectorNorm (α + β - (γ + δ)) ≤
      euclideanCovectorNorm (α - γ) + euclideanCovectorNorm (β - δ) := by
    intro α β γ δ
    rw [add_sub_add_comm]
    simp only [hJ, map_add]
    exact norm_add_le _ _
  have hsmul : ∀ (c : ℝ) (α : Covector (EuclideanSpace ℝ (Fin P)) k),
      euclideanCovectorNorm (c • α) = |c| * euclideanCovectorNorm α := by
    intro c α
    rw [hJ, hJ, map_smul, norm_smul, Real.norm_eq_abs]
  have hnbhd : ∀ K, IsCompact K → K ⊆ U → ∃ V, IsCompactlyContainedOpen V U ∧ K ⊆ V := by
    intro K hK hKU
    obtain ⟨V, hVo, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
    exact ⟨V, ⟨hVo, hVc, hVU⟩, hKV⟩
  have hunion : ∀ V₁ V₂, IsCompactlyContainedOpen V₁ U → IsCompactlyContainedOpen V₂ U →
      IsCompactlyContainedOpen (V₁ ∪ V₂) U := by
    rintro V₁ V₂ ⟨h₁o, h₁c, h₁U⟩ ⟨h₂o, h₂c, h₂U⟩
    refine ⟨h₁o.union h₂o, ?_, ?_⟩ <;> rw [closure_union]
    · exact h₁c.union h₂c
    · exact union_subset h₁U h₂U
  have hmass : ∀ V, IsCompactlyContainedOpen V U → ∀ (ω : TestFormOn U k) (C : ℝ),
      tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ V →
      (∀ x, euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ C) →
      |X ω| ≤ (X.massOn V).toReal * C := by
    intro V hV ω C hωV hC
    have key : ∀ s, C < s → |X ω| ≤ (X.massOn V).toReal * s := by
      intro s hs
      have hs0 : 0 < s := ((euclideanCovectorNorm_nonneg _).trans (hC 0)).trans_lt hs
      have hb : ∀ t : ℝ, |t| = s⁻¹ → t * X ω ≤ (X.massOn V).toReal := by
        intro t ht
        have hadm : t • ω ∈ massAdmissibleOn U k V := by
          refine ⟨(tsupport_smul_subset_right (fun _ => t) _).trans hωV, fun x => ?_⟩
          change euclideanCovectorNorm (t • (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ 1
          rw [hsmul, ht, inv_mul_le_iff₀ hs0, mul_one]
          exact (hC x).trans hs.le
        have h := (X.le_massOn hadm).trans (ENNReal.ofReal_toReal (hX V hV).ne).ge
        rwa [ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, map_smul, smul_eq_mul] at h
      have h₁ := hb s⁻¹ (abs_of_pos (inv_pos.2 hs0))
      have h₂ := hb (-s⁻¹) (by rw [abs_neg, abs_of_pos (inv_pos.2 hs0)])
      rw [inv_mul_le_iff₀ hs0, mul_comm] at h₁
      rw [neg_mul_comm, inv_mul_le_iff₀ hs0, mul_comm] at h₂
      exact abs_le.2 ⟨by linarith, h₁⟩
    have hlim : Tendsto (fun n : ℕ => (X.massOn V).toReal * (C + 1 / ((n : ℝ) + 1))) atTop
        (𝓝 ((X.massOn V).toReal * C)) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_add C).const_mul
        (X.massOn V).toReal
    exact ge_of_tendsto' hlim fun n => key _ (lt_add_of_pos_right C Nat.one_div_pos_of_nat)
  have hclose : ∀ (φ : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k) V₁ V₂, IsCompactlyContainedOpen V₁ U →
      IsCompactlyContainedOpen V₂ U → ∀ (η ζ : TestFormOn U k) (a b : ℝ),
      tsupport (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ V₁ →
      tsupport (ζ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ V₂ →
      (∀ x, euclideanCovectorNorm (φ x - (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ a) →
      (∀ x, euclideanCovectorNorm (φ x - (ζ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ b) →
      |X η - X ζ| ≤ (X.massOn (V₁ ∪ V₂)).toReal * (a + b) := by
    intro φ V₁ V₂ hV₁ hV₂ η ζ a b hη hζ ha hb
    rw [← map_sub X.toAlgebraicCurrent η ζ]
    refine hmass _ (hunion V₁ V₂ hV₁ hV₂) (η - ζ) (a + b) ?_ fun x =>
      (htri (φ x) ((η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)
        ((ζ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)).trans (add_le_add (ha x) (hb x))
    exact (closure_mono (Function.support_sub _ _)).trans
      (closure_union.subset.trans (union_subset_union hη hζ))
  have hconv : ∀ (φ : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k) V, IsCompactlyContainedOpen V U →
      ∀ (ζ : ℕ → TestFormOn U k) (d : ℕ → ℝ),
      (∀ j, tsupport (ζ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ V) → Tendsto d atTop (𝓝 0) →
      (∀ j x, euclideanCovectorNorm (φ x - (ζ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ d j) →
      ∃ r, Tendsto (fun j => X (ζ j)) atTop (𝓝 r) := by
    intro φ V hV ζ d hζV hd hζ
    have hMd : Tendsto (fun j => (X.massOn (V ∪ V)).toReal * d j) atTop (𝓝 0) := by
      simpa using hd.const_mul (X.massOn (V ∪ V)).toReal
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hMd).2 (ε / 2) (half_pos hε))
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    calc |X (ζ n) - X (ζ N)| ≤ (X.massOn (V ∪ V)).toReal * (d n + d N) :=
          hclose φ V V hV hV (ζ n) (ζ N) (d n) (d N) (hζV n) (hζV N) (hζ n) (hζ N)
      _ = (X.massOn (V ∪ V)).toReal * d n + (X.massOn (V ∪ V)).toReal * d N := mul_add _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hN n hn) (hN N le_rfl)
      _ = ε := add_halves ε
  let IsLim : (EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k) → ℝ → Prop := fun φ r =>
    ∃ V, IsCompactlyContainedOpen V U ∧ ∃ (ζ : ℕ → TestFormOn U k) (d : ℕ → ℝ),
      (∀ j, tsupport (ζ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ V) ∧ Tendsto d atTop (𝓝 0) ∧
      (∀ j x, euclideanCovectorNorm (φ x - (ζ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ d j) ∧
      Tendsto (fun j => X (ζ j)) atTop (𝓝 r)
  have huniq : ∀ φ r s, IsLim φ r → IsLim φ s → r = s := by
    rintro φ r s ⟨V₁, hV₁, ζ₁, d₁, hs₁, hd₁, ha₁, hl₁⟩ ⟨V₂, hV₂, ζ₂, d₂, hs₂, hd₂, ha₂, hl₂⟩
    have h0 : Tendsto (fun j => X (ζ₁ j) - X (ζ₂ j)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun j => (Real.norm_eq_abs _).le.trans
        (hclose φ V₁ V₂ hV₁ hV₂ (ζ₁ j) (ζ₂ j) (d₁ j) (d₂ j) (hs₁ j) (hs₂ j) (ha₁ j)
          (ha₂ j))) ?_
      simpa using (hd₁.add hd₂).const_mul (X.massOn (V₁ ∪ V₂)).toReal
    exact sub_eq_zero.1 (tendsto_nhds_unique (hl₁.sub hl₂) h0)
  obtain ⟨L, hL⟩ : ∃ L : (EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k) → ℝ, ∀ φ r, IsLim φ r → L φ = r :=
    ⟨fun φ => Classical.epsilon (IsLim φ), fun φ r hr =>
      huniq φ _ _ (Classical.epsilon_spec ⟨r, hr⟩) hr⟩
  have happ : ∀ φ : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k, Continuous φ → HasCompactSupport φ →
      ∀ V, IsCompactlyContainedOpen V U → tsupport φ ⊆ V →
      ∃ ζ : ℕ → TestFormOn U k, (∀ j, tsupport (ζ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ V) ∧
        ∀ j x, euclideanCovectorNorm (φ x - (ζ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤
          1 / ((j : ℝ) + 1) := by
    intro φ hφ hφc V hV hφV
    choose ζ hζV hζ using fun j : ℕ =>
      exists_testForm_norm_sub_le P k U V φ hV.1
        (subset_closure.trans hV.2.2) hφ hφc hφV (1 / ((j : ℝ) + 1)) Nat.one_div_pos_of_nat
    exact ⟨ζ, hζV, hζ⟩
  have hexists : ∀ φ : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k, Continuous φ → HasCompactSupport φ →
      tsupport φ ⊆ U → ∃ r, IsLim φ r := by
    intro φ hφ hφc hφU
    obtain ⟨V, hV, hφV⟩ := hnbhd _ hφc hφU
    obtain ⟨ζ, hζV, hζ⟩ := happ φ hφ hφc V hV hφV
    obtain ⟨r, hr⟩ := hconv φ V hV ζ _ hζV tendsto_one_div_add_atTop_nhds_zero_nat hζ
    exact ⟨r, V, hV, ζ, _, hζV, tendsto_one_div_add_atTop_nhds_zero_nat, hζ, hr⟩
  refine ⟨L, fun ω => ?_, fun φ ψ hφ hφc hφU hψ hψc hψU => ?_,
    fun c φ hφ hφc hφU => ?_, fun K hK hKU => ?_⟩
  · obtain ⟨V, hV, hωV⟩ := hnbhd _ ω.2.1.2 ω.2.2
    exact hL _ _ ⟨V, hV, fun _ => ω, fun _ => 0, fun _ => hωV, tendsto_const_nhds,
      fun _ x => by simp, tendsto_const_nhds⟩
  · obtain ⟨r₁, V₁, hV₁, ζ₁, d₁, hs₁, hd₁, ha₁, hl₁⟩ := hexists φ hφ hφc hφU
    obtain ⟨r₂, V₂, hV₂, ζ₂, d₂, hs₂, hd₂, ha₂, hl₂⟩ := hexists ψ hψ hψc hψU
    rw [hL φ r₁ ⟨V₁, hV₁, ζ₁, d₁, hs₁, hd₁, ha₁, hl₁⟩,
      hL ψ r₂ ⟨V₂, hV₂, ζ₂, d₂, hs₂, hd₂, ha₂, hl₂⟩]
    refine hL _ _ ⟨V₁ ∪ V₂, hunion V₁ V₂ hV₁ hV₂, fun j => ζ₁ j + ζ₂ j,
      fun j => d₁ j + d₂ j, fun j => ?_, by simpa using hd₁.add hd₂, fun j x => ?_, ?_⟩
    · exact (tsupport_add (ζ₁ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) (ζ₂ j)).trans
        (union_subset_union (hs₁ j) (hs₂ j))
    · exact (hadd (φ x) (ψ x) ((ζ₁ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)
        ((ζ₂ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)).trans (add_le_add (ha₁ j x) (ha₂ j x))
    · simpa only [map_add] using hl₁.add hl₂
  · obtain ⟨r, V, hV, ζ, d, hs, hd, ha, hl⟩ := hexists φ hφ hφc hφU
    rw [hL φ r ⟨V, hV, ζ, d, hs, hd, ha, hl⟩]
    refine hL _ _ ⟨V, hV, fun j => c • ζ j, fun j => |c| * d j,
      fun j => (tsupport_smul_subset_right (fun _ => c) _).trans (hs j),
      by simpa using hd.const_mul |c|, fun j x => ?_, ?_⟩
    · have e : (c • φ) x - ((c • ζ j : TestFormOn U k) : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x =
          c • (φ x - (ζ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) := (smul_sub c _ _).symm
      rw [e, hsmul]
      exact mul_le_mul_of_nonneg_left (ha j x) (abs_nonneg c)
    · simpa only [map_smul, smul_eq_mul] using hl.const_mul c
  · obtain ⟨V, hV, hKV⟩ := hnbhd K hK hKU
    refine ⟨(X.massOn V).toReal * 2, fun φ hφ hφK hφ1 => ?_⟩
    have hφc : HasCompactSupport φ := hK.of_isClosed_subset (isClosed_tsupport φ) hφK
    obtain ⟨ζ, hζV, hζ⟩ := happ φ hφ hφc V hV (hφK.trans hKV)
    obtain ⟨r, hr⟩ := hconv φ V hV ζ _ hζV tendsto_one_div_add_atTop_nhds_zero_nat hζ
    rw [hL φ r ⟨V, hV, ζ, _, hζV, tendsto_one_div_add_atTop_nhds_zero_nat, hζ, hr⟩]
    refine le_of_tendsto' hr.abs fun j => hmass V hV (ζ j) 2 (hζV j) fun x => ?_
    have h1 : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    calc euclideanCovectorNorm ((ζ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)
        ≤ euclideanCovectorNorm (φ x) +
            euclideanCovectorNorm (φ x - (ζ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) := hle _ _
      _ ≤ 1 + 1 := add_le_add (hφ1 x) ((hζ j x).trans h1)
      _ = 2 := one_add_one_eq_two
private theorem ofReal_integral_le_massOn : ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (μ : Measure (EuclideanSpace ℝ (Fin P))) (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k), (∀ ω : TestFormOn U k, Integrable (fun x => v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) μ) → (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → μ K < ∞) → (∀ (x : EuclideanSpace ℝ (Fin P)) (α : Covector (EuclideanSpace ℝ (Fin P)) k), |v x α| ≤ euclideanCovectorNorm α) → ∀ (A : Set (EuclideanSpace ℝ (Fin P))) (S : CurrentOn U k), (∀ ω : TestFormOn U k, S ω = ∫ x in A, v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ) → ∀ W : Set (EuclideanSpace ℝ (Fin P)), IsOpen W → W ⊆ U → ∀ φ : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ W → (∀ x, euclideanCovectorNorm (φ x) ≤ 1) → ENNReal.ofReal (∫ x in A, v x (φ x) ∂μ) ≤ S.massOn W := by
  intro P k U μ v hint hfin hv A S hS W hW hWU φ hφc hφs hφW hφ1
  obtain ⟨N, J, hJ⟩ := exists_linearEquiv_euclideanCovectorNorm_eq P k
  have hadd : ∀ α β : Covector (EuclideanSpace ℝ (Fin P)) k,
      euclideanCovectorNorm (α + β) ≤ euclideanCovectorNorm α + euclideanCovectorNorm β := by
    intro α β
    rw [hJ, hJ, hJ, map_add]
    exact norm_add_le _ _
  have hsmul : ∀ (c : ℝ) (α : Covector (EuclideanSpace ℝ (Fin P)) k),
      euclideanCovectorNorm (c • α) = |c| * euclideanCovectorNorm α := by
    intro c α
    rw [hJ, hJ, map_smul, norm_smul, Real.norm_eq_abs]
  obtain ⟨V, hVo, hφV, hVW, hVc⟩ := exists_open_between_and_isCompact_closure hφs hW hφW
  have hKU : closure V ⊆ U := hVW.trans hWU
  have hμK : μ (closure V) < ∞ := hfin _ hVc hKU
  have hVU : V ⊆ U := subset_closure.trans hKU
  obtain ⟨δ, hδpos, hδlim⟩ : ∃ δ : ℕ → ℝ, (∀ j, 0 < δ j) ∧ Tendsto δ atTop (𝓝 0) :=
    ⟨fun j => 1 / ((j : ℝ) + 1), fun j => by positivity, tendsto_one_div_add_atTop_nhds_zero_nat⟩
  have hη : ∀ j : ℕ, ∃ η : TestFormOn U k, tsupport (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ V ∧
      ∀ x, euclideanCovectorNorm (φ x - (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ δ j := fun j =>
    exists_testForm_norm_sub_le P k U V φ hVo hVU hφc hφs hφV (δ j) (hδpos j)
  choose η hηV hηφ using hη
  obtain ⟨ζ, hζx⟩ : ∃ ζ : ℕ → TestFormOn U k, ∀ j x,
      (ζ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = (1 + δ j)⁻¹ • (η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x :=
    ⟨fun j => (1 + δ j)⁻¹ • η j, fun j x => rfl⟩
  have hpos : ∀ j, 0 < 1 + δ j := fun j => by linarith [hδpos j]
  have hηle : ∀ j x, euclideanCovectorNorm ((η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ 1 + δ j := by
    intro j x
    calc euclideanCovectorNorm ((η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)
        = euclideanCovectorNorm (φ x + -(φ x - (η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) := by
          congr 1
          abel
      _ ≤ euclideanCovectorNorm (φ x) +
            euclideanCovectorNorm (-(φ x - (η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) := hadd _ _
      _ ≤ 1 + δ j := by
          rw [euclideanCovectorNorm_neg]
          exact add_le_add (hφ1 x) (hηφ j x)
  have hadm : ∀ j, ζ j ∈ massAdmissibleOn U k W := by
    intro j
    refine ⟨?_, fun x => ?_⟩
    · have hfun : (ζ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) =
          fun x => (1 + δ j)⁻¹ • (η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x := funext (hζx j)
      rw [hfun]
      exact (tsupport_smul_subset_right (fun _ => (1 + δ j)⁻¹) _).trans
        ((hηV j).trans (subset_closure.trans hVW))
    · rw [hζx, hsmul, abs_of_pos (inv_pos.mpr (hpos j))]
      calc (1 + δ j)⁻¹ * euclideanCovectorNorm ((η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)
          ≤ (1 + δ j)⁻¹ * (1 + δ j) :=
            mul_le_mul_of_nonneg_left (hηle j x) (inv_nonneg.mpr (hpos j).le)
        _ = 1 := inv_mul_cancel₀ (hpos j).ne'
  have hclose : ∀ j x,
      euclideanCovectorNorm ((ζ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x - φ x) ≤ 2 * δ j := by
    intro j x
    have e : (ζ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x - φ x =
        ((1 + δ j)⁻¹ - 1) • (η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x +
          -(φ x - (η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) := by
      rw [hζx]
      module
    have habs : |(1 + δ j)⁻¹ - 1| = δ j / (1 + δ j) := by
      have h : (1 + δ j)⁻¹ - 1 = -(δ j / (1 + δ j)) := by
        linear_combination mul_inv_cancel₀ (hpos j).ne'
      rw [h, abs_neg, abs_of_pos (div_pos (hδpos j) (hpos j))]
    have h2 : δ j / (1 + δ j) * euclideanCovectorNorm ((η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)
        ≤ δ j :=
      calc δ j / (1 + δ j) * euclideanCovectorNorm ((η j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)
          ≤ δ j / (1 + δ j) * (1 + δ j) :=
            mul_le_mul_of_nonneg_left (hηle j x) (div_pos (hδpos j) (hpos j)).le
        _ = δ j := div_mul_cancel₀ _ (hpos j).ne'
    rw [e]
    refine (hadd _ _).trans ?_
    rw [euclideanCovectorNorm_neg, hsmul, habs]
    linarith [hηφ j x]
  have hζ0 : ∀ j x, x ∉ V → (ζ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0 := fun j x hx => by
    rw [hζx, image_eq_zero_of_notMem_tsupport fun h => hx (hηV j h), smul_zero]
  have hlim : Tendsto (fun j => S (ζ j)) atTop (𝓝 (∫ x in A, v x (φ x) ∂μ)) := by
    simp only [hS]
    refine tendsto_integral_of_dominated_convergence
      (F := fun j x => v x ((ζ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) (f := fun x => v x (φ x))
      ((closure V).indicator fun _ => (1 : ℝ))
      (fun j => (hint (ζ j)).aestronglyMeasurable.restrict)
      ((integrable_indicator_iff isClosed_closure.measurableSet).mpr
        (integrableOn_const ((Measure.restrict_apply_le A (closure V)).trans_lt hμK).ne))
      (fun j => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · by_cases hx : x ∈ V
      · rw [indicator_of_mem (subset_closure hx), Real.norm_eq_abs]
        exact (hv x _).trans ((hadm j).2 x)
      · rw [hζ0 j x hx, map_zero, norm_zero]
        exact indicator_nonneg (fun _ _ => zero_le_one) x
    · have h2δ : Tendsto (fun j => 2 * δ j) atTop (𝓝 0) := by
        simpa using hδlim.const_mul 2
      have h0 : Tendsto (fun j => v x ((ζ j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) - v x (φ x))
          atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun j => ?_) h2δ
        rw [← map_sub, Real.norm_eq_abs]
        exact (hv x _).trans (hclose j x)
      simpa using h0.add_const (v x (φ x))
  exact le_of_tendsto' (ENNReal.tendsto_ofReal hlim) fun j => S.le_massOn (hadm j)
private theorem exists_compactlySupportedContinuousMap_functional :
    ∀ (P N : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ L : (EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)) → ℝ,
      (∀ f g : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N), Continuous f → HasCompactSupport f →
        tsupport f ⊆ U → Continuous g → HasCompactSupport g → tsupport g ⊆ U →
        L (f + g) = L f + L g) →
      (∀ (c : ℝ) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)), Continuous f → HasCompactSupport f →
        tsupport f ⊆ U → L (c • f) = c * L f) →
      (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → ∃ B : ℝ,
        ∀ f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N), Continuous f → tsupport f ⊆ K →
          (∀ x, ‖f x‖ ≤ 1) → L f ≤ B) →
      ∃ L' : CompactlySupportedContinuousMap ↥U (EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] ℝ,
        (∀ K : Set ↥U, IsCompact K → ∃ B : ℝ,
          ∀ g : CompactlySupportedContinuousMap ↥U (EuclideanSpace ℝ (Fin N)),
            (∀ y, ‖g y‖ ≤ 1) → tsupport g ⊆ K → L' g ≤ B) ∧
        ∀ f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N), Continuous f → HasCompactSupport f →
          tsupport f ⊆ U →
          ∃ g : CompactlySupportedContinuousMap ↥U (EuclideanSpace ℝ (Fin N)),
            (∀ y : ↥U, g y = f ↑y) ∧ L f = L' g := by
  intro P N U hU L hadd hsmul hbd
  set E : CompactlySupportedContinuousMap ↥U (EuclideanSpace ℝ (Fin N)) →
      EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N) := fun g => Function.extend Subtype.val (⇑g) 0
  have hEval : ∀ g x (hx : x ∈ U), E g x = g ⟨x, hx⟩ := fun g x hx =>
    Subtype.val_injective.extend_apply (⇑g) 0 ⟨x, hx⟩
  have hEout : ∀ g x, x ∉ U → E g x = 0 := fun g x hx =>
    Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => hx (hy ▸ y.2)
  have hEsupp : ∀ g, tsupport (E g) ⊆ Subtype.val '' tsupport g := fun g =>
    g.hasCompactSupport.tsupport_extend_zero_subset continuous_subtype_val
  have hEU : ∀ g, tsupport (E g) ⊆ U := fun g =>
    (hEsupp g).trans (Subtype.coe_image_subset _ _)
  have hEcpt : ∀ g, HasCompactSupport (E g) := fun g =>
    g.hasCompactSupport.extend_zero continuous_subtype_val
  have hEcont : ∀ g, Continuous (E g) := fun g =>
    HasCompactSupport.continuous_extend_zero hU g.continuous g.hasCompactSupport
  have hEadd : ∀ g h, E (g + h) = E g + E h := by
    intro g h; funext x
    by_cases hx : x ∈ U
    · simp only [Pi.add_apply, hEval _ x hx, CompactlySupportedContinuousMap.add_apply]
    · simp only [Pi.add_apply, hEout _ x hx, add_zero]
  have hEsmul : ∀ (c : ℝ) g, E (c • g) = c • E g := by
    intro c g; funext x
    by_cases hx : x ∈ U
    · simp only [Pi.smul_apply, hEval _ x hx, CompactlySupportedContinuousMap.smul_apply]
    · simp only [Pi.smul_apply, hEout _ x hx, smul_zero]
  let L' : CompactlySupportedContinuousMap ↥U (EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] ℝ :=
    { toFun := fun g => L (E g)
      map_add' := fun g h => by
        change L (E (g + h)) = L (E g) + L (E h)
        rw [hEadd]
        exact hadd _ _ (hEcont g) (hEcpt g) (hEU g) (hEcont h) (hEcpt h) (hEU h)
      map_smul' := fun c g => by
        change L (E (c • g)) = c * L (E g)
        rw [hEsmul]
        exact hsmul c _ (hEcont g) (hEcpt g) (hEU g) }
  refine ⟨L', fun K hK => ?_, fun f hf hfc hfU => ?_⟩
  · obtain ⟨B, hB⟩ := hbd (Subtype.val '' K) (hK.image continuous_subtype_val)
      (Subtype.coe_image_subset _ _)
    refine ⟨B, fun g hg hgK => hB (E g) (hEcont g) ((hEsupp g).trans (image_mono hgK)) fun x => ?_⟩
    by_cases hx : x ∈ U
    · rw [hEval g x hx]; exact hg _
    · rw [hEout g x hx, norm_zero]; exact zero_le_one
  · have hcpt : HasCompactSupport (f ∘ Subtype.val : ↥U → EuclideanSpace ℝ (Fin N)) := by
      refine HasCompactSupport.intro (K := Subtype.val ⁻¹' tsupport f) ?_ fun y hy => ?_
      · exact (Topology.IsInducing.subtypeVal.isCompact_preimage_iff
          (hfU.trans Subtype.range_coe.symm.subset)).2 hfc
      · exact image_eq_zero_of_notMem_tsupport (f := f) hy
    let g : CompactlySupportedContinuousMap ↥U (EuclideanSpace ℝ (Fin N)) :=
      ⟨⟨f ∘ Subtype.val, hf.comp continuous_subtype_val⟩, hcpt⟩
    refine ⟨g, fun y => rfl, ?_⟩
    change L f = L (E g)
    congr 1
    funext x
    by_cases hx : x ∈ U
    · rw [hEval g x hx]; rfl
    · rw [hEout g x hx]
      exact image_eq_zero_of_notMem_tsupport fun h => hx (hfU h)
private theorem riesz_representation_vectorFunctional : ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] (N : ℕ) (L : CompactlySupportedContinuousMap Y (EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] ℝ), (∀ K : Set Y, IsCompact K → ∃ B : ℝ, ∀ g : CompactlySupportedContinuousMap Y (EuclideanSpace ℝ (Fin N)), (∀ y, ‖g y‖ ≤ 1) → tsupport g ⊆ K → L g ≤ B) → ∃ (m : Measure Y) (ν : Y → EuclideanSpace ℝ (Fin N)), (∀ K : Set Y, IsCompact K → m K < ∞) ∧ Measurable ν ∧ (∀ y, ‖ν y‖ ≤ 1) ∧ (∀ᵐ y ∂m, ‖ν y‖ = 1) ∧ ∀ g : CompactlySupportedContinuousMap Y (EuclideanSpace ℝ (Fin N)), L g = ∫ y, inner ℝ (g y) (ν y) ∂m := by
  intro Y _ _ _ _ _ _ N L hL
  have key : ∀ ℓ : CompactlySupportedContinuousMap Y ℝ →ₗ[ℝ] ℝ,
      (∀ f : CompactlySupportedContinuousMap Y ℝ≥0, ∃ B : ℝ,
        ∀ φ : CompactlySupportedContinuousMap Y ℝ≥0, φ ≤ f → ℓ φ.toReal ≤ B) →
      ∃ Λ : CompactlySupportedContinuousMap Y ℝ →ₚ[ℝ] ℝ,
        ∀ f : CompactlySupportedContinuousMap Y ℝ, 0 ≤ f → ℓ f ≤ Λ f := by
    intro ℓ hB
    let S : CompactlySupportedContinuousMap Y ℝ≥0 → ℝ := fun f =>
      sSup ((fun φ : CompactlySupportedContinuousMap Y ℝ≥0 => ℓ φ.toReal) '' Set.Iic f)
    have hzero : (0 : CompactlySupportedContinuousMap Y ℝ≥0).toReal = 0 := by ext; simp
    have hle : ∀ f φ, φ ≤ f → ℓ φ.toReal ≤ S f := by
      intro f φ hφ
      obtain ⟨B, hB⟩ := hB f
      exact le_csSup ⟨B, by rintro _ ⟨ψ, hψ, rfl⟩; exact hB ψ hψ⟩ ⟨φ, hφ, rfl⟩
    have hsup : ∀ f c, (∀ φ, φ ≤ f → ℓ φ.toReal ≤ c) → S f ≤ c := by
      intro f c h
      exact csSup_le ⟨_, 0, fun y => zero_le, rfl⟩ (by rintro _ ⟨φ, hφ, rfl⟩; exact h φ hφ)
    have hS0 : ∀ f, 0 ≤ S f := fun f => by
      simpa [hzero] using hle f 0 (fun y => zero_le)
    have hadd : ∀ f g, S (f + g) = S f + S g := by
      intro f g
      refine le_antisymm (hsup _ _ fun φ hφ => ?_) ?_
      · obtain ⟨φ₂, hφ₂⟩ := CompactlySupportedContinuousMap.exists_add_of_le
          (inf_le_left : φ ⊓ f ≤ φ)
        have h2 : φ₂ ≤ g := by
          intro y
          have e := DFunLike.congr_fun hφ₂ y
          have hy := hφ y
          simp only [CompactlySupportedContinuousMap.add_apply,
            CompactlySupportedContinuousMap.inf_apply] at e hy
          rcases le_total (φ y) (f y) with h | h
          · rw [inf_eq_left.2 h] at e
            have : φ₂ y = 0 := by simpa using e
            rw [this]; exact zero_le
          · rw [inf_eq_right.2 h] at e
            rw [← e] at hy
            exact le_of_add_le_add_left hy
        calc ℓ φ.toReal = ℓ (φ ⊓ f).toReal + ℓ φ₂.toReal := by
              rw [← map_add, ← CompactlySupportedContinuousMap.toReal_add, hφ₂]
          _ ≤ S f + S g := add_le_add (hle _ _ inf_le_right) (hle _ _ h2)
      · have h1 : ∀ φ, φ ≤ f → ℓ φ.toReal + S g ≤ S (f + g) := by
          intro φ hφ
          have := hsup g (S (f + g) - ℓ φ.toReal) fun ψ hψ => by
            have := hle (f + g) (φ + ψ) fun y => add_le_add (hφ y) (hψ y)
            rw [CompactlySupportedContinuousMap.toReal_add, map_add] at this
            linarith
          linarith
        have := hsup f (S (f + g) - S g) fun φ hφ => by linarith [h1 φ hφ]
        linarith
    have hsmul_le : ∀ (c : ℝ≥0) f, S (c • f) ≤ c * S f := by
      intro c f
      rcases eq_or_ne c 0 with rfl | hc
      · refine hsup _ _ fun φ hφ => ?_
        have : φ = 0 := by
          ext y
          have := hφ y
          simp only [zero_smul, CompactlySupportedContinuousMap.zero_apply] at this
          simpa using le_antisymm this zero_le
        simp [this, hzero]
      · refine hsup _ _ fun φ hφ => ?_
        have h1 : c⁻¹ • φ ≤ f := by
          intro y
          have := hφ y
          simp only [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul] at this ⊢
          rwa [inv_mul_le_iff₀ (pos_iff_ne_zero.2 hc)]
        have h2 : c • (c⁻¹ • φ) = φ := by rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
        calc ℓ φ.toReal = c * ℓ (c⁻¹ • φ).toReal := by
              conv_lhs => rw [← h2]
              rw [CompactlySupportedContinuousMap.toReal_smul, NNReal.smul_def, map_smul,
                smul_eq_mul]
          _ ≤ c * S f := mul_le_mul_of_nonneg_left (hle _ _ h1) c.2
    have hsmul : ∀ (c : ℝ≥0) f, S (c • f) = c * S f := by
      intro c f
      refine le_antisymm (hsmul_le c f) ?_
      rcases eq_or_ne c 0 with rfl | hc
      · rw [NNReal.coe_zero, zero_mul]; exact hS0 _
      · have := hsmul_le c⁻¹ (c • f)
        rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
        calc (c : ℝ) * S f ≤ c * (c⁻¹ * S (c • f)) := mul_le_mul_of_nonneg_left this c.2
          _ = S (c • f) := by
            rw [← mul_assoc, ← NNReal.coe_mul, mul_inv_cancel₀ hc, NNReal.coe_one, one_mul]
    let Λ₀ : CompactlySupportedContinuousMap Y ℝ≥0 →ₗ[ℝ≥0] ℝ≥0 :=
      { toFun := fun f => Real.toNNReal (S f)
        map_add' := fun f g => by rw [hadd, Real.toNNReal_add (hS0 f) (hS0 g)]
        map_smul' := fun c f => by
          rw [hsmul, Real.toNNReal_mul c.coe_nonneg, Real.toNNReal_coe, RingHom.id_apply, smul_eq_mul] }
    refine ⟨CompactlySupportedContinuousMap.toRealPositiveLinear Λ₀, fun f hf => ?_⟩
    have hf' : f.nnrealPart.toReal = f := by
      ext y
      have hfy : 0 ≤ f y := by simpa using hf y
      simp [hfy]
    rw [← hf', CompactlySupportedContinuousMap.eq_toRealPositiveLinear_toReal]
    exact (hle _ _ le_rfl).trans (Real.le_coe_toNNReal _)
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hb : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  let mk : CompactlySupportedContinuousMap Y ℝ → EuclideanSpace ℝ (Fin N) →
      CompactlySupportedContinuousMap Y (EuclideanSpace ℝ (Fin N)) := fun ψ v =>
    ψ.compLeft ⟨fun t => t • v, continuous_id.smul continuous_const⟩
  have mk_apply : ∀ ψ v y, mk ψ v y = ψ y • v := fun ψ v y =>
    CompactlySupportedContinuousMap.compLeft_apply (by simp) ψ y
  let ℓ : EuclideanSpace ℝ (Fin N) → CompactlySupportedContinuousMap Y ℝ →ₗ[ℝ] ℝ := fun v =>
    { toFun := fun ψ => L (mk ψ v)
      map_add' := fun ψ φ => by
        rw [← map_add]
        congr 1
        exact CompactlySupportedContinuousMap.ext fun y => by simp [mk_apply, add_smul]
      map_smul' := fun c ψ => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        exact CompactlySupportedContinuousMap.ext fun y => by simp [mk_apply, smul_smul] }
  have hbound : ∀ i, ∀ f : CompactlySupportedContinuousMap Y ℝ≥0, ∃ B : ℝ,
      ∀ φ : CompactlySupportedContinuousMap Y ℝ≥0, φ ≤ f → ℓ (b i) φ.toReal ≤ B := by
    intro i f
    obtain ⟨B, hB⟩ := hL (tsupport f) f.hasCompactSupport
    obtain ⟨C, hC⟩ : ∃ C, ∀ y, ‖f.toReal y‖ ≤ C :=
      (map_continuous f.toReal).bounded_above_of_compact_support f.toReal.hasCompactSupport
    have hc : 0 < |C| + 1 := by positivity
    refine ⟨(|C| + 1) * B, fun φ hφ => ?_⟩
    have hφf : ∀ y, (φ y : ℝ) ≤ |C| + 1 := fun y => by
      have h1 : (φ y : ℝ) ≤ f y := NNReal.coe_le_coe.2 (hφ y)
      have h2 := hC y
      rw [CompactlySupportedContinuousMap.toReal_apply, Real.norm_eq_abs] at h2
      linarith [le_abs_self C, le_abs_self (f y : ℝ)]
    have hnorm : ∀ y, ‖mk ((|C| + 1)⁻¹ • φ.toReal) (b i) y‖ ≤ 1 := fun y => by
      rw [mk_apply, norm_smul, hb, mul_one, CompactlySupportedContinuousMap.smul_apply,
        CompactlySupportedContinuousMap.toReal_apply, smul_eq_mul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      rw [inv_mul_le_iff₀ hc, mul_one]
      exact hφf y
    have hsupp : tsupport (mk ((|C| + 1)⁻¹ • φ.toReal) (b i)) ⊆ tsupport f := by
      refine closure_mono fun y hy => ?_
      rw [Function.mem_support] at hy ⊢
      contrapose! hy
      have : φ y = 0 := le_antisymm ((hφ y).trans hy.le) zero_le
      simp [mk_apply, this]
    have h := hB _ hnorm hsupp
    change ℓ (b i) ((|C| + 1)⁻¹ • φ.toReal) ≤ B at h
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hc] at h
    exact h
  choose Λ hΛ using fun i => key (ℓ (b i)) (hbound i)
  let Q : Fin N → CompactlySupportedContinuousMap Y ℝ →ₚ[ℝ] ℝ := fun i =>
    PositiveLinearMap.mk₀ ((Λ i).toLinearMap - ℓ (b i)) fun f hf => by
      simpa using hΛ i f hf
  have hℓ : ∀ i ψ, ℓ (b i) ψ =
      ∫ y, ψ y ∂(RealRMK.rieszMeasure (Λ i)) - ∫ y, ψ y ∂(RealRMK.rieszMeasure (Q i)) := by
    intro i ψ
    rw [RealRMK.integral_rieszMeasure, RealRMK.integral_rieszMeasure]
    change _ = _ - ((Λ i) ψ - ℓ (b i) ψ)
    ring
  let μ₀ : Measure Y := ∑ i, (RealRMK.rieszMeasure (Λ i) + RealRMK.rieszMeasure (Q i))
  have hμ₀ : ∀ s, μ₀ s = ∑ i, (RealRMK.rieszMeasure (Λ i) s + RealRMK.rieszMeasure (Q i) s) := by
    intro s
    simp only [μ₀, Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_add, Pi.add_apply]
  have : IsFiniteMeasureOnCompacts μ₀ := ⟨fun K hK => by
    rw [hμ₀]
    exact ENNReal.sum_lt_top.2 fun i _ =>
      ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
  have hPle : ∀ i, RealRMK.rieszMeasure (Λ i) ≤ μ₀ := fun i => Measure.le_iff'.2 fun s => by
    rw [hμ₀]
    exact le_self_add.trans (Finset.single_le_sum
      (f := fun j => RealRMK.rieszMeasure (Λ j) s + RealRMK.rieszMeasure (Q j) s)
      (fun j _ => zero_le) (Finset.mem_univ i))
  have hQle : ∀ i, RealRMK.rieszMeasure (Q i) ≤ μ₀ := fun i => Measure.le_iff'.2 fun s => by
    rw [hμ₀]
    exact le_add_self.trans (Finset.single_le_sum
      (f := fun j => RealRMK.rieszMeasure (Λ j) s + RealRMK.rieszMeasure (Q j) s)
      (fun j _ => zero_le) (Finset.mem_univ i))
  have transfer : ∀ (μ' : Measure Y) [IsFiniteMeasureOnCompacts μ'], μ' ≤ μ₀ →
      ∀ ψ : CompactlySupportedContinuousMap Y ℝ,
        Integrable (fun y => (μ'.rnDeriv μ₀ y).toReal • ψ y) μ₀ ∧
        ∫ y, ψ y ∂μ' = ∫ y, (μ'.rnDeriv μ₀ y).toReal • ψ y ∂μ₀ := by
    intro μ' _ hle ψ
    have hwd : μ₀.withDensity (μ'.rnDeriv μ₀) = μ' := by
      have h := Measure.rnDeriv_add_singularPart μ' μ₀
      rwa [Measure.singularPart_eq_zero_of_ac (Measure.absolutelyContinuous_of_le hle),
        add_zero] at h
    have hint : Integrable ψ (μ₀.withDensity (μ'.rnDeriv μ₀)) := by
      rw [hwd]
      exact (map_continuous ψ).integrable_of_hasCompactSupport ψ.hasCompactSupport
    refine ⟨(integrable_withDensity_iff_integrable_smul' (Measure.measurable_rnDeriv _ _)
      (Measure.rnDeriv_lt_top _ _)).1 hint, ?_⟩
    calc ∫ y, ψ y ∂μ' = ∫ y, ψ y ∂(μ₀.withDensity (μ'.rnDeriv μ₀)) := by rw [hwd]
      _ = _ := integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
          (Measure.rnDeriv_lt_top _ _) _
  let a : Fin N → Y → ℝ := fun i y => ((RealRMK.rieszMeasure (Λ i)).rnDeriv μ₀ y).toReal -
    ((RealRMK.rieszMeasure (Q i)).rnDeriv μ₀ y).toReal
  let w : Y → EuclideanSpace ℝ (Fin N) := fun y => ∑ i, a i y • b i
  have hw : Measurable w := Finset.measurable_sum _ fun i _ =>
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal.sub
      (Measure.measurable_rnDeriv _ _).ennreal_toReal).smul_const _
  have hrep : ∀ g : CompactlySupportedContinuousMap Y (EuclideanSpace ℝ (Fin N)),
      L g = ∫ y, inner ℝ (g y) (w y) ∂μ₀ := by
    intro g
    let gc : Fin N → CompactlySupportedContinuousMap Y ℝ := fun i =>
      g.compLeft ⟨fun v => inner ℝ (b i) v, continuous_const.inner continuous_id⟩
    have gc_apply : ∀ i y, gc i y = inner ℝ (b i) (g y) := fun i y =>
      CompactlySupportedContinuousMap.compLeft_apply (by simp) g y
    have hg : g = ∑ i, mk (gc i) (b i) := by
      refine CompactlySupportedContinuousMap.ext fun y => ?_
      rw [CompactlySupportedContinuousMap.sum_apply]
      simp only [mk_apply, gc_apply]
      exact (b.sum_repr' (g y)).symm
    have hP := fun i => transfer _ (hPle i) (gc i)
    have hQ := fun i => transfer _ (hQle i) (gc i)
    calc L g = ∑ i, ℓ (b i) (gc i) := by
          conv_lhs => rw [hg]
          rw [map_sum]
          rfl
      _ = ∑ i, ∫ y, (((RealRMK.rieszMeasure (Λ i)).rnDeriv μ₀ y).toReal • gc i y -
            ((RealRMK.rieszMeasure (Q i)).rnDeriv μ₀ y).toReal • gc i y) ∂μ₀ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hℓ, (hP i).2, (hQ i).2, integral_sub (hP i).1 (hQ i).1]
      _ = ∫ y, ∑ i, (((RealRMK.rieszMeasure (Λ i)).rnDeriv μ₀ y).toReal • gc i y -
            ((RealRMK.rieszMeasure (Q i)).rnDeriv μ₀ y).toReal • gc i y) ∂μ₀ :=
          (integral_finsetSum _ fun i _ => (hP i).1.sub (hQ i).1).symm
      _ = ∫ y, inner ℝ (g y) (w y) ∂μ₀ := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          simp only [w, a, inner_sum, real_inner_smul_right, gc_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [real_inner_comm]
          ring
  have hbe : ∀ i, ‖b i‖ₑ = 1 := fun i => by
    rw [← ofReal_norm, hb i, ENNReal.ofReal_one]
  refine ⟨μ₀.withDensity fun y => ‖w y‖ₑ, fun y => ‖w y‖⁻¹ • w y, fun K hK => ?_,
    hw.norm.inv.smul hw, fun y => ?_, ?_, fun g => ?_⟩
  · calc (μ₀.withDensity fun y => ‖w y‖ₑ) K = ∫⁻ y in K, ‖w y‖ₑ ∂μ₀ :=
          withDensity_apply _ hK.isClosed.measurableSet
      _ ≤ ∫⁻ y in K, ∑ i, ((RealRMK.rieszMeasure (Λ i)).rnDeriv μ₀ y +
            (RealRMK.rieszMeasure (Q i)).rnDeriv μ₀ y) ∂μ₀ := by
          refine lintegral_mono fun y =>
            (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [enorm_smul, hbe i, mul_one]
          refine enorm_sub_le.trans (add_le_add ?_ ?_) <;>
            rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg] <;> exact ENNReal.ofReal_toReal_le
      _ = ∑ i, (∫⁻ y in K, (RealRMK.rieszMeasure (Λ i)).rnDeriv μ₀ y ∂μ₀ +
            ∫⁻ y in K, (RealRMK.rieszMeasure (Q i)).rnDeriv μ₀ y ∂μ₀) := by
          rw [lintegral_finsetSum']
          · exact Finset.sum_congr rfl fun i _ =>
              lintegral_add_left (Measure.measurable_rnDeriv _ _) _
          · exact fun i _ => ((Measure.measurable_rnDeriv _ _).add
              (Measure.measurable_rnDeriv _ _)).aemeasurable
      _ < ∞ := ENNReal.sum_lt_top.2 fun i _ => ENNReal.add_lt_top.2
          ⟨((withDensity_apply_le _ _).trans (Measure.le_iff'.1
              (Measure.withDensity_rnDeriv_le _ _) K)).trans_lt hK.measure_lt_top,
            ((withDensity_apply_le _ _).trans (Measure.le_iff'.1
              (Measure.withDensity_rnDeriv_le _ _) K)).trans_lt hK.measure_lt_top⟩
  · change ‖‖w y‖⁻¹ • w y‖ ≤ 1
    rw [norm_smul, norm_inv, norm_norm]
    rcases eq_or_ne ‖w y‖ 0 with h | h
    · rw [h, inv_zero, zero_mul]
      exact zero_le_one
    · rw [inv_mul_cancel₀ h]
  · refine (ae_withDensity_iff hw.enorm).2 (ae_of_all _ fun y hy => ?_)
    change ‖‖w y‖⁻¹ • w y‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (enorm_ne_zero.1 hy))]
  · rw [hrep g, integral_withDensity_eq_integral_toReal_smul hw.enorm
      (ae_of_all _ fun y => enorm_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change inner ℝ (g y) (w y) = (‖w y‖ₑ).toReal • inner ℝ (g y) (‖w y‖⁻¹ • w y)
    rw [toReal_enorm, smul_eq_mul, real_inner_smul_right]
    rcases eq_or_ne ‖w y‖ 0 with h | h
    · rw [norm_eq_zero.1 h, inner_zero_right, mul_zero, mul_zero]
    · rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]
private theorem exists_measure_pushforward_subtype :
    ∀ (P N : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U →
      ∀ (m : Measure ↥U) (ν₁ : ↥U → EuclideanSpace ℝ (Fin N)),
      (∀ K : Set ↥U, IsCompact K → m K < ∞) → Measurable ν₁ → (∀ y, ‖ν₁ y‖ ≤ 1) →
      (∀ᵐ y ∂m, ‖ν₁ y‖ = 1) →
      ∃ (μ : Measure (EuclideanSpace ℝ (Fin P))) (ν : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)), Measurable ν ∧
        μ Uᶜ = 0 ∧ (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → μ K < ∞) ∧
        (∀ x, ‖ν x‖ ≤ 1) ∧ (∀ᵐ x ∂μ, ‖ν x‖ = 1) ∧
        ∀ f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N), Continuous f → HasCompactSupport f →
          tsupport f ⊆ U → Integrable (fun x => inner ℝ (f x) (ν x)) μ ∧
            ∫ x, inner ℝ (f x) (ν x) ∂μ = ∫ y, inner ℝ (f ↑y) (ν₁ y) ∂m := by
  intro P N U hU m ν₁ hm hν₁ hle hae
  have hι : MeasurableEmbedding (Subtype.val : ↥U → EuclideanSpace ℝ (Fin P)) :=
    MeasurableEmbedding.subtype_coe hU.measurableSet
  set ν : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N) := Function.extend Subtype.val ν₁ 0
  have hνval : ∀ y : ↥U, ν y = ν₁ y := fun y => Subtype.val_injective.extend_apply ν₁ 0 y
  have hνout : ∀ x, x ∉ U → ν x = 0 := fun x hx =>
    Function.extend_apply' _ _ _ fun ⟨y, hy⟩ => hx (hy ▸ y.2)
  have hνm : Measurable ν := hι.measurable_extend hν₁ measurable_zero
  have hνle : ∀ x, ‖ν x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ U
    · rw [← Subtype.coe_mk x hx, hνval]; exact hle _
    · rw [hνout x hx, norm_zero]; exact zero_le_one
  have hfin : ∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → m.map Subtype.val K < ∞ := by
    intro K hK hKU
    rw [hι.map_apply]
    exact hm _ ((Topology.IsInducing.subtypeVal.isCompact_preimage_iff
      (hKU.trans Subtype.range_coe.symm.subset)).2 hK)
  refine ⟨m.map Subtype.val, ν, hνm, ?_, hfin, hνle, ?_, fun f hf hfc hfU => ⟨?_, ?_⟩⟩
  · rw [hι.map_apply, Subtype.preimage_coe_compl, measure_empty]
  · exact hι.ae_map_iff.2 (hae.mono fun y hy => by rw [hνval]; exact hy)
  · have hFm : Measurable fun x => inner ℝ (f x) (ν x) :=
      continuous_inner.measurable.comp (hf.measurable.prodMk hνm)
    obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
    have hsupp : Function.support (fun x => inner ℝ (f x) (ν x)) ⊆ tsupport f := by
      intro x hx
      by_contra h
      exact hx (by simp only [image_eq_zero_of_notMem_tsupport h, inner_zero_left])
    refine (integrableOn_iff_integrable_of_support_subset hsupp).1
      (Measure.integrableOn_of_bounded (hfin _ hfc hfU).ne hFm.aestronglyMeasurable
        (M := C) (ae_of_all _ fun x => ?_))
    calc ‖inner ℝ (f x) (ν x)‖ ≤ ‖f x‖ * ‖ν x‖ := norm_inner_le_norm _ _
      _ ≤ ‖f x‖ := mul_le_of_le_one_right (norm_nonneg _) (hνle x)
      _ ≤ C := hC x
  · rw [hι.integral_map]
    simp only [hνval]
private theorem exists_measure_vectorField_representation :
    ∀ (P N : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ L : (EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)) → ℝ,
      (∀ f g : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N), Continuous f → HasCompactSupport f →
        tsupport f ⊆ U → Continuous g → HasCompactSupport g → tsupport g ⊆ U →
        L (f + g) = L f + L g) →
      (∀ (c : ℝ) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)), Continuous f → HasCompactSupport f →
        tsupport f ⊆ U → L (c • f) = c * L f) →
      (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → ∃ B : ℝ,
        ∀ f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N), Continuous f → tsupport f ⊆ K →
          (∀ x, ‖f x‖ ≤ 1) → L f ≤ B) →
      ∃ (μ : Measure (EuclideanSpace ℝ (Fin P))) (ν : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)), Measurable ν ∧
        μ Uᶜ = 0 ∧ (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → μ K < ∞) ∧
        (∀ x, ‖ν x‖ ≤ 1) ∧ (∀ᵐ x ∂μ, ‖ν x‖ = 1) ∧
        ∀ f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N), Continuous f → HasCompactSupport f →
          tsupport f ⊆ U →
          Integrable (fun x => inner ℝ (f x) (ν x)) μ ∧
            L f = ∫ x, inner ℝ (f x) (ν x) ∂μ := by
  intro P N U hU L hadd hsmul hbd
  obtain ⟨L', hL'bd, hL'f⟩ := exists_compactlySupportedContinuousMap_functional P N U hU L hadd hsmul hbd
  have : LocallyCompactSpace ↥U := hU.locallyCompactSpace
  obtain ⟨m, ν₁, hmK, hν₁, hν₁le, hν₁ae, hrep⟩ :=
    riesz_representation_vectorFunctional ↥U N L' hL'bd
  obtain ⟨μ, ν, hν, hμU, hμK, hνle, hνae, hpush⟩ :=
    exists_measure_pushforward_subtype P N U hU m ν₁ hmK hν₁ hν₁le hν₁ae
  refine ⟨μ, ν, hν, hμU, hμK, hνle, hνae, fun f hf hfc hfU => ?_⟩
  obtain ⟨hint, hμm⟩ := hpush f hf hfc hfU
  obtain ⟨g, hg, hLg⟩ := hL'f f hf hfc hfU
  refine ⟨hint, ?_⟩
  rw [hLg, hrep g, hμm]
  simp only [hg]
theorem riesz_continuous_forms :
    ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ L : (EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k) → ℝ,
      (∀ φ ψ : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k, Continuous φ → HasCompactSupport φ →
        tsupport φ ⊆ U → Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
          L (φ + ψ) = L φ + L ψ) →
      (∀ (c : ℝ) (φ : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k), Continuous φ → HasCompactSupport φ →
        tsupport φ ⊆ U → L (c • φ) = c * L φ) →
      (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → ∃ B : ℝ, ∀ φ : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k,
        Continuous φ → tsupport φ ⊆ K → (∀ x, euclideanCovectorNorm (φ x) ≤ 1) → |L φ| ≤ B) →
      ∃ (μ : Measure (EuclideanSpace ℝ (Fin P))) (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k),
        (∀ φ : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k, Continuous φ → HasCompactSupport φ →
          tsupport φ ⊆ U → Integrable (fun x => v x (φ x)) μ ∧ L φ = ∫ x, v x (φ x) ∂μ) ∧
        μ Uᶜ = 0 ∧ (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → μ K < ∞) ∧
        (∀ (x : EuclideanSpace ℝ (Fin P)) (α : Covector (EuclideanSpace ℝ (Fin P)) k), |v x α| ≤ euclideanCovectorNorm α) ∧
        (∀ α : Covector (EuclideanSpace ℝ (Fin P)) k, Measurable (fun x => v x α)) ∧
        ∀ᵐ x ∂μ, ∃ α : Covector (EuclideanSpace ℝ (Fin P)) k, euclideanCovectorNorm α ≤ 1 ∧ v x α = 1 := by
  intro P k U hU L hadd hsmul hbd
  obtain ⟨N, J, hJ⟩ := exists_linearEquiv_euclideanCovectorNorm_eq P k
  have : FiniteDimensional ℝ (Covector (EuclideanSpace ℝ (Fin P)) k) := J.symm.finiteDimensional
  let Jc : Covector (EuclideanSpace ℝ (Fin P)) k ≃L[ℝ] EuclideanSpace ℝ (Fin N) := J.toContinuousLinearEquiv
  have hJsymm : ∀ h, euclideanCovectorNorm (J.symm h) = ‖h‖ := fun h => by
    rw [hJ, J.apply_symm_apply]
  have hcont : ∀ f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N), Continuous f →
      Continuous (fun x => J.symm (f x)) := fun f hf => Jc.symm.continuous.comp hf
  have hcpt : ∀ f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N), HasCompactSupport f →
      HasCompactSupport (fun x => J.symm (f x)) := fun f hf => hf.comp_left (map_zero J.symm)
  have htsupp : ∀ f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N),
      tsupport (fun x => J.symm (f x)) ⊆ tsupport f := fun f =>
    tsupport_comp_subset (map_zero J.symm) f
  obtain ⟨μ, ν, hν, hμU, hμK, hνle, hνone, hrep⟩ :=
    exists_measure_vectorField_representation P N U hU (fun f => L (fun x => J.symm (f x)))
      (by
        intro f g hf hfc hfU hg hgc hgU
        have hfg : (fun x => J.symm ((f + g) x)) =
            (fun x => J.symm (f x)) + (fun x => J.symm (g x)) := by
          funext x
          simp
        rw [hfg]
        exact hadd _ _ (hcont f hf) (hcpt f hfc) ((htsupp f).trans hfU)
          (hcont g hg) (hcpt g hgc) ((htsupp g).trans hgU))
      (by
        intro c f hf hfc hfU
        have hcf : (fun x => J.symm ((c • f) x)) = c • (fun x => J.symm (f x)) := by
          funext x
          simp
        rw [hcf]
        exact hsmul c _ (hcont f hf) (hcpt f hfc) ((htsupp f).trans hfU))
      (by
        intro K hK hKU
        obtain ⟨B, hB⟩ := hbd K hK hKU
        refine ⟨B, fun f hf hfK hf1 => ?_⟩
        exact (le_abs_self _).trans (hB _ (hcont f hf) ((htsupp f).trans hfK)
          (fun x => (hJsymm (f x)).le.trans (hf1 x))))
  let v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k := fun x =>
    (innerSL ℝ (ν x)).comp (Jc : Covector (EuclideanSpace ℝ (Fin P)) k →L[ℝ] EuclideanSpace ℝ (Fin N))
  have hv : ∀ x α, v x α = inner ℝ (ν x) (J α) := fun x α => rfl
  refine ⟨μ, v, ?_, hμU, hμK, ?_, ?_, ?_⟩
  · intro φ hφ hφc hφU
    obtain ⟨hint, hLf⟩ := hrep (fun x => J (φ x)) (Jc.continuous.comp hφ)
      (hφc.comp_left (map_zero J)) ((tsupport_comp_subset (map_zero J) φ).trans hφU)
    have heq : (fun x => inner ℝ (J (φ x)) (ν x)) = fun x => v x (φ x) := by
      funext x
      rw [hv, real_inner_comm]
    have hLφ : (fun x => J.symm (J (φ x))) = φ := by
      funext x
      exact J.symm_apply_apply (φ x)
    rw [heq] at hint hLf
    rw [hLφ] at hLf
    exact ⟨hint, hLf⟩
  · intro x α
    rw [hv, hJ]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hνle x))
  · intro α
    exact ((continuous_id.inner continuous_const).measurable).comp hν
  · filter_upwards [hνone] with x hx
    refine ⟨J.symm (ν x), (hJsymm (ν x)).trans_le hx.le, ?_⟩
    rw [hv, J.apply_symm_apply, real_inner_self_eq_norm_sq, hx, one_pow]
theorem restriction_is_current : ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (μ : Measure (EuclideanSpace ℝ (Fin P))) (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k), (∀ ω : TestFormOn U k, Integrable (fun x => v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) μ) → (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → μ K < ∞) → (∀ (x : EuclideanSpace ℝ (Fin P)) (α : Covector (EuclideanSpace ℝ (Fin P)) k), |v x α| ≤ euclideanCovectorNorm α) → ∀ A : Set (EuclideanSpace ℝ (Fin P)), ∃ S : CurrentOn U k, ∀ ω : TestFormOn U k, S ω = ∫ x in A, v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ := by
  intro P k U μ v hint hfin hv A
  obtain ⟨C, hC0, hcmp⟩ : ∃ C : ℝ, 0 ≤ C ∧
      ∀ α : Covector (EuclideanSpace ℝ (Fin P)) k, euclideanCovectorNorm α ≤ C * ‖α‖ := by
    refine ⟨Real.sqrt (Fintype.card (Fin k → Fin P)), Real.sqrt_nonneg _, fun α => ?_⟩
    unfold euclideanCovectorNorm
    rw [← Real.sqrt_sq (norm_nonneg α), ← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    calc _ ≤ ∑ _I : Fin k → Fin P, ‖α‖ ^ 2 := by
          refine Finset.sum_le_sum fun I _ => ?_
          split_ifs
          · have h := α.le_opNorm fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i)
            simp only [EuclideanSpace.basisFun_apply, PiLp.norm_single, norm_one,
              Finset.prod_const_one, mul_one, Real.norm_eq_abs] at h ⊢
            exact sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
          · positivity
      _ = (Fintype.card (Fin k → Fin P) : ℝ) * ‖α‖ ^ 2 := by simp
  let S₀ : TestFormOn U k →ₗ[ℝ] ℝ :=
    { toFun := fun ω => ∫ x in A, v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ
      map_add' := fun ω η => by
        simp only [Submodule.coe_add, Pi.add_apply, map_add]
        exact integral_add (hint ω).restrict (hint η).restrict
      map_smul' := fun c ω => by
        simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul c _ }
  refine ⟨⟨S₀, fun ωs hconv => ?_⟩, fun ω => rfl⟩
  obtain ⟨K, hKc, hKU, hsupp, -, hunif⟩ := hconv
  have hKm : MeasurableSet K := hKc.measurableSet
  have hμK : μ K < ∞ := hfin K hKc hKU
  set c : ℝ := C * μ.real K + 1 with hc
  have hc0 : 0 < c := add_pos_of_nonneg_of_pos (mul_nonneg hC0 measureReal_nonneg) one_pos
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j₀, hj₀⟩ :=
    (Metric.tendstoUniformlyOn_iff.mp (hunif 0) (ε / c) (div_pos hε hc0)).exists_forall_of_atTop
  refine ⟨j₀, fun j hj => ?_⟩
  have hbound : ∀ x, ‖v x ((ωs j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)‖ ≤
      K.indicator (fun _ => C * (ε / c)) x := by
    intro x
    by_cases hx : x ∈ K
    · have hd := hj₀ j hj x hx
      have h00 : iteratedFDeriv ℝ 0
          ((0 : TestFormOn U k) : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0 := by
        simp
      rw [h00, dist_zero_left, norm_iteratedFDeriv_zero] at hd
      rw [indicator_of_mem hx, Real.norm_eq_abs]
      calc |v x ((ωs j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)|
          ≤ euclideanCovectorNorm ((ωs j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) := hv x _
        _ ≤ C * ‖(ωs j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x‖ := hcmp _
        _ ≤ C * (ε / c) := mul_le_mul_of_nonneg_left hd.le hC0
    · have hz : (ωs j : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hx (hsupp j h)
      rw [indicator_of_notMem hx, hz, map_zero, norm_zero]
  have hgi : Integrable (K.indicator fun _ => C * (ε / c)) (μ.restrict A) :=
    (integrable_indicator_iff hKm).mpr
      (integrableOn_const ((Measure.restrict_apply_le A K).trans_lt hμK).ne)
  have hI := norm_integral_le_of_norm_le hgi (Eventually.of_forall hbound)
  rw [integral_indicator_const _ hKm, smul_eq_mul] at hI
  have hAK : (μ.restrict A).real K ≤ μ.real K :=
    ENNReal.toReal_mono hμK.ne (Measure.restrict_apply_le A K)
  rw [dist_zero_right]
  calc ‖S₀ (ωs j)‖ ≤ (μ.restrict A).real K * (C * (ε / c)) := hI
    _ ≤ μ.real K * (C * (ε / c)) :=
        mul_le_mul_of_nonneg_right hAK (mul_nonneg hC0 (div_pos hε hc0).le)
    _ = C * μ.real K * ε / c := by ring
    _ < ε := by
        rw [div_lt_iff₀ hc0, hc]
        nlinarith
private theorem exists_testForm_integral_gt : ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (μ : Measure (EuclideanSpace ℝ (Fin P))) (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k), (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → μ K < ∞) → (∀ (x : EuclideanSpace ℝ (Fin P)) (α : Covector (EuclideanSpace ℝ (Fin P)) k), |v x α| ≤ euclideanCovectorNorm α) → (∀ α : Covector (EuclideanSpace ℝ (Fin P)) k, Measurable (fun x => v x α)) → (∀ᵐ x ∂μ, ∃ α : Covector (EuclideanSpace ℝ (Fin P)) k, euclideanCovectorNorm α ≤ 1 ∧ v x α = 1) → ∀ A : Set (EuclideanSpace ℝ (Fin P)), MeasurableSet A → ∀ W : Set (EuclideanSpace ℝ (Fin P)), IsOpen W → W ⊆ U → ∀ c : ℝ≥0∞, c < μ (W ∩ A) → ∃ φ : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k, Continuous φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ W ∧ (∀ x, euclideanCovectorNorm (φ x) ≤ 1) ∧ c < ENNReal.ofReal (∫ x in A, v x (φ x) ∂μ) := by
  intro P k U μ v hμK hv hvm hunit A hA W hW hWU c hc
  obtain ⟨N, J, hJ⟩ := exists_linearEquiv_euclideanCovectorNorm_eq P k
  obtain ⟨u, hum, hu1, hu_ae, hvu⟩ :=
    exists_unit_vector_field_of_inner_representation P k N μ v J hJ hv hvm hunit
  have hWAG : μ (W ∩ (A ∩ {x | ‖u x‖ = 1})) = μ (W ∩ A) := by
    rw [← Set.inter_assoc]
    exact measure_inter_conull (mem_ae_iff.1 hu_ae)
  obtain ⟨C, hCc, hCsub, hcC, huC⟩ := exists_isCompact_continuousOn_subset P N U μ u hμK hum
    (A ∩ {x | ‖u x‖ = 1}) (hA.inter (measurableSet_eq_fun hum.norm measurable_const)) W hW hWU c
    (by rw [hWAG]; exact hc)
  have hCW : C ⊆ W := hCsub.trans Set.inter_subset_left
  obtain ⟨w, hwc, hw1, hwu⟩ :=
    exists_continuous_extension_norm_le_one P N C u hCc.isClosed huC fun x _ => hu1 x
  obtain ⟨ψ, hψc, hψcs, hψW, hψ01, hψC, hψS⟩ := exists_cutoff_measure_sdiff_lt P U μ hμK C W hCc
    hW hCW hWU (μ C - c) (tsub_pos_of_lt hcC).ne'
  have hψw : ∀ x, ‖ψ x • w x‖ ≤ 1 := fun x => by
    rw [norm_smul, Real.norm_of_nonneg (hψ01 x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψ01 x).2).trans (hw1 x)
  refine ⟨fun x => J.symm (ψ x • w x),
    (LinearMap.continuous_of_finiteDimensional J.symm.toLinearMap).comp (hψc.smul hwc),
    (hψcs.smul_right (f' := w)).comp_left (map_zero J.symm),
    (tsupport_comp_subset (map_zero J.symm) _).trans ((tsupport_smul_subset_left ψ w).trans hψW),
    fun x => ?_, ?_⟩
  · change euclideanCovectorNorm (J.symm (ψ x • w x)) ≤ 1
    rw [hJ, LinearEquiv.apply_symm_apply]
    exact hψw x
  · have hg : ∀ x, v x (J.symm (ψ x • w x)) = inner ℝ (ψ x • w x) (u x) := fun x => by
      rw [hvu, LinearEquiv.apply_symm_apply]
    simp only [hg]
    refine lt_ofReal_integral_of_measure_sdiff_add_lt P μ (fun x => inner ℝ (ψ x • w x) (u x)) A C
      (Function.support ψ) c hA hCc.isClosed.measurableSet hψc.isOpen_support.measurableSet
      (fun x hx => (hCsub hx).2.1)
      ((measure_mono (subset_tsupport ψ)).trans_lt (hμK (tsupport ψ) hψcs (hψW.trans hWU)))
      ((continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin N))).measurable.comp
        ((hψc.smul hwc).measurable.prodMk hum))
      (fun x => (abs_real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (hψw x)).trans (hu1 x)))
      (fun x hx => ?_) (fun x hx => ?_) (lt_tsub_iff_left.1 hψS)
    · have hx1 : ‖u x‖ = 1 := (hCsub hx).2.2
      simp only [hψC x hx, one_smul, hwu x hx, real_inner_self_eq_norm_sq, hx1, one_pow]
    · simp only [Function.notMem_support.1 hx, zero_smul, inner_zero_left]
theorem restriction_massOn_eq : ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (μ : Measure (EuclideanSpace ℝ (Fin P))) (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k), (∀ ω : TestFormOn U k, Integrable (fun x => v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) μ) → (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → μ K < ∞) → (∀ (x : EuclideanSpace ℝ (Fin P)) (α : Covector (EuclideanSpace ℝ (Fin P)) k), |v x α| ≤ euclideanCovectorNorm α) → (∀ α : Covector (EuclideanSpace ℝ (Fin P)) k, Measurable (fun x => v x α)) → (∀ᵐ x ∂μ, ∃ α : Covector (EuclideanSpace ℝ (Fin P)) k, euclideanCovectorNorm α ≤ 1 ∧ v x α = 1) → ∀ A : Set (EuclideanSpace ℝ (Fin P)), MeasurableSet A → ∀ S : CurrentOn U k, (∀ ω : TestFormOn U k, S ω = ∫ x in A, v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ) → ∀ W : Set (EuclideanSpace ℝ (Fin P)), IsOpen W → W ⊆ U → S.massOn W = μ (W ∩ A) := by
  intro P k U μ v hint hfin hv hmeas hae A hA S hS W hW hWU
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨ω, hω, rfl⟩
    have hωm : MeasurableSet (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k)) :=
      (isClosed_tsupport _).measurableSet
    have hpt : ∀ x, ‖v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)‖ₑ ≤
        (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k)).indicator 1 x := by
      intro x
      by_cases hx : x ∈ tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k)
      · rw [indicator_of_mem hx, Pi.one_apply, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_one]
        exact (hv x _).trans (hω.2 x)
      · refine le_of_eq ?_
        rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, map_zero, enorm_zero]
    calc ENNReal.ofReal (S ω)
        = ENNReal.ofReal (∫ x in A, v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ) := by
          rw [hS]
      _ ≤ ‖∫ x in A, v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ‖ₑ := Real.ofReal_le_enorm _
      _ ≤ ∫⁻ x in A, ‖v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)‖ₑ ∂μ :=
          enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ x in A, (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k)).indicator 1 x ∂μ :=
          lintegral_mono hpt
      _ = μ (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ∩ A) := by
          rw [lintegral_indicator_one hωm, Measure.restrict_apply hωm]
      _ ≤ μ (W ∩ A) := measure_mono (inter_subset_inter_left _ hω.1)
  · refine le_of_forall_lt fun c hc => ?_
    obtain ⟨φ, hφc, hφs, hφW, hφ1, hcφ⟩ :=
      exists_testForm_integral_gt P k U μ v hfin hv hmeas hae A hA W hW hWU c hc
    exact hcφ.trans_le (ofReal_integral_le_massOn P k U μ v hint hfin hv A S hS
      W hW hWU φ hφc hφs hφW hφ1)
theorem mass_representation :
    ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ X : CurrentOn U k,
      (∀ W, IsCompactlyContainedOpen W U → X.massOn W < ∞) →
      ∃ (μ : Measure (EuclideanSpace ℝ (Fin P))) (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k),
        CurrentOn.IsMeasureRepresentation X μ v ∧ μ Uᶜ = 0 ∧
        (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → μ K < ∞) ∧
        (∀ (x : EuclideanSpace ℝ (Fin P)) (α : Covector (EuclideanSpace ℝ (Fin P)) k), |v x α| ≤ euclideanCovectorNorm α) ∧
        (∀ A : Set (EuclideanSpace ℝ (Fin P)), MeasurableSet A → ∃ S : CurrentOn U k,
          ∀ ω : TestFormOn U k, S ω = ∫ x in A, v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ) ∧
        ∀ A : Set (EuclideanSpace ℝ (Fin P)), MeasurableSet A → ∀ S : CurrentOn U k,
          (∀ ω : TestFormOn U k,
            S ω = ∫ x in A, v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ) →
          ∀ W : Set (EuclideanSpace ℝ (Fin P)), IsOpen W → W ⊆ U → S.massOn W = μ (W ∩ A) := by
  intro P k U hU X hX
  obtain ⟨L, hLX, hLadd, hLsmul, hLbd⟩ :=
    exists_continuous_extension_of_massOn_lt_top P k U hU X hX
  obtain ⟨μ, v, hLrep, hμU, hμK, hv, hvmeas, hvunit⟩ :=
    riesz_continuous_forms P k U hU L hLadd hLsmul hLbd
  have hrep : CurrentOn.IsMeasureRepresentation X μ v := by
    intro ω
    obtain ⟨hint, hL⟩ := hLrep (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k)
      (ContDiff.continuous ω.property.1.1) ω.property.1.2 ω.property.2
    exact ⟨hint, (hLX ω).symm.trans hL⟩
  have hint : ∀ ω : TestFormOn U k,
      Integrable (fun x => v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) μ := fun ω => (hrep ω).1
  exact ⟨μ, v, hrep, hμU, hμK, hv,
    fun A _ => restriction_is_current P k U μ v hint hμK hv A,
    fun A hA S hS W hW hWU => restriction_massOn_eq P k U μ v hint hμK hv hvmeas
      hvunit A hA S hS W hW hWU⟩

end

end DifferentialGeometry.Analysis.GeometricMeasure.Currents
