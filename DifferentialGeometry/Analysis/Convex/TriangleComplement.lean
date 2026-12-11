module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

public section

open Set Metric

namespace AffineBasis

open Set

variable {ι 𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

theorem convexHull_image_eq_nonneg_coord (b : AffineBasis ι 𝕜 E) (s : Set ι) :
    convexHull 𝕜 (b '' s) =
      {x | (∀ i, 0 ≤ b.coord i x) ∧ ∀ i ∉ s, b.coord i x = 0} := by
  classical
  ext x
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · have hrange : b '' s ⊆ range b := image_subset_range _ _
      have h := convexHull_mono hrange hx
      rw [b.convexHull_eq_nonneg_coord] at h
      exact h
    · intro i hi
      have hsub : convexHull 𝕜 (b '' s) ⊆ (b.coord i) ⁻¹' ({0} : Set 𝕜) := by
        apply convexHull_min
        · rintro _ ⟨j, hj, rfl⟩
          exact b.coord_apply_ne (fun h => hi (h.symm ▸ hj))
        · exact (convex_singleton 0).affine_preimage (b.coord i)
      exact hsub hx
  · rintro ⟨hpos, hzero⟩
    have hx : x ∈ affineSpan 𝕜 (range b) := by
      rw [b.tot]
      exact AffineSubspace.mem_top 𝕜 E x
    obtain ⟨t, w, hw, rfl⟩ := (mem_affineSpan_iff_eq_affineCombination 𝕜 E).mp hx
    have hwpos (i : ι) (hi : i ∈ t) : 0 ≤ w i := by
      simpa only [b.coord_apply_combination_of_mem hi hw] using hpos i
    have hwzero (i : ι) (hi : i ∈ t) (his : i ∉ s) : w i = 0 := by
      simpa only [b.coord_apply_combination_of_mem hi hw] using hzero i his
    let u := t.filter (fun i => i ∈ s)
    have husub : u ⊆ t := Finset.filter_subset _ _
    have houtside (i : ι) (hi : i ∈ t) (hiu : i ∉ u) : w i = 0 :=
      hwzero i hi (fun his => hiu (Finset.mem_filter.mpr ⟨hi, his⟩))
    have huw : ∑ i ∈ u, w i = 1 := (Finset.sum_subset husub houtside).trans hw
    have heq : ∑ i ∈ u, w i • b i = ∑ i ∈ t, w i • b i :=
      Finset.sum_subset husub (fun i hi hiu => by rw [houtside i hi hiu, zero_smul])
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, ← heq,
      ← u.centerMass_eq_of_sum_1 _ huw]
    exact u.centerMass_mem_convexHull (fun i hi => hwpos i (husub hi))
      (by rw [huw]; exact zero_lt_one)
      (fun i hi => mem_image_of_mem b (Finset.mem_filter.mp hi).2)

theorem mem_segment_iff_coord (b : AffineBasis ι 𝕜 E) (i j : ι) {x : E} :
    x ∈ segment 𝕜 (b i) (b j) ↔
      (∀ k, 0 ≤ b.coord k x) ∧ ∀ k, k ≠ i → k ≠ j → b.coord k x = 0 := by
  rw [← convexHull_pair, ← image_pair, b.convexHull_image_eq_nonneg_coord]
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, not_or, and_imp]

theorem mem_segment_of_coord_eq_zero (b : AffineBasis (Fin 3) 𝕜 E)
    {x : E} (h : ∀ j, 0 ≤ b.coord j x) (i : Fin 3) (hi : b.coord i x = 0) :
    x ∈ segment 𝕜 (b (i + 1)) (b (i + 2)) := by
  apply (b.mem_segment_iff_coord _ _).mpr
  refine ⟨h, ?_⟩
  intro j hj₁ hj₂
  fin_cases i <;> fin_cases j <;> simp_all

theorem triangle_complement_sides {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : AffineBasis (Fin 3) ℝ E) {S B : Set E} (hB : IsClosed B)
    (hS : S = B ∪ convexHull ℝ (range b))
    (hattach : B ∩ convexHull ℝ (range b) =
      segment ℝ (b 0) (b 2) ∪ segment ℝ (b 1) (b 2)) :
    let N := (interior S ∩ {p | 0 < b.coord 2 p}) ∪
      (Bᶜ ∩ {p | 0 < b.coord 0 p ∧ 0 < b.coord 1 p})
    IsOpen N ∧ ∀ p ∈ N,
      (p ∈ B ↔ min (b.coord 0 p) (b.coord 1 p) ≤ 0) ∧
      (p ∈ interior B ↔ min (b.coord 0 p) (b.coord 1 p) < 0) ∧
      (p ∈ frontier B ↔ min (b.coord 0 p) (b.coord 1 p) = 0) := by
  let : FiniteDimensional ℝ E := b.finiteDimensional
  let N := (interior S ∩ {p | 0 < b.coord 2 p}) ∪
    (Bᶜ ∩ {p | 0 < b.coord 0 p ∧ 0 < b.coord 1 p})
  have hN : IsOpen N :=
    (isOpen_interior.inter
      (isOpen_lt continuous_const (b.coord 2).continuous_of_finiteDimensional)).union
      (hB.isOpen_compl.inter
        ((isOpen_lt continuous_const (b.coord 0).continuous_of_finiteDimensional).inter
          (isOpen_lt continuous_const (b.coord 1).continuous_of_finiteDimensional)))
  have hweak (p : E) (hpN : p ∈ N) : p ∈ B ↔ min (b.coord 0 p) (b.coord 1 p) ≤ 0 := by
    rcases hpN with hp | hp
    · constructor
      · intro hpB
        by_contra! hpos
        have hpC : p ∈ convexHull ℝ (range b) := by
          rw [b.convexHull_eq_nonneg_coord]
          intro i
          fin_cases i
          · exact (hpos.trans_le (min_le_left _ _)).le
          · exact (hpos.trans_le (min_le_right _ _)).le
          · exact hp.2.le
        have hseg := hattach ▸ (show p ∈ B ∩ convexHull ℝ (range b) from ⟨hpB, hpC⟩)
        rcases hseg with hseg | hseg
        · have hz := ((b.mem_segment_iff_coord 0 2).mp hseg).2 1 (by decide) (by decide)
          exact (hpos.trans_le (min_le_right _ _)).ne' hz
        · have hz := ((b.mem_segment_iff_coord 1 2).mp hseg).2 0 (by decide) (by decide)
          exact (hpos.trans_le (min_le_left _ _)).ne' hz
      · intro hmin
        by_cases hpC : p ∈ convexHull ℝ (range b)
        · have hc : ∀ j, 0 ≤ b.coord j p := by
            rw [b.convexHull_eq_nonneg_coord] at hpC
            exact hpC
          have hseg : p ∈ segment ℝ (b 0) (b 2) ∪ segment ℝ (b 1) (b 2) := by
            rcases min_le_iff.mp hmin with h₀ | h₁
            · exact Or.inr (b.mem_segment_of_coord_eq_zero hc 0 (le_antisymm h₀ (hc 0)))
            · have h := b.mem_segment_of_coord_eq_zero hc 1 (le_antisymm h₁ (hc 1))
              exact Or.inl (by simpa only [Fin.reduceAdd, segment_symm] using h)
          exact ((hattach.symm ▸ hseg) : p ∈ B ∩ convexHull ℝ (range b)).1
        · exact (hS ▸ interior_subset hp.1).resolve_right hpC
    · exact iff_of_false hp.1 (not_le.mpr (lt_min hp.2.1 hp.2.2))
  have hstrict (p : E) (hpN : p ∈ N) :
      p ∈ interior B ↔ min (b.coord 0 p) (b.coord 1 p) < 0 := by
    constructor
    · intro hpB
      by_contra! hmge
      have hpcoords : 0 ≤ b.coord 0 p ∧ 0 ≤ b.coord 1 p :=
        ⟨hmge.trans (min_le_left _ _), hmge.trans (min_le_right _ _)⟩
      let q := AffineMap.lineMap (b 0) (b 1) (1 / 2 : ℝ)
      have hq₀ : b.coord 0 q = 1 / 2 := by
        norm_num [q, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, b.coord_apply]
      have hq₁ : b.coord 1 q = 1 / 2 := by
        norm_num [q, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, b.coord_apply]
      have hp : (0 : ℝ) ∈ (AffineMap.lineMap p q) ⁻¹' (N ∩ interior B) := by
        change AffineMap.lineMap p q 0 ∈ N ∩ interior B
        rw [AffineMap.lineMap_apply_zero]
        exact ⟨hpN, hpB⟩
      obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp
        ((hN.inter isOpen_interior).preimage AffineMap.lineMap_continuous) 0 hp
      let t := min (δ / 2) (1 / 2)
      have ht : 0 < t := lt_min (half_pos hδ) (by norm_num)
      have ht1 : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
      have htδ : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hv := hδV (show t ∈ ball (0 : ℝ) δ from by
        simpa only [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht] using htδ)
      have hpos : 0 < min (b.coord 0 (AffineMap.lineMap p q t))
          (b.coord 1 (AffineMap.lineMap p q t)) := by
        rw [AffineMap.apply_lineMap, hq₀, AffineMap.apply_lineMap, hq₁,
          AffineMap.lineMap_apply_ring, AffineMap.lineMap_apply_ring]
        exact lt_min
          (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) hpcoords.1)
            (mul_pos ht (by norm_num)))
          (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1) hpcoords.2)
            (mul_pos ht (by norm_num)))
      exact (not_le_of_gt hpos) ((hweak _ hv.1).mp (interior_subset hv.2))
    · intro hpmin
      have hV : IsOpen (N ∩ {p | min (b.coord 0 p) (b.coord 1 p) < 0}) :=
        hN.inter (isOpen_lt
          ((b.coord 0).continuous_of_finiteDimensional.min
            (b.coord 1).continuous_of_finiteDimensional) continuous_const)
      have hVB : N ∩ {p | min (b.coord 0 p) (b.coord 1 p) < 0} ⊆ B :=
        fun x hx => (hweak x hx.1).mpr hx.2.le
      exact (hV.subset_interior_iff.mpr hVB) ⟨hpN, hpmin⟩
  refine ⟨hN, fun p hp => ⟨hweak p hp, hstrict p hp, ?_⟩⟩
  rw [hB.frontier_eq]
  change (p ∈ B ∧ p ∉ interior B) ↔ min (b.coord 0 p) (b.coord 1 p) = 0
  rw [hweak p hp, hstrict p hp, not_lt]
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

end AffineBasis
