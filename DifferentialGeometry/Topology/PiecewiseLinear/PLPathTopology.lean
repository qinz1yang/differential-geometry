/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.Combinatorial
public import DifferentialGeometry.Analysis.Calculus.SmoothTransition
public import DifferentialGeometry.Topology.MetricSpace.InjectivePath
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.Compact

@[expose] public section

section

open Set Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem affineMap_apply_eq_interp (A : ℝ →ᵃ[ℝ] F) {p q : ℝ} (hpq : p ≠ q) (x : ℝ) :
    A x = A p + ((x - p) / (q - p)) • (A q - A p) := by
  have hd : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
  have e1 : A x - A p = (x - p) • A.linear 1 := by
    have h := A.linear_apply_vsub x p
    simp only [vsub_eq_sub] at h
    rw [← h, ← LinearMap.map_smul]
    simp
  have e2 : A q - A p = (q - p) • A.linear 1 := by
    have h := A.linear_apply_vsub q p
    simp only [vsub_eq_sub] at h
    rw [← h, ← LinearMap.map_smul]
    simp
  rw [e2, smul_smul, div_mul_cancel₀ _ hd, ← e1]
  abel

theorem convexHull_coe_finset_real {u : Finset ℝ} (hu : u.Nonempty) :
    convexHull ℝ (u : Set ℝ) = Icc (u.min' hu) (u.max' hu) := by
  refine Subset.antisymm (convexHull_min (fun x hx => ⟨u.min'_le x hx, u.le_max' x hx⟩)
    (convex_Icc _ _)) ?_
  rw [← segment_eq_Icc (u.min'_le _ (u.max'_mem hu))]
  exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (u.min'_mem hu))
    (subset_convexHull ℝ _ (u.max'_mem hu))

open Classical in
theorem exists_partition_affineOn_two {f g : ℝ → F}
    (hf : IsPiecewiseAffineOn f (Icc (0 : ℝ) 1)) (hg : IsPiecewiseAffineOn g (Icc (0 : ℝ) 1))
    {δ : ℝ} (hδ : 0 < δ) (T : Finset ℝ) (hT : ∀ x ∈ T, x ∈ Icc (0 : ℝ) 1) :
    ∃ (n : ℕ) (s : ℕ → ℝ), s 0 = 0 ∧ s n = 1 ∧ (∀ i < n, s i < s (i + 1)) ∧
      (∀ i < n, s (i + 1) - s i < δ) ∧ (∀ x ∈ T, ∃ i ≤ n, s i = x) ∧
      (∀ i < n, ∀ x ∈ T, ¬(s i < x ∧ x < s (i + 1))) ∧
      (∀ i < n, ∀ x ∈ Icc (s i) (s (i + 1)),
        f x = f (s i) + ((x - s i) / (s (i + 1) - s i)) • (f (s (i + 1)) - f (s i))) ∧
      (∀ i < n, ∀ x ∈ Icc (s i) (s (i + 1)),
        g x = g (s i) + ((x - s i) / (s (i + 1) - s i)) • (g (s (i + 1)) - g (s i))) := by
  classical
  obtain ⟨K, hKfin, hKspace⟩ :=
    IsPolyhedron.exists_simplicialComplex (isHPolytope_Icc (a := (0 : ℝ)) (b := 1)).isPolyhedron
  let _ : Finite K.faces := hKfin.to_subtype
  obtain ⟨K₀, hK₀, hK₀fin, haff₀⟩ :=
    exists_isSubdivision_affineOn_faces_finite K (fun i : Bool => cond i f g) (by
      intro i
      rw [hKspace]
      cases i
      · exact hg
      · exact hf)
  let _ : Finite K₀.faces := hK₀fin.to_subtype
  obtain ⟨K', hK'sub, hK'fin, -, hK'diam⟩ :=
    exists_isSubdivision_diam_lt K₀ (N := Module.finrank ℝ ℝ)
      (fun t ht => card_le_finrank_succ_of_mem_faces K₀ ht) hδ
  have haff : ∀ i : Bool, ∀ t ∈ K'.faces, ∃ A : ℝ →ᵃ[ℝ] F,
      EqOn (cond i f g) A (convexHull ℝ (t : Set ℝ)) := by
    intro i t ht
    obtain ⟨t₀, ht₀, hsub⟩ := hK'sub.exists_face_subset ht
    obtain ⟨A, hA⟩ := haff₀ i t₀ ht₀
    exact ⟨A, fun x hx => hA (hsub hx)⟩
  have hK' : IsSubdivision K' K := hK'sub.trans hK₀
  have hK'space : K'.space = Icc (0 : ℝ) 1 := by rw [hK'.space_eq, hKspace]
  set P : Finset ℝ := hK'fin.toFinset.biUnion id ∪ T with hPdef
  have hmemP : ∀ x, (∃ u ∈ K'.faces, x ∈ u) → x ∈ P := by
    intro x ⟨u, hu, hx⟩
    rw [hPdef, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inl ⟨u, hK'fin.mem_toFinset.mpr hu, hx⟩
  have hPsub : ∀ x ∈ P, x ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    rw [hPdef, Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with ⟨u, hu, hxu⟩ | hxT
    · rw [← hK'space]
      exact K'.convexHull_subset_space (hK'fin.mem_toFinset.mp hu) (subset_convexHull ℝ _ hxu)
    · exact hT x hxT
  have hend : ∀ y ∈ Icc (0 : ℝ) 1, (∀ z ∈ Icc (0 : ℝ) 1, y ≤ z) ∨ (∀ z ∈ Icc (0 : ℝ) 1, z ≤ y) →
      y ∈ P := by
    intro y hy hext
    obtain ⟨u, hu, hyu⟩ := K'.mem_space_iff.mp (by rw [hK'space]; exact hy)
    have hune : u.Nonempty := K'.nonempty_of_mem_faces hu
    rw [convexHull_coe_finset_real hune] at hyu
    have husub : ∀ z ∈ u, z ∈ Icc (0 : ℝ) 1 := fun z hz =>
      hPsub z (hmemP z ⟨u, hu, hz⟩)
    rcases hext with h | h
    · have : y = u.min' hune := le_antisymm (h _ (husub _ (u.min'_mem hune))) hyu.1
      rw [this]
      exact hmemP _ ⟨u, hu, u.min'_mem hune⟩
    · have : y = u.max' hune := le_antisymm hyu.2 (h _ (husub _ (u.max'_mem hune)))
      rw [this]
      exact hmemP _ ⟨u, hu, u.max'_mem hune⟩
  have h0P : (0 : ℝ) ∈ P := hend 0 ⟨le_rfl, zero_le_one⟩ (Or.inl fun z hz => hz.1)
  have h1P : (1 : ℝ) ∈ P := hend 1 ⟨zero_le_one, le_rfl⟩ (Or.inr fun z hz => hz.2)
  have hN2 : 2 ≤ P.card := Finset.one_lt_card.mpr ⟨0, h0P, 1, h1P, by norm_num⟩
  set N := P.card with hNdef
  set e := P.orderIsoOfFin (rfl : P.card = N) with hedef
  set s : ℕ → ℝ := fun i => if h : i < N then ((e ⟨i, h⟩ : ℝ)) else 1 with hsdef
  have hsval : ∀ i, ∀ h : i < N, s i = ((e ⟨i, h⟩ : ℝ)) := by
    intro i h
    rw [hsdef]
    simp only [dite_eq_left h]
  have hsmem : ∀ i, ∀ h : i < N, s i ∈ P := by
    intro i h
    rw [hsval i h]
    exact (e ⟨i, h⟩).2
  have hsmono : ∀ i j, ∀ (hi : i < N) (hj : j < N), i < j → s i < s j := by
    intro i j hi hj hij
    rw [hsval i hi, hsval j hj]
    exact e.lt_iff_lt.mpr (by exact hij)
  have hsmin : ∀ x ∈ P, s 0 ≤ x := by
    intro x hx
    rw [hsval 0 (by omega)]
    have := e.monotone (show (⟨0, by omega⟩ : Fin N) ≤ e.symm ⟨x, hx⟩ from
      Fin.le_def.mpr (Nat.zero_le _))
    rw [e.apply_symm_apply] at this
    exact this
  have hsmax : ∀ x ∈ P, x ≤ s (N - 1) := by
    intro x hx
    rw [hsval (N - 1) (by omega)]
    have hlt := (e.symm ⟨x, hx⟩).is_lt
    have := e.monotone (show e.symm ⟨x, hx⟩ ≤ (⟨N - 1, by omega⟩ : Fin N) from
      Fin.le_def.mpr (show ((e.symm ⟨x, hx⟩ : Fin N) : ℕ) ≤ N - 1 by omega))
    rw [e.apply_symm_apply] at this
    exact this
  have hs0 : s 0 = 0 := le_antisymm (hsmin 0 h0P) (hPsub _ (hsmem 0 (by omega))).1
  have hsn : s (N - 1) = 1 := le_antisymm (hPsub _ (hsmem (N - 1) (by omega))).2 (hsmax 1 h1P)
  have hgap : ∀ i, i + 1 < N → ∀ x ∈ P, ¬(s i < x ∧ x < s (i + 1)) := by
    rintro i hi1 x hx ⟨h1, h2⟩
    rw [hsval i (by omega)] at h1
    rw [hsval (i + 1) hi1] at h2
    have k1 : (⟨i, by omega⟩ : Fin N) < e.symm ⟨x, hx⟩ := by
      rw [← e.lt_iff_lt, e.apply_symm_apply]
      exact h1
    have k2 : e.symm ⟨x, hx⟩ < (⟨i + 1, hi1⟩ : Fin N) := by
      rw [← e.lt_iff_lt, e.apply_symm_apply]
      exact h2
    simp only [Fin.lt_def] at k1 k2
    omega
  have hcell : ∀ i, i < N - 1 → ∃ u ∈ K'.faces,
      Icc (s i) (s (i + 1)) ⊆ convexHull ℝ (u : Set ℝ) := by
    intro i hi
    have hi1 : i + 1 < N := by omega
    have hlt : s i < s (i + 1) := hsmono i (i + 1) (by omega) hi1 (by omega)
    have hm : (s i + s (i + 1)) / 2 ∈ Icc (0 : ℝ) 1 := by
      have h1 := hPsub _ (hsmem i (by omega))
      have h2 := hPsub _ (hsmem (i + 1) hi1)
      exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
    obtain ⟨u, hu, hmu⟩ := K'.mem_space_iff.mp (by rw [hK'space]; exact hm)
    have hune := K'.nonempty_of_mem_faces hu
    rw [convexHull_coe_finset_real hune] at hmu
    refine ⟨u, hu, ?_⟩
    rw [convexHull_coe_finset_real hune]
    refine Icc_subset_Icc ?_ ?_
    · by_contra hcon
      push Not at hcon
      exact hgap i hi1 (u.min' hune) (hmemP _ ⟨u, hu, u.min'_mem hune⟩)
        ⟨hcon, lt_of_le_of_lt hmu.1 (by linarith)⟩
    · by_contra hcon
      push Not at hcon
      exact hgap i hi1 (u.max' hune) (hmemP _ ⟨u, hu, u.max'_mem hune⟩)
        ⟨lt_of_lt_of_le (by linarith) hmu.2, hcon⟩
  refine ⟨N - 1, s, hs0, hsn, fun i hi => hsmono i (i + 1) (by omega) (by omega) (by omega),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨u, hu, hsub⟩ := hcell i hi
    have hlt : s i < s (i + 1) := hsmono i (i + 1) (by omega) (by omega) (by omega)
    have hbdd : Bornology.IsBounded (convexHull ℝ (u : Set ℝ)) :=
      isBounded_convexHull.mpr u.finite_toSet.isBounded
    have hd := dist_le_diam_of_mem hbdd (hsub ⟨le_rfl, hlt.le⟩) (hsub ⟨hlt.le, le_rfl⟩)
    rw [Real.dist_eq, abs_of_nonpos (by linarith)] at hd
    have := hK'diam u hu
    linarith
  · intro x hxT
    have hxP : x ∈ P := by rw [hPdef, Finset.mem_union]; exact Or.inr hxT
    refine ⟨(e.symm ⟨x, hxP⟩ : Fin N), by have := (e.symm ⟨x, hxP⟩).is_lt; omega, ?_⟩
    rw [hsval _ (e.symm ⟨x, hxP⟩).is_lt]
    have : e ⟨(e.symm ⟨x, hxP⟩ : Fin N), (e.symm ⟨x, hxP⟩).is_lt⟩ = e (e.symm ⟨x, hxP⟩) := rfl
    rw [this, e.apply_symm_apply]
  · intro i hi x hxT
    refine hgap i (by omega) x ?_
    rw [hPdef, Finset.mem_union]
    exact Or.inr hxT
  · intro i hi x hx
    obtain ⟨u, hu, hsub⟩ := hcell i hi
    obtain ⟨A, hA⟩ := haff true u hu
    have hA' : EqOn f A (convexHull ℝ (u : Set ℝ)) := hA
    have hlt : s i < s (i + 1) := hsmono i (i + 1) (by omega) (by omega) (by omega)
    rw [hA' (hsub hx), hA' (hsub ⟨le_rfl, hlt.le⟩), hA' (hsub ⟨hlt.le, le_rfl⟩)]
    exact affineMap_apply_eq_interp A (ne_of_lt hlt) x
  · intro i hi x hx
    obtain ⟨u, hu, hsub⟩ := hcell i hi
    obtain ⟨A, hA⟩ := haff false u hu
    have hA' : EqOn g A (convexHull ℝ (u : Set ℝ)) := hA
    have hlt : s i < s (i + 1) := hsmono i (i + 1) (by omega) (by omega) (by omega)
    rw [hA' (hsub hx), hA' (hsub ⟨le_rfl, hlt.le⟩), hA' (hsub ⟨hlt.le, le_rfl⟩)]
    exact affineMap_apply_eq_interp A (ne_of_lt hlt) x

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem segment_union_segment_of_mem_segment {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z w q : E} (hq : q ∈ segment ℝ z w) :
    segment ℝ q z ∪ segment ℝ q w = segment ℝ z w := by
  refine Subset.antisymm (union_subset ?_ ?_) ?_
  · exact (convex_segment z w).segment_subset hq (left_mem_segment ℝ z w)
  · exact (convex_segment z w).segment_subset hq (right_mem_segment ℝ z w)
  · obtain ⟨c, d, hc, hd, hcd, hqe⟩ := hq
    have hc' : c = 1 - d := by linarith
    subst hc'
    rintro x ⟨a, b, ha, hb, hab, rfl⟩
    have ha' : a = 1 - b := by linarith
    subst ha'
    rcases le_total b d with h | h
    · refine Or.inl ?_
      rcases eq_or_lt_of_le hd with hd0 | hd0
      · have hb0 : b = 0 := by linarith
        rw [hb0]
        simpa using right_mem_segment ℝ q z
      · refine ⟨b / d, 1 - b / d, div_nonneg hb hd, ?_, by ring, ?_⟩
        · rw [sub_nonneg, div_le_one hd0]
          exact h
        · rw [← hqe]
          have hd' : d ≠ 0 := ne_of_gt hd0
          match_scalars <;> field_simp
          ring
    · refine Or.inr ?_
      rcases eq_or_lt_of_le hc with hc0 | hc0
      · have hb1 : b = 1 := by linarith
        rw [hb1]
        simpa using right_mem_segment ℝ q w
      · refine ⟨(1 - b) / (1 - d), 1 - (1 - b) / (1 - d), div_nonneg ha hc, ?_, by ring, ?_⟩
        · rw [sub_nonneg, div_le_one hc0]
          linarith
        · rw [← hqe]
          have hc' : (1 : ℝ) - d ≠ 0 := ne_of_gt hc0
          match_scalars <;> field_simp
          ring

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem segment_inter_le_eq_singleton {z w : E} {ℓ : E →ₗ[ℝ] ℝ} {r : ℝ} (hz : ℓ z = r)
    (hw : r < ℓ w) : segment ℝ z w ∩ {x | ℓ x ≤ r} = {z} := by
  apply Subset.antisymm
  · rintro x ⟨⟨a, b, ha, hb, hab, rfl⟩, hx⟩
    simp only [Set.mem_ofPred_eq, map_add, map_smul, hz, smul_eq_mul] at hx
    have hb0 : b = 0 := by
      rcases eq_or_lt_of_le hb with h | h
      · exact h.symm
      · exfalso
        have ha' : a = 1 - b := by linarith
        rw [ha'] at hx
        nlinarith [mul_pos h (sub_pos.mpr hw)]
    have ha1 : a = 1 := by linarith
    rw [hb0, ha1, one_smul, zero_smul, add_zero]
    rfl
  · rintro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨left_mem_segment ℝ x w, by simp [hz]⟩

theorem segment_inter_ge_eq_singleton {z p : E} {ℓ : E →ₗ[ℝ] ℝ} {r : ℝ} (hz : ℓ z = r)
    (hp : ℓ p < r) : segment ℝ z p ∩ {x | r ≤ ℓ x} = {z} := by
  have h := segment_inter_le_eq_singleton (z := z) (w := p) (ℓ := -ℓ) (r := -r)
    (by simp [hz]) (by simp only [LinearMap.neg_apply]; linarith)
  simpa only [LinearMap.neg_apply, neg_le_neg_iff] using h

theorem segment_inter_le_eq_segment {p w z : E} {ℓ : E →ₗ[ℝ] ℝ} {r : ℝ}
    (hzs : z ∈ segment ℝ p w) (hz : ℓ z = r) (hp : ℓ p ≤ r) (hw : r < ℓ w) :
    segment ℝ p w ∩ {x | ℓ x ≤ r} = segment ℝ p z := by
  rw [← segment_union_segment_of_mem_segment hzs, Set.union_inter_distrib_right,
    segment_inter_le_eq_singleton hz hw]
  have h1 : segment ℝ z p ∩ {x : E | ℓ x ≤ r} = segment ℝ z p := by
    rw [Set.inter_eq_left]
    exact (convex_halfSpace_le ℓ.isLinear r).segment_subset (by simp [hz]) hp
  rw [h1, Set.union_eq_left.mpr (Set.singleton_subset_iff.mpr (left_mem_segment ℝ z p)),
    segment_symm]

theorem segment_inter_ge_eq_segment {p w z : E} {ℓ : E →ₗ[ℝ] ℝ} {r : ℝ}
    (hzs : z ∈ segment ℝ p w) (hz : ℓ z = r) (hp : ℓ p < r) (hw : r ≤ ℓ w) :
    segment ℝ p w ∩ {x | r ≤ ℓ x} = segment ℝ z w := by
  have hzs' : z ∈ segment ℝ w p := by rwa [segment_symm]
  have h := segment_inter_le_eq_segment (p := w) (w := p) (z := z) (ℓ := -ℓ) (r := -r) hzs'
    (by simp [hz]) (by simp only [LinearMap.neg_apply]; linarith)
    (by simp only [LinearMap.neg_apply]; linarith)
  rw [segment_symm ℝ w p] at h
  simpa only [LinearMap.neg_apply, neg_le_neg_iff, segment_symm ℝ w z] using h

theorem segment_inter_eq_singleton {p w z : E} {ℓ : E →ₗ[ℝ] ℝ} {r : ℝ}
    (hzs : z ∈ segment ℝ p w) (hz : ℓ z = r) (hp : ℓ p < r) (hw : r < ℓ w) :
    segment ℝ p w ∩ {x | ℓ x = r} = {z} := by
  have hset : {x : E | ℓ x = r} = {x : E | ℓ x ≤ r} ∩ {x : E | r ≤ ℓ x} := by
    ext x
    exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
  rw [hset, ← Set.inter_assoc, segment_inter_le_eq_segment hzs hz hp.le hw, segment_symm,
    segment_inter_ge_eq_singleton hz hp]

theorem segment_subset_of_mem_segment {p d z : E} (hzs : z ∈ segment ℝ p d) :
    segment ℝ p z ⊆ segment ℝ p d :=
  (convex_segment p d).segment_subset (left_mem_segment ℝ p d) hzs

theorem segment_right_subset_of_mem_segment {p d z : E} (hzs : z ∈ segment ℝ p d) :
    segment ℝ z d ⊆ segment ℝ p d :=
  (convex_segment p d).segment_subset hzs (right_mem_segment ℝ p d)

theorem segment_subset_halfSpace_lt {p c : E} {ℓ : E →ₗ[ℝ] ℝ} {r : ℝ} (hp : ℓ p < r)
    (hc : ℓ c < r) : segment ℝ p c ⊆ {x : E | ℓ x < r} :=
  (convex_halfSpace_lt ℓ.isLinear r).segment_subset hp hc

theorem inter_arc_of_subset_halfSpace_le {P : Set E} {ℓ : E →ₗ[ℝ] ℝ} {r : ℝ} {p c d z : E}
    (hP : P ⊆ {x : E | ℓ x ≤ r}) (hpc : segment ℝ p c ⊆ P) (hpzP : segment ℝ p z ⊆ P)
    (hzs : z ∈ segment ℝ p d) (hz : ℓ z = r) (hp : ℓ p ≤ r) (hd : r < ℓ d) :
    P ∩ (segment ℝ p c ∪ segment ℝ p d) = segment ℝ p c ∪ segment ℝ p z := by
  rw [Set.inter_union_distrib_left, Set.inter_eq_right.mpr hpc]
  congr 1
  apply Subset.antisymm
  · rintro x ⟨hxP, hxd⟩
    have hx : x ∈ segment ℝ p d ∩ {y : E | ℓ y ≤ r} := ⟨hxd, hP hxP⟩
    rwa [segment_inter_le_eq_segment hzs hz hp hd] at hx
  · exact fun x hx => ⟨hpzP hx, segment_subset_of_mem_segment hzs hx⟩

theorem inter_arc_of_subset_halfSpace_ge {P : Set E} {ℓ : E →ₗ[ℝ] ℝ} {r : ℝ} {p c d z : E}
    (hP : P ⊆ {x : E | r ≤ ℓ x}) (hzdP : segment ℝ z d ⊆ P) (hzs : z ∈ segment ℝ p d)
    (hz : ℓ z = r) (hp : ℓ p < r) (hc : ℓ c < r) (hd : r ≤ ℓ d) :
    P ∩ (segment ℝ p c ∪ segment ℝ p d) = segment ℝ z d := by
  have hempty : P ∩ segment ℝ p c = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxP, hxc⟩
    have h1 : r ≤ ℓ x := hP hxP
    have h2 : ℓ x < r := segment_subset_halfSpace_lt hp hc hxc
    linarith
  rw [Set.inter_union_distrib_left, hempty, Set.empty_union]
  apply Subset.antisymm
  · rintro x ⟨hxP, hxd⟩
    have hx : x ∈ segment ℝ p d ∩ {y : E | r ≤ ℓ y} := ⟨hxd, hP hxP⟩
    rwa [segment_inter_ge_eq_segment hzs hz hp hd] at hx
  · exact fun x hx => ⟨hzdP hx, segment_right_subset_of_mem_segment hzs hx⟩

theorem inter_arc_of_subset_hyperplane {P : Set E} {ℓ : E →ₗ[ℝ] ℝ} {r : ℝ} {p c d z : E}
    (hP : P ⊆ {x : E | ℓ x = r}) (hzP : z ∈ P) (hzs : z ∈ segment ℝ p d) (hz : ℓ z = r)
    (hp : ℓ p < r) (hc : ℓ c < r) (hd : r < ℓ d) :
    P ∩ (segment ℝ p c ∪ segment ℝ p d) = {z} := by
  have hempty : P ∩ segment ℝ p c = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxP, hxc⟩
    have h1 : ℓ x = r := hP hxP
    have h2 : ℓ x < r := segment_subset_halfSpace_lt hp hc hxc
    linarith
  rw [Set.inter_union_distrib_left, hempty, Set.empty_union]
  apply Subset.antisymm
  · rintro x ⟨hxP, hxd⟩
    have hx : x ∈ segment ℝ p d ∩ {y : E | ℓ y = r} := ⟨hxd, hP hxP⟩
    rwa [segment_inter_eq_singleton hzs hz hp hd] at hx
  · rintro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨hzP, hzs⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Metric Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def smoothRamp (ε r : ℝ) : ℝ := (r + Real.smoothAbs ε r) / 2

theorem contDiff_smoothRamp (ε : ℝ) : ContDiff ℝ ∞ (smoothRamp ε) :=
  (contDiff_id.add (Real.smoothAbs.contDiff ε)).div_const 2

theorem hasDerivAt_smoothRamp (ε r : ℝ) :
    HasDerivAt (smoothRamp ε) (1 - Real.smoothTransition ((ε - r) / (2 * ε))) r := by
  have h := ((hasDerivAt_id' r).add (Real.smoothAbs.hasDerivAt ε r)).div_const 2
  have heq : (1 + (1 - 2 * Real.smoothTransition ((ε - r) / (2 * ε)))) / 2 =
      1 - Real.smoothTransition ((ε - r) / (2 * ε)) := by ring
  rw [heq] at h
  exact h

theorem smoothRamp_of_le {ε r : ℝ} (hε : 0 < ε) (hr : r ≤ -ε) : smoothRamp ε r = 0 := by
  rw [smoothRamp, Real.smoothAbs.eq_neg_of_le hε hr]
  ring

theorem smoothRamp_of_ge {ε r : ℝ} (hε : 0 < ε) (hr : ε ≤ r) : smoothRamp ε r = r := by
  rw [smoothRamp, Real.smoothAbs.eq_self_of_le hε hr]
  ring

theorem abs_smoothRamp_sub_max_le {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    |smoothRamp ε r - max r 0| ≤ ε := by
  have h := Real.smoothAbs.sub_abs_mem_Icc hε r
  have hmax : max r 0 = (r + |r|) / 2 := by
    rcases le_total 0 r with h0 | h0
    · rw [max_eq_left h0, abs_of_nonneg h0]
      ring
    · rw [max_eq_right h0, abs_of_nonpos h0]
      ring
  rw [smoothRamp, hmax, abs_le]
  constructor <;> linarith [h.1, h.2]

theorem smoothRamp_sub_le {ε s t : ℝ} (hst : s ≤ t) :
    0 ≤ smoothRamp ε t - smoothRamp ε s ∧ smoothRamp ε t - smoothRamp ε s ≤ t - s := by
  have hd : ∀ r, HasDerivAt (smoothRamp ε) (1 - Real.smoothTransition ((ε - r) / (2 * ε))) r :=
    hasDerivAt_smoothRamp ε
  have hmono : Monotone (smoothRamp ε) := by
    apply monotone_of_hasDerivAt_nonneg hd
    intro r
    simp only [Pi.zero_apply]
    linarith [Real.smoothTransition.le_one ((ε - r) / (2 * ε))]
  have hlip : Monotone (fun r => r - smoothRamp ε r) := by
    apply monotone_of_hasDerivAt_nonneg (fun r => (hasDerivAt_id r).sub (hd r))
    intro r
    simp only [Pi.zero_apply]
    linarith [Real.smoothTransition.nonneg ((ε - r) / (2 * ε))]
  exact ⟨sub_nonneg.mpr (hmono hst), by linarith [hlip hst]⟩

noncomputable def rampPath (φ : ℝ → ℝ) (P : E) (T : ℕ → ℝ) (w₀ : E) (d : ℕ → E) (m : ℕ)
    (t : ℝ) : E :=
  P + (t - T 0) • w₀ + ∑ k ∈ Finset.range (m + 1), φ (t - T k) • d k

theorem rampPath_sub (φ : ℝ → ℝ) (P : E) (T : ℕ → ℝ) (w₀ : E) (d : ℕ → E) (m : ℕ) (s t : ℝ) :
    rampPath φ P T w₀ d m t - rampPath φ P T w₀ d m s =
      (t - s) • w₀ + ∑ k ∈ Finset.range (m + 1), (φ (t - T k) - φ (s - T k)) • d k := by
  simp only [rampPath, sub_smul, Finset.sum_sub_distrib]
  abel

theorem contDiff_rampPath_smoothRamp (ε : ℝ) (P : E) (T : ℕ → ℝ) (w₀ : E) (d : ℕ → E)
    (m : ℕ) : ContDiff ℝ ∞ (rampPath (smoothRamp ε) P T w₀ d m) := by
  unfold rampPath
  refine (contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)).add ?_
  exact ContDiff.sum fun k _ =>
    ((contDiff_smoothRamp ε).comp (contDiff_id.sub contDiff_const)).smul contDiff_const

theorem hasDerivAt_rampPath_smoothRamp (ε : ℝ) (P : E) (T : ℕ → ℝ) (w₀ : E) (d : ℕ → E)
    (m : ℕ) (t : ℝ) :
    HasDerivAt (rampPath (smoothRamp ε) P T w₀ d m)
      (w₀ + ∑ k ∈ Finset.range (m + 1),
        (1 - Real.smoothTransition ((ε - (t - T k)) / (2 * ε))) • d k) t := by
  unfold rampPath
  have h1 : HasDerivAt (fun t : ℝ => P + (t - T 0) • w₀) w₀ t := by
    have := ((hasDerivAt_id t).sub_const (T 0)).smul_const w₀
    simpa using this.const_add P
  have h2 : HasDerivAt (fun t : ℝ => ∑ k ∈ Finset.range (m + 1), smoothRamp ε (t - T k) • d k)
      (∑ k ∈ Finset.range (m + 1),
        (1 - Real.smoothTransition ((ε - (t - T k)) / (2 * ε))) • d k) t := by
    apply HasDerivAt.fun_sum
    intro k _
    have hk := (hasDerivAt_smoothRamp ε (t - T k)).comp t ((hasDerivAt_id t).sub_const (T k))
    simpa using hk.smul_const (d k)
  exact h1.add h2

theorem norm_rampPath_smoothRamp_sub_le {ε : ℝ} (hε : 0 < ε) (P : E) (T : ℕ → ℝ) (w₀ : E)
    (d : ℕ → E) (m : ℕ) (t : ℝ) :
    ‖rampPath (smoothRamp ε) P T w₀ d m t - rampPath (fun r => max r 0) P T w₀ d m t‖ ≤
      ε * ∑ k ∈ Finset.range (m + 1), ‖d k‖ := by
  have heq : rampPath (smoothRamp ε) P T w₀ d m t - rampPath (fun r => max r 0) P T w₀ d m t =
      ∑ k ∈ Finset.range (m + 1), (smoothRamp ε (t - T k) - max (t - T k) 0) • d k := by
    simp only [rampPath, sub_smul, Finset.sum_sub_distrib]
    abel
  rw [heq, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_smoothRamp_sub_max_le hε _) (norm_nonneg _)

theorem rampPath_eq_of_forall {φ ψ : ℝ → ℝ} (P : E) (T : ℕ → ℝ) (w₀ : E) (d : ℕ → E) (m : ℕ)
    {t : ℝ} (h : ∀ k ≤ m, φ (t - T k) = ψ (t - T k)) :
    rampPath φ P T w₀ d m t = rampPath ψ P T w₀ d m t := by
  unfold rampPath
  congr 1
  exact Finset.sum_congr rfl fun k hk => by
    rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

theorem rampPath_smoothRamp_eq {ε : ℝ} (hε : 0 < ε) (P : E) (T : ℕ → ℝ) (w₀ : E) (d : ℕ → E)
    (m : ℕ) {t : ℝ} (h : ∀ k ≤ m, ε ≤ |t - T k|) :
    rampPath (smoothRamp ε) P T w₀ d m t = rampPath (fun r => max r 0) P T w₀ d m t := by
  apply rampPath_eq_of_forall
  intro k hk
  rcases le_abs'.mp (h k hk) with hle | hge
  · rw [smoothRamp_of_le hε hle, max_eq_right (by linarith)]
  · rw [smoothRamp_of_ge hε hge, max_eq_left (by linarith)]

theorem velocity_combination_ne_zero {w₀ : E} {d : ℕ → E} {m : ℕ}
    (hcomb : ∀ K ≤ m, ∀ μ ∈ Icc (0 : ℝ) 1,
      w₀ + ∑ k ∈ Finset.range K, d k + μ • d K ≠ 0)
    (lam : ℕ → ℝ) (hlam : ∀ k ≤ m, lam k ∈ Icc (0 : ℝ) 1) (K : ℕ)
    (hlow : ∀ k < K, k ≤ m → lam k = 1) (hhigh : ∀ k, K < k → k ≤ m → lam k = 0) :
    w₀ + ∑ k ∈ Finset.range (m + 1), lam k • d k ≠ 0 := by
  rcases le_or_gt K m with hKm | hKm
  · have hsplit : ∑ k ∈ Finset.range (m + 1), lam k • d k =
        ∑ k ∈ Finset.range K, d k + lam K • d K := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : K ≤ m + 1),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : K < m + 1)]
      have h1 : ∑ k ∈ Finset.range K, lam k • d k = ∑ k ∈ Finset.range K, d k :=
        Finset.sum_congr rfl fun k hk => by
          rw [hlow k (Finset.mem_range.mp hk) (by have := Finset.mem_range.mp hk; omega),
            one_smul]
      have h2 : ∑ k ∈ Finset.Ico (K + 1) (m + 1), lam k • d k = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have := Finset.mem_Ico.mp hk
          rw [hhigh k (by omega) (by omega), zero_smul]
      rw [h1, h2, add_zero]
    rw [hsplit, ← add_assoc]
    exact hcomb K hKm (lam K) (hlam K hKm)
  · have hall : ∑ k ∈ Finset.range (m + 1), lam k • d k = ∑ k ∈ Finset.range (m + 1), d k :=
      Finset.sum_congr rfl fun k hk => by
        rw [hlow k (by have := Finset.mem_range.mp hk; omega)
          (by have := Finset.mem_range.mp hk; omega), one_smul]
    rw [hall, Finset.sum_range_succ, ← add_assoc]
    have := hcomb m le_rfl 1 ⟨zero_le_one, le_rfl⟩
    rwa [one_smul] at this

theorem exists_breakIndex {T : ℕ → ℝ} {g : ℝ} (hg : 0 < g) (hgap : ∀ j, g ≤ T (j + 1) - T j)
    (c : ℝ) : ∃ K : ℕ, (∀ k < K, T k ≤ c) ∧ c < T K := by
  classical
  have hlin : ∀ k, T 0 + k * g ≤ T k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hgap k
      push_cast
      linarith
  have hex : ∃ k, c < T k := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((c - T 0) / g)
    refine ⟨k, ?_⟩
    have := hlin k
    have hk' : c - T 0 < k * g := by rwa [div_lt_iff₀ hg] at hk
    linarith
  refine ⟨Nat.find hex, fun k hk => ?_, Nat.find_spec hex⟩
  exact not_lt.mp (Nat.find_min hex hk)

theorem rampPath_smoothRamp_ne_of_lt {ε g : ℝ} (hε : 0 < ε) {P : E} {T : ℕ → ℝ} {w₀ : E}
    {d : ℕ → E} {m : ℕ} (hg : 0 < g) (hgap : ∀ j, g ≤ T (j + 1) - T j)
    (hcomb : ∀ K ≤ m, ∀ μ ∈ Icc (0 : ℝ) 1,
      w₀ + ∑ k ∈ Finset.range K, d k + μ • d K ≠ 0)
    {s t : ℝ} (hst : s < t) (hshort : t - s + 2 * ε < g) :
    rampPath (smoothRamp ε) P T w₀ d m s ≠ rampPath (smoothRamp ε) P T w₀ d m t := by
  intro heq
  have hts : 0 < t - s := sub_pos.mpr hst
  let lam : ℕ → ℝ := fun k => (smoothRamp ε (t - T k) - smoothRamp ε (s - T k)) / (t - s)
  have hlam : ∀ k, lam k ∈ Icc (0 : ℝ) 1 := by
    intro k
    obtain ⟨h0, h1⟩ := smoothRamp_sub_le (ε := ε) (by linarith : s - T k ≤ t - T k)
    refine ⟨div_nonneg h0 hts.le, (div_le_one hts).mpr (by linarith)⟩
  have hstrict : StrictMono T := strictMono_nat_of_lt_succ fun j => by
    have := hgap j
    linarith
  obtain ⟨K, hKlow, hKc⟩ := exists_breakIndex hg hgap (s - ε)
  have hlow : ∀ k < K, k ≤ m → lam k = 1 := by
    intro k hk _
    have hTk := hKlow k hk
    change (smoothRamp ε (t - T k) - smoothRamp ε (s - T k)) / (t - s) = 1
    rw [smoothRamp_of_ge hε (by linarith), smoothRamp_of_ge hε (by linarith)]
    field_simp
    ring
  have hhigh : ∀ k, K < k → k ≤ m → lam k = 0 := by
    intro k hk _
    have hTk : T K + g ≤ T k := by
      have h1 := hgap K
      have h2 : T (K + 1) ≤ T k := hstrict.monotone (by omega)
      linarith
    change (smoothRamp ε (t - T k) - smoothRamp ε (s - T k)) / (t - s) = 0
    rw [smoothRamp_of_le hε (by linarith), smoothRamp_of_le hε (by linarith)]
    simp
  have hne := velocity_combination_ne_zero hcomb lam (fun k _ => hlam k) K hlow hhigh
  apply hne
  have hdiff := rampPath_sub (smoothRamp ε) P T w₀ d m s t
  rw [heq, sub_self] at hdiff
  have hsum : ∑ k ∈ Finset.range (m + 1), (smoothRamp ε (t - T k) - smoothRamp ε (s - T k)) • d k
      = (t - s) • ∑ k ∈ Finset.range (m + 1), lam k • d k := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul]
    congr 1
    change _ = (t - s) * ((smoothRamp ε (t - T k) - smoothRamp ε (s - T k)) / (t - s))
    field_simp
  rw [hsum, ← smul_add] at hdiff
  exact (smul_eq_zero.mp hdiff.symm).resolve_left hts.ne'

theorem deriv_rampPath_smoothRamp_ne_zero {ε g : ℝ} (hε : 0 < ε) {T : ℕ → ℝ} {w₀ : E}
    {d : ℕ → E} {m : ℕ} (hg : 0 < g) (hgap : ∀ j, g ≤ T (j + 1) - T j) (h2ε : 2 * ε < g)
    (hcomb : ∀ K ≤ m, ∀ μ ∈ Icc (0 : ℝ) 1,
      w₀ + ∑ k ∈ Finset.range K, d k + μ • d K ≠ 0) (t : ℝ) :
    w₀ + ∑ k ∈ Finset.range (m + 1),
      (1 - Real.smoothTransition ((ε - (t - T k)) / (2 * ε))) • d k ≠ 0 := by
  have hstrict : StrictMono T := strictMono_nat_of_lt_succ fun j => by
    have := hgap j
    linarith
  obtain ⟨K, hKlow, hKc⟩ := exists_breakIndex hg hgap (t - ε)
  refine velocity_combination_ne_zero hcomb _ (fun k _ =>
    ⟨by linarith [Real.smoothTransition.le_one ((ε - (t - T k)) / (2 * ε))],
      by linarith [Real.smoothTransition.nonneg ((ε - (t - T k)) / (2 * ε))]⟩) K ?_ ?_
  · intro k hk _
    have hTk := hKlow k hk
    have : (ε - (t - T k)) / (2 * ε) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    rw [Real.smoothTransition.zero_of_nonpos this, sub_zero]
  · intro k hk _
    have hTk : T K + g ≤ T k := by
      have h1 := hgap K
      have h2 : T (K + 1) ≤ T k := hstrict.monotone (by omega)
      linarith
    have : 1 ≤ (ε - (t - T k)) / (2 * ε) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    rw [Real.smoothTransition.one_of_one_le this, sub_self]

omit [NormedSpace ℝ E] in
theorem exists_pos_le_norm_sub_of_injOn {p : ℝ → E} {a b η : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hinj : InjOn p (Icc a b)) (hη : 0 < η) :
    ∃ κ > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s + η ≤ t → κ ≤ ‖p t - p s‖ := by
  simpa only [dist_eq_norm] using
    DifferentialGeometry.Topology.exists_pos_le_dist_of_injOn hp hinj hη

omit [NormedSpace ℝ E] in
theorem injOn_of_near_injOn {p γ : ℝ → E} {a b η κ : ℝ}
    (hκ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s + η ≤ t → κ ≤ ‖p t - p s‖)
    (hclose : ∀ t ∈ Icc a b, ‖γ t - p t‖ < κ / 2)
    (hloc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → t < s + η → γ s ≠ γ t) :
    InjOn γ (Icc a b) :=
  _root_.injOn_of_near_injOn
    (by simpa only [dist_eq_norm] using hκ)
    (by simpa only [dist_eq_norm] using hclose) hloc

end DifferentialGeometry.Topology.PiecewiseLinear

end
