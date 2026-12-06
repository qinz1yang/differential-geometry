/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.Cone
public import DifferentialGeometry.Topology.PiecewiseLinear.LinkSubdivision
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Basic.Sign.Defs
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

section ArrangementBody

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem signType_cases_of_sign {a : ℝ} {s : SignType} :
    (SignType.sign a = s ∨ SignType.sign a = 0) ↔
      (s = 0 → a = 0) ∧ (s = 1 → 0 ≤ a) ∧ (s = -1 → a ≤ 0) := by
  rcases s with _ | _ | _
  · simp [sign_eq_zero_iff]
  · constructor
    · rintro (h | h)
      · exact ⟨fun h0 => by simp at h0, fun h1 => by simp at h1, fun _ => (sign_eq_neg_one_iff.mp
          h).le⟩
      · exact ⟨fun h0 => by simp at h0, fun h1 => by simp at h1, fun _ => (sign_eq_zero_iff.mp
          h).le⟩
    · rintro ⟨-, -, h⟩
      rcases (h rfl).lt_or_eq with h' | h'
      · exact Or.inl (sign_eq_neg_one_iff.mpr h')
      · exact Or.inr (sign_eq_zero_iff.mpr h')
  · constructor
    · rintro (h | h)
      · exact ⟨fun h0 => by simp at h0, fun _ => (sign_eq_one_iff.mp h).le, fun h1 => by simp at h1⟩
      · exact ⟨fun h0 => by simp at h0, fun _ => (sign_eq_zero_iff.mp h).ge,
          fun h1 => by simp at h1⟩
    · rintro ⟨-, h, -⟩
      rcases (h rfl).lt_or_eq with h' | h'
      · exact Or.inl (sign_eq_one_iff.mpr h')
      · exact Or.inr (sign_eq_zero_iff.mpr h'.symm)

theorem isClosed_setOf_imp {X : Type*} [TopologicalSpace X] (p : Prop) {q : X → Prop}
    (hq : IsClosed {y | q y}) : IsClosed {y | p → q y} := by
  by_cases hp : p
  · have h : {y : X | p → q y} = {y | q y} := by
      ext y
      simp [hp]
    rw [h]
    exact hq
  · have h : {y : X | p → q y} = univ := by
      ext y
      simp [hp]
    rw [h]
    exact isClosed_univ

theorem isOpen_setOf_imp {X : Type*} [TopologicalSpace X] (p : Prop) {q : X → Prop}
    (hq : IsOpen {y | q y}) : IsOpen {y | p → q y} := by
  by_cases hp : p
  · have h : {y : X | p → q y} = {y | q y} := by
      ext y
      simp [hp]
    rw [h]
    exact hq
  · have h : {y : X | p → q y} = univ := by
      ext y
      simp [hp]
    rw [h]
    exact isOpen_univ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Cells

variable {ι : Type*} (l : ι → E →ᵃ[ℝ] ℝ)

def SignLE (σ σ' : ι → SignType) : Prop := ∀ k, σ k = σ' k ∨ σ k = 0

protected theorem SignLE.refl (σ : ι → SignType) : SignLE σ σ := fun _ => Or.inl rfl

protected theorem SignLE.trans {σ σ' σ'' : ι → SignType} (h : SignLE σ σ') (h' : SignLE σ' σ'') :
    SignLE σ σ'' := fun k => by
  rcases h k with h1 | h1
  · rw [h1]
    exact h' k
  · exact Or.inr h1

protected theorem SignLE.antisymm {σ σ' : ι → SignType} (h : SignLE σ σ') (h' : SignLE σ' σ) : σ = σ' := by
  funext k
  rcases h k with h1 | h1
  · exact h1
  · rcases h' k with h2 | h2
    · exact h2.symm
    · rw [h1, h2]

noncomputable def signVec (x : E) : ι → SignType := fun k => SignType.sign (l k x)

def openCell (σ : ι → SignType) : Set E := {y | signVec l y = σ}

def closedCell (σ : ι → SignType) : Set E := {y | SignLE (signVec l y) σ}

theorem mem_openCell_iff {σ : ι → SignType} {y : E} : y ∈ openCell l σ ↔ signVec l y = σ := Iff.rfl

theorem mem_closedCell_iff {σ : ι → SignType} {y : E} :
    y ∈ closedCell l σ ↔ SignLE (signVec l y) σ := Iff.rfl

theorem mem_openCell_signVec (x : E) : x ∈ openCell l (signVec l x) := rfl

theorem openCell_subset_closedCell (σ : ι → SignType) : openCell l σ ⊆ closedCell l σ :=
  fun _ hy => hy ▸ SignLE.refl _

theorem closedCell_mono {σ σ' : ι → SignType} (h : SignLE σ σ') :
    closedCell l σ ⊆ closedCell l σ' :=
  fun _ hy => SignLE.trans hy h

theorem closedCell_signVec_subset {σ : ι → SignType} {y : E} (hy : y ∈ closedCell l σ) :
    closedCell l (signVec l y) ⊆ closedCell l σ :=
  closedCell_mono l hy

theorem openCell_signVec_subset {σ : ι → SignType} {y : E} (hy : y ∈ closedCell l σ) :
    openCell l (signVec l y) ⊆ closedCell l σ :=
  (openCell_subset_closedCell l _).trans (closedCell_signVec_subset l hy)

theorem openCell_disjoint {σ σ' : ι → SignType} (h : σ ≠ σ') :
    Disjoint (openCell l σ) (openCell l σ') :=
  Set.disjoint_left.mpr fun _ hy hy' => h (hy.symm.trans hy')

theorem signLE_of_openCell_subset_closedCell {σ σ' : ι → SignType} {x : E} (hx : x ∈ openCell l σ)
    (h : openCell l σ ⊆ closedCell l σ') : SignLE σ σ' :=
  hx ▸ h hx

theorem mem_closedCell_iff_forall {σ : ι → SignType} {y : E} :
    y ∈ closedCell l σ ↔
      ∀ k, (σ k = 0 → l k y = 0) ∧ (σ k = 1 → 0 ≤ l k y) ∧ (σ k = -1 → l k y ≤ 0) := by
  simp only [mem_closedCell_iff, SignLE, signVec, signType_cases_of_sign]

theorem eq_zero_of_mem_closedCell {σ : ι → SignType} {y : E} (hy : y ∈ closedCell l σ) {k : ι}
    (hk : σ k = 0) : l k y = 0 :=
  ((mem_closedCell_iff_forall l).mp hy k).1 hk

theorem combo_mem_openCell {σ : ι → SignType} {p y : E} (hp : p ∈ openCell l σ)
    (hy : y ∈ closedCell l σ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • p + b • y ∈ openCell l σ := by
  funext k
  have hpk : SignType.sign (l k p) = σ k := congrFun hp k
  have hyk := (mem_closedCell_iff_forall l).mp hy k
  change SignType.sign (l k (a • p + b • y)) = σ k
  rw [Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
  rcases hσ : σ k with _ | _ | _
  · rw [hσ] at hpk hyk
    rw [sign_eq_zero_iff.mp hpk, hyk.1 rfl]
    simp
  · rw [hσ] at hpk hyk
    have h1 := sign_eq_neg_one_iff.mp hpk
    have h2 := hyk.2.2 rfl
    exact sign_eq_neg_one_iff.mpr (by nlinarith)
  · rw [hσ] at hpk hyk
    have h1 := sign_eq_one_iff.mp hpk
    have h2 := hyk.2.1 rfl
    exact sign_eq_one_iff.mpr (by nlinarith)

theorem convex_closedCell (σ : ι → SignType) : Convex ℝ (closedCell l σ) := by
  intro y hy y' hy' a b ha hb hab
  rw [mem_closedCell_iff_forall] at hy hy' ⊢
  intro k
  rw [Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
  obtain ⟨h0, h1, h2⟩ := hy k
  obtain ⟨h0', h1', h2'⟩ := hy' k
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h0 h, h0' h]
    ring
  · nlinarith [h1 h, h1' h]
  · nlinarith [h2 h, h2' h]

theorem exists_ne_zero_eq_zero_of_notMem_openCell {σ : ι → SignType} {y : E}
    (hy : y ∈ closedCell l σ) (hyo : y ∉ openCell l σ) : ∃ k, σ k ≠ 0 ∧ l k y = 0 := by
  by_contra h
  push Not at h
  apply hyo
  funext k
  rcases hy k with h1 | h1
  · exact h1
  · by_cases hσ : σ k = 0
    · rw [hσ]
      exact h1
    · exact absurd (sign_eq_zero_iff.mp h1) (h k hσ)

theorem closedCell_subset_hyperplane {σ : ι → SignType} {k : ι} (hk : σ k = 0) :
    closedCell l σ ⊆ {y | l k y = 0} :=
  fun _ hy => eq_zero_of_mem_closedCell l hy hk

theorem mem_openCell_of_lt {σ : ι → SignType} {p x : E} (hp : p ∈ openCell l σ) {T T' : ℝ}
    (hT : 0 < T) (hlt : T < T') (hy' : p + T' • (x - p) ∈ closedCell l σ) :
    p + T • (x - p) ∈ openCell l σ := by
  have hT' : 0 < T' := hT.trans hlt
  have hcombo : p + T • (x - p) = (1 - T / T') • p + (T / T') • (p + T' • (x - p)) := by
    have hTT : T / T' * T' = T := div_mul_cancel₀ T hT'.ne'
    rw [smul_add, smul_smul, hTT, sub_smul, one_smul]
    abel
  rw [hcombo]
  exact combo_mem_openCell l hp hy' (by rw [sub_pos, div_lt_one hT']; exact hlt)
    (div_nonneg hT.le hT'.le) (by ring)

theorem exit_unique {σ : ι → SignType} {p x : E} (hp : p ∈ openCell l σ) {T T' : ℝ} (hT : 0 < T)
    (hT' : 0 < T') (hy : p + T • (x - p) ∈ closedCell l σ)
    (hy' : p + T' • (x - p) ∈ closedCell l σ) (hyo : p + T • (x - p) ∉ openCell l σ)
    (hyo' : p + T' • (x - p) ∉ openCell l σ) : T = T' := by
  rcases lt_trichotomy T T' with hlt | heq | hgt
  · exact absurd (mem_openCell_of_lt l hp hT hlt hy') hyo
  · exact heq
  · exact absurd (mem_openCell_of_lt l hp hT' hgt hy) hyo'

variable [FiniteDimensional ℝ E]

theorem isClosed_closedCell (σ : ι → SignType) : IsClosed (closedCell l σ) := by
  have h : closedCell l σ = ⋂ k, ({y | σ k = 0 → l k y = 0} ∩ {y | σ k = 1 → 0 ≤ l k y} ∩
      {y | σ k = -1 → l k y ≤ 0}) := by
    ext y
    rw [mem_closedCell_iff_forall, mem_iInter]
    refine forall_congr' fun k => ?_
    simp only [mem_inter_iff, mem_ofPred_eq, and_assoc]
  rw [h]
  refine isClosed_iInter fun k => ?_
  have hc : Continuous (l k) := (l k).continuous_of_finiteDimensional
  exact ((isClosed_setOf_imp _ (isClosed_eq hc continuous_const)).inter
    (isClosed_setOf_imp _ (isClosed_le continuous_const hc))).inter
    (isClosed_setOf_imp _ (isClosed_le hc continuous_const))

theorem exists_extension_of_mem_openCell [Finite ι] {σ : ι → SignType} {p y : E}
    (hp : p ∈ closedCell l σ) (hy : y ∈ openCell l σ) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) δ, y + t • (y - p) ∈ openCell l σ := by
  let g : ι → ℝ → ℝ := fun k t => l k (y + t • (y - p))
  have hg : ∀ k, Continuous (g k) := fun k =>
    (l k).continuous_of_finiteDimensional.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hg0 : ∀ k, g k 0 = l k y := fun k => by simp [g]
  let U : Set ℝ := ⋂ k, ({t | σ k = 1 → 0 < g k t} ∩ {t | σ k = -1 → g k t < 0})
  have hU : IsOpen U :=
    isOpen_iInter_of_finite fun k =>
      (isOpen_setOf_imp _ (isOpen_lt continuous_const (hg k))).inter
        (isOpen_setOf_imp _ (isOpen_lt (hg k) continuous_const))
  have h0U : (0 : ℝ) ∈ U := by
    refine mem_iInter.mpr fun k => ?_
    have hyk : SignType.sign (l k y) = σ k := congrFun hy k
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · rw [hg0]
      exact sign_eq_one_iff.mp (hyk.trans h1)
    · rw [hg0]
      exact sign_eq_neg_one_iff.mp (hyk.trans h1)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0U)
  refine ⟨ε / 2, by positivity, fun t ht => ?_⟩
  have htU : t ∈ U := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2]
  have htk := mem_iInter.mp htU
  funext k
  change SignType.sign (g k t) = σ k
  rcases hσ : σ k with _ | _ | _
  · have hyk : l k y = 0 := eq_zero_of_mem_closedCell l (openCell_subset_closedCell l σ hy) hσ
    have hpk : l k p = 0 := eq_zero_of_mem_closedCell l hp hσ
    have hlin : (l k).linear (y - p) = 0 := by
      rw [← vsub_eq_sub, (l k).linear_apply_vsub, hyk, hpk, vsub_eq_sub, sub_zero]
    have hg : g k t = 0 := by
      simp only [g]
      rw [add_comm, ← vadd_eq_add, (l k).map_vadd, vadd_eq_add, map_smul, hlin, smul_zero,
        zero_add, hyk]
    rw [hg]
    exact sign_zero
  · have h1 : σ k = -1 → g k t < 0 := (htk k).2
    exact sign_neg (h1 hσ)
  · have h1 : σ k = 1 → 0 < g k t := (htk k).1
    exact sign_pos (h1 hσ)

theorem exists_exit_of_mem_openCell [Finite ι] {σ : ι → SignType} (hc : IsCompact (closedCell l σ))
    {p x : E} (hp : p ∈ openCell l σ) (hx : x ∈ closedCell l σ) (hne : x ≠ p) :
    ∃ T : ℝ, 1 ≤ T ∧ p + T • (x - p) ∈ closedCell l σ ∧ p + T • (x - p) ∉ openCell l σ := by
  let S : Set ℝ := {t | p + t • (x - p) ∈ closedCell l σ}
  have hS_closed : IsClosed S :=
    (isClosed_closedCell l σ).preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hxp : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hS_bdd : BddAbove S := by
    obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall p
    refine ⟨R / ‖x - p‖, fun t ht => ?_⟩
    have h := hR ht
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h
    rw [le_div_iff₀ hxp]
    exact (mul_le_mul_of_nonneg_right (le_abs_self t) hxp.le).trans h
  have h0 : (0 : ℝ) ∈ S := by
    change p + (0 : ℝ) • (x - p) ∈ closedCell l σ
    rw [zero_smul, add_zero]
    exact openCell_subset_closedCell l σ hp
  have h1 : (1 : ℝ) ∈ S := by
    change p + (1 : ℝ) • (x - p) ∈ closedCell l σ
    rw [one_smul, add_sub_cancel]
    exact hx
  have hT : sSup S ∈ S := hS_closed.csSup_mem ⟨0, h0⟩ hS_bdd
  have hT1 : 1 ≤ sSup S := le_csSup hS_bdd h1
  refine ⟨sSup S, hT1, hT, fun hTo => ?_⟩
  obtain ⟨δ, hδ, hext⟩ :=
    exists_extension_of_mem_openCell l (openCell_subset_closedCell l σ hp) hTo
  have hmem : sSup S * (1 + δ) ∈ S := by
    have h := hext δ ⟨hδ.le, le_rfl⟩
    have heq : p + sSup S • (x - p) + δ • (p + sSup S • (x - p) - p) =
        p + (sSup S * (1 + δ)) • (x - p) := by
      rw [add_sub_cancel_left, smul_smul, mul_comm δ, mul_add, mul_one, add_smul, add_assoc]
    rw [heq] at h
    exact openCell_subset_closedCell l σ h
  have := le_csSup hS_bdd hmem
  nlinarith

end Cells

end DifferentialGeometry.Topology.PiecewiseLinear

end ArrangementBody

section ConeComplexBody

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Combo

variable [DecidableEq E]

theorem exists_combo_of_mem_convexHull_insert {p : E} {σ : Finset E} (hpσ : p ∉ σ) {x : E}
    (hx : x ∈ convexHull ℝ ((insert p σ : Finset E) : Set E)) :
    x = p ∨ ∃ z ∈ convexHull ℝ (σ : Set E), ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ x = p + s • (z - p) := by
  obtain ⟨μ, hμ₀, hμ₁, hμx⟩ := mem_convexHull_iff_exists_weights.mp hx
  rw [Finset.sum_insert hpσ] at hμ₁ hμx
  have hτ₀ : 0 ≤ ∑ v ∈ σ, μ v :=
    Finset.sum_nonneg fun v hv => hμ₀ v (Finset.mem_insert_of_mem hv)
  by_cases h1 : μ p = 1
  · left
    have hzero : ∀ v ∈ σ, μ v = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg fun v hv =>
        hμ₀ v (Finset.mem_insert_of_mem hv)).mp ?_
      linarith
    rw [← hμx, h1, one_smul, Finset.sum_eq_zero fun v hv => by rw [hzero v hv, zero_smul],
      add_zero]
  right
  have hlt : μ p < 1 := lt_of_le_of_ne (by linarith) h1
  have hs : 0 < 1 - μ p := by linarith
  refine ⟨∑ v ∈ σ, ((1 - μ p)⁻¹ * μ v) • v, ?_, 1 - μ p, hs, ?_, ?_⟩
  · refine (convex_convexHull ℝ _).sum_mem
      (fun v hv => mul_nonneg (inv_pos.mpr hs).le (hμ₀ v (Finset.mem_insert_of_mem hv))) ?_
      fun v hv => subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)
    rw [← Finset.mul_sum]
    have : ∑ v ∈ σ, μ v = 1 - μ p := by linarith
    rw [this, inv_mul_cancel₀ hs.ne']
  · linarith [hμ₀ p (Finset.mem_insert_self p σ)]
  · rw [smul_sub, Finset.smul_sum]
    simp_rw [smul_smul, mul_inv_cancel_left₀ hs.ne']
    rw [← hμx]
    simp only [sub_smul, one_smul]
    abel

theorem mem_convexHull_insert_of_combo {p : E} {σ : Finset E} {z : E}
    (hz : z ∈ convexHull ℝ (σ : Set E)) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    p + s • (z - p) ∈ convexHull ℝ ((insert p σ : Finset E) : Set E) := by
  rw [add_smul_sub_eq_combo]
  refine (convex_convexHull ℝ _) (subset_convexHull ℝ _ ?_)
    (convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert p σ)) hz) (by linarith) hs0
    (by ring)
  exact Finset.mem_coe.mpr (Finset.mem_insert_self p σ)

end Combo

section ConeComplex

variable [DecidableEq E] (p : E) (L : Geometry.SimplicialComplex ℝ E)

def coneFaces : Set (Finset E) :=
  {t | t ∈ L.faces ∨ t = {p} ∨ ∃ σ ∈ L.faces, t = insert p σ}

theorem mem_coneFaces_iff {t : Finset E} :
    t ∈ coneFaces p L ↔ t ∈ L.faces ∨ t = {p} ∨ ∃ σ ∈ L.faces, t = insert p σ := Iff.rfl

theorem coneFaces_isRelLowerSet : IsRelLowerSet (coneFaces p L) Finset.Nonempty := by
  rintro t ht
  rcases ht with ht | rfl | ⟨σ, hσ, rfl⟩
  · exact ⟨L.nonempty_of_mem_faces ht, fun u hut hu => Or.inl (L.down_closed ht hut hu)⟩
  · refine ⟨Finset.singleton_nonempty p, fun u hut hu => Or.inr (Or.inl ?_)⟩
    rcases Finset.subset_singleton_iff.mp hut with h | h
    · exact absurd h hu.ne_empty
    · exact h
  · refine ⟨Finset.insert_nonempty p σ, fun u hut hu => ?_⟩
    by_cases hpu : p ∈ u
    · have hsub : u.erase p ⊆ σ := fun v hv => by
        rcases Finset.mem_insert.mp (hut (Finset.mem_of_mem_erase hv)) with h | h
        · exact absurd h (Finset.ne_of_mem_erase hv)
        · exact h
      by_cases hne : (u.erase p).Nonempty
      · exact Or.inr (Or.inr ⟨u.erase p, L.down_closed hσ hsub hne, (Finset.insert_erase hpu).symm⟩)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine Or.inr (Or.inl ?_)
        rw [← Finset.insert_erase hpu, hne, Finset.insert_empty]
    · have hsub : u ⊆ σ := fun v hv => by
        rcases Finset.mem_insert.mp (hut hv) with h | h
        · exact absurd (h ▸ hv) hpu
        · exact h
      exact Or.inl (L.down_closed hσ hsub hu)

variable {p L}

theorem coneFaces_indep (h : IsConeBase p L) {t : Finset E} (ht : t ∈ coneFaces p L) :
    AffineIndependent ℝ ((↑) : t → E) := by
  rcases ht with ht | rfl | ⟨σ, hσ, rfl⟩
  · exact L.indep ht
  · have : Subsingleton {x // x ∈ ({p} : Finset E)} :=
      ⟨fun a b => Subtype.ext ((Finset.mem_singleton.mp a.2).trans
        (Finset.mem_singleton.mp b.2).symm)⟩
    exact affineIndependent_of_subsingleton ℝ _
  · have h' := h.indep σ hσ
    rwa [← Finset.coe_insert] at h'

omit [DecidableEq E] in
theorem IsConeBase.notMem_face (h : IsConeBase p L) {σ : Finset E} (hσ : σ ∈ L.faces) : p ∉ σ :=
  fun hp => h.notMem_space (L.convexHull_subset_space hσ (subset_convexHull ℝ _ (Finset.mem_coe.mpr
      hp)))

theorem coneFaces_inter_base_cone (h : IsConeBase p L) {σ₁ σ₂ : Finset E} (h₁ : σ₁ ∈ L.faces)
    (h₂ : σ₂ ∈ L.faces) :
    convexHull ℝ (σ₁ : Set E) ∩ convexHull ℝ ((insert p σ₂ : Finset E) : Set E) ⊆
      convexHull ℝ ((σ₁ : Set E) ∩ ((insert p σ₂ : Finset E) : Set E)) := by
  rintro x ⟨hx₁, hx₂⟩
  have hxL : x ∈ L.space := L.convexHull_subset_space h₁ hx₁
  rcases exists_combo_of_mem_convexHull_insert (h.notMem_face h₂) hx₂ with rfl | ⟨z, hz, s, hs, -,
      hxz⟩
  · exact absurd hxL h.notMem_space
  · have hzL : z ∈ L.space := L.convexHull_subset_space h₂ hz
    have hxz' : x = z := h.radial z hzL x hxL s hs hxz
    rw [hxz'] at hx₁ ⊢
    exact convexHull_mono (inter_subset_inter_right _ (Finset.coe_subset.mpr (Finset.subset_insert p
        σ₂)))
      (L.inter_subset_convexHull h₁ h₂ ⟨hx₁, hz⟩)

theorem coneFaces_inter_cone_cone (h : IsConeBase p L) {σ₁ σ₂ : Finset E} (h₁ : σ₁ ∈ L.faces)
    (h₂ : σ₂ ∈ L.faces) :
    convexHull ℝ ((insert p σ₁ : Finset E) : Set E) ∩
        convexHull ℝ ((insert p σ₂ : Finset E) : Set E) ⊆
      convexHull ℝ (((insert p σ₁ : Finset E) : Set E) ∩ ((insert p σ₂ : Finset E) : Set E)) := by
  rintro x ⟨hx₁, hx₂⟩
  have hp₁ : p ∈ ((insert p σ₁ : Finset E) : Set E) ∩ ((insert p σ₂ : Finset E) : Set E) :=
    ⟨Finset.mem_coe.mpr (Finset.mem_insert_self p σ₁), Finset.mem_coe.mpr (Finset.mem_insert_self p
        σ₂)⟩
  rcases exists_combo_of_mem_convexHull_insert (h.notMem_face h₁) hx₁ with rfl | ⟨z₁, hz₁, s₁, hs₁,
      hs₁', hxz₁⟩
  · exact subset_convexHull ℝ _ hp₁
  rcases exists_combo_of_mem_convexHull_insert (h.notMem_face h₂) hx₂ with hxp | ⟨z₂, hz₂, s₂, hs₂,
      -, hxz₂⟩
  · rw [hxp]
    exact subset_convexHull ℝ _ hp₁
  have hz₁L : z₁ ∈ L.space := L.convexHull_subset_space h₁ hz₁
  have hz₂L : z₂ ∈ L.space := L.convexHull_subset_space h₂ hz₂
  have hzz : z₂ = z₁ := by
    refine h.radial z₁ hz₁L z₂ hz₂L (s₁ / s₂) (div_pos hs₁ hs₂) ?_
    have hx : s₁ • (z₁ - p) = s₂ • (z₂ - p) := by
      have := hxz₁.symm.trans hxz₂
      rwa [add_right_inj] at this
    rw [div_eq_inv_mul, mul_smul, hx, smul_smul, inv_mul_cancel₀ hs₂.ne', one_smul, add_sub_cancel]
  rw [hzz] at hz₂
  have hzν : z₁ ∈ convexHull ℝ ((σ₁ : Set E) ∩ (σ₂ : Set E)) :=
    L.inter_subset_convexHull h₁ h₂ ⟨hz₁, hz₂⟩
  have hsub : (σ₁ : Set E) ∩ (σ₂ : Set E) ⊆
      ((insert p σ₁ : Finset E) : Set E) ∩ ((insert p σ₂ : Finset E) : Set E) :=
    inter_subset_inter (Finset.coe_subset.mpr (Finset.subset_insert p σ₁))
      (Finset.coe_subset.mpr (Finset.subset_insert p σ₂))
  rw [hxz₁, add_smul_sub_eq_combo]
  exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hp₁) (convexHull_mono hsub hzν)
    (by linarith) hs₁.le (by ring)

theorem coneFaces_inter (h : IsConeBase p L) {t₁ t₂ : Finset E} (h₁ : t₁ ∈ coneFaces p L)
    (h₂ : t₂ ∈ coneFaces p L) :
    convexHull ℝ (t₁ : Set E) ∩ convexHull ℝ (t₂ : Set E) ⊆
      convexHull ℝ ((t₁ : Set E) ∩ (t₂ : Set E)) := by
  have hsing : ∀ t ∈ coneFaces p L, convexHull ℝ (({p} : Finset E) : Set E) ∩ convexHull ℝ (t : Set
      E) ⊆
      convexHull ℝ ((({p} : Finset E) : Set E) ∩ (t : Set E)) := by
    intro t ht
    rintro x ⟨hx₁, hx₂⟩
    rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hx₁
    rw [hx₁] at hx₂ ⊢
    rcases ht with ht | rfl | ⟨σ, hσ, rfl⟩
    · exact absurd (L.convexHull_subset_space ht hx₂) h.notMem_space
    · exact subset_convexHull ℝ _ ⟨by simp, by simp⟩
    · exact subset_convexHull ℝ _ ⟨by simp, Finset.mem_coe.mpr (Finset.mem_insert_self p σ)⟩
  rcases h₁ with h₁ | rfl | ⟨σ₁, hσ₁, rfl⟩
  · rcases h₂ with h₂ | rfl | ⟨σ₂, hσ₂, rfl⟩
    · exact L.inter_subset_convexHull h₁ h₂
    · rw [Set.inter_comm, Set.inter_comm (t₁ : Set E)]
      exact hsing t₁ (Or.inl h₁)
    · exact coneFaces_inter_base_cone h h₁ hσ₂
  · exact hsing t₂ h₂
  · rcases h₂ with h₂ | rfl | ⟨σ₂, hσ₂, rfl⟩
    · rw [Set.inter_comm, Set.inter_comm ((insert p σ₁ : Finset E) : Set E)]
      exact coneFaces_inter_base_cone h h₂ hσ₁
    · rw [Set.inter_comm, Set.inter_comm ((insert p σ₁ : Finset E) : Set E)]
      exact hsing _ (Or.inr (Or.inr ⟨σ₁, hσ₁, rfl⟩))
    · exact coneFaces_inter_cone_cone h hσ₁ hσ₂

def coneComplex (h : IsConeBase p L) : Geometry.SimplicialComplex ℝ E where
  faces := coneFaces p L
  isRelLowerSet_faces := coneFaces_isRelLowerSet p L
  indep ht := coneFaces_indep h ht
  inter_subset_convexHull h₁ h₂ := coneFaces_inter h h₁ h₂

theorem mem_coneComplex_faces_iff (h : IsConeBase p L) {t : Finset E} :
    t ∈ (coneComplex h).faces ↔ t ∈ L.faces ∨ t = {p} ∨ ∃ σ ∈ L.faces, t = insert p σ := Iff.rfl

theorem coneComplex_faces_finite (h : IsConeBase p L) (hL : L.faces.Finite) :
    (coneComplex h).faces.Finite := by
  refine ((hL.union (Set.finite_singleton ({p} : Finset E))).union
    (hL.image fun σ => insert p σ)).subset ?_
  rintro t (ht | rfl | ⟨σ, hσ, rfl⟩)
  · exact Or.inl (Or.inl ht)
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr ⟨σ, hσ, rfl⟩

theorem mem_coneComplex_space_iff (h : IsConeBase p L) {x : E} :
    x ∈ (coneComplex h).space ↔
      x = p ∨ ∃ z ∈ L.space, ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ x = p + s • (z - p) := by
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    rcases ht with ht | rfl | ⟨σ, hσ, rfl⟩
    · exact Or.inr ⟨x, L.convexHull_subset_space ht hxt, 1, one_pos, le_rfl, by
        rw [one_smul, add_sub_cancel]⟩
    · rw [Finset.coe_singleton, convexHull_singleton] at hxt
      exact Or.inl hxt
    · rcases exists_combo_of_mem_convexHull_insert (h.notMem_face hσ) hxt with hxp | ⟨z, hz, s, hs,
        hs', hxz⟩
      · exact Or.inl hxp
      · exact Or.inr ⟨z, L.convexHull_subset_space hσ hz, s, hs, hs', hxz⟩
  · rintro (hxp | ⟨z, hz, s, hs, hs', rfl⟩)
    · rw [hxp]
      exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨{p}, Or.inr (Or.inl rfl), by simp⟩
    · obtain ⟨σ, hσ, hzσ⟩ := L.mem_space_iff.mp hz
      exact Geometry.SimplicialComplex.mem_space_iff.mpr
        ⟨insert p σ, Or.inr (Or.inr ⟨σ, hσ, rfl⟩), mem_convexHull_insert_of_combo hzσ hs.le hs'⟩

theorem space_subset_coneComplex_space (h : IsConeBase p L) : L.space ⊆ (coneComplex h).space :=
  fun x hx => (mem_coneComplex_space_iff h).mpr
    (Or.inr ⟨x, hx, 1, one_pos, le_rfl, by rw [one_smul, add_sub_cancel]⟩)

theorem apex_mem_coneComplex_space (h : IsConeBase p L) : p ∈ (coneComplex h).space :=
  (mem_coneComplex_space_iff h).mpr (Or.inl rfl)

theorem geometricLink_coneComplex_faces (h : IsConeBase p L) :
    (SimplicialComplex.geometricLink (coneComplex h) {p}).faces = L.faces := by
  ext t
  rw [SimplicialComplex.mem_geometricLink_singleton]
  constructor
  · rintro ⟨hne, hpt, hins⟩
    rcases hins with hins | hins | ⟨σ, hσ, hins⟩
    · exact absurd (L.convexHull_subset_space hins
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self p t)))) h.notMem_space
    · exfalso
      obtain ⟨v, hv⟩ := hne
      have : v ∈ ({p} : Finset E) := hins ▸ Finset.mem_insert_of_mem hv
      exact hpt ((Finset.mem_singleton.mp this) ▸ hv)
    · have : t = σ := by
        rw [← Finset.erase_insert hpt, hins, Finset.erase_insert (h.notMem_face hσ)]
      rw [this]
      exact hσ
  · intro ht
    exact ⟨L.nonempty_of_mem_faces ht, h.notMem_face ht, Or.inr (Or.inr ⟨t, ht, rfl⟩)⟩

end ConeComplex

section Star

variable [DecidableEq E] (K : Geometry.SimplicialComplex ℝ E) {p : E}

theorem coneFaces_geometricLink_subset (hp : {p} ∈ K.faces) :
    coneFaces p (SimplicialComplex.geometricLink K {p}) ⊆ K.faces := by
  rintro t (ht | rfl | ⟨σ, hσ, rfl⟩)
  · exact SimplicialComplex.geometricLink_le K {p} ht
  · exact hp
  · exact ((SimplicialComplex.mem_geometricLink_singleton K p σ).mp hσ).2.2

theorem closedStar_eq_coneComplex_space (hp : {p} ∈ K.faces) :
    closedStar K p = (coneComplex (isConeBase_geometricLink K (p := p))).space := by
  ext x
  rw [mem_coneComplex_space_iff]
  constructor
  · intro hx
    obtain ⟨t, ⟨ht, hpt⟩, hxt⟩ := mem_iUnion₂.mp hx
    have hpt' : p ∈ t := (Geometry.SimplicialComplex.vertex_mem_convexHull_iff (K := K) hp ht).mp hpt
    rw [← Finset.insert_erase hpt'] at hxt
    rcases exists_combo_of_mem_convexHull_insert (Finset.notMem_erase p t) hxt with hxp | ⟨z, hz, s,
        hs, hs', hxz⟩
    · exact Or.inl hxp
    · refine Or.inr ⟨z, ?_, s, hs, hs', hxz⟩
      refine Geometry.SimplicialComplex.mem_space_iff.mpr ⟨t.erase p, ?_, hz⟩
      refine (SimplicialComplex.mem_geometricLink_singleton K p _).mpr
        ⟨?_, Finset.notMem_erase p t, by rwa [Finset.insert_erase hpt']⟩
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.coe_empty, convexHull_empty] at hz
      exact hz
  · rintro (hxp | ⟨z, hz, s, hs, hs', rfl⟩)
    · rw [hxp]
      exact mem_biUnion (s := {s ∈ K.faces | p ∈ convexHull ℝ (s : Set E)})
        (t := fun s => convexHull ℝ (s : Set E)) ⟨hp, by simp⟩ (by simp)
    · obtain ⟨σ, hσ, hzσ⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hz
      obtain ⟨-, -, hins⟩ := (SimplicialComplex.mem_geometricLink_singleton K p σ).mp hσ
      exact mem_biUnion (s := {s ∈ K.faces | p ∈ convexHull ℝ (s : Set E)})
        (t := fun s => convexHull ℝ (s : Set E))
        ⟨hins, subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self p σ))⟩
        (mem_convexHull_insert_of_combo hzσ hs.le hs')

end Star

end DifferentialGeometry.Topology.PiecewiseLinear

end ConeComplexBody

section SubdivisionEdgePathBody

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsSubdivision.exists_path_of_edge [DecidableEq E] {K K' : Geometry.SimplicialComplex ℝ E}
    (hsub : IsSubdivision K' K) (hK' : K'.faces.Finite) {x y : E} (hxy : x ≠ y)
    (hε : ({x, y} : Finset E) ∈ K.faces) :
    ∃ (n : ℕ) (c : ℕ → ℝ), 0 < n ∧ c 0 = 0 ∧ c n = 1 ∧ StrictMonoOn c (Iic n) ∧
      (∀ i ≤ n, ({AffineMap.lineMap x y (c i)} : Finset E) ∈ K'.faces) ∧
      (∀ i < n, ({AffineMap.lineMap x y (c i), AffineMap.lineMap x y (c (i + 1))} : Finset E) ∈
        K'.faces) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ({AffineMap.lineMap x y t} : Finset E) ∈ K'.faces →
        ∃ i ≤ n, c i = t) ∧
      ∀ σ ∈ K'.faces, convexHull ℝ (σ : Set E) ⊆ segment ℝ x y → σ.card = 2 →
        ∃ i < n, σ = {AffineMap.lineMap x y (c i), AffineMap.lineMap x y (c (i + 1))} := by
  classical
  set L := AffineMap.lineMap (k := ℝ) x y
  have hLinj : Function.Injective L := AffineMap.lineMap_injective ℝ hxy
  have hseg : segment ℝ x y = L '' Icc 0 1 := segment_eq_image_lineMap ℝ x y
  have hL0 : L 0 = x := AffineMap.lineMap_apply_zero x y
  have hL1 : L 1 = y := AffineMap.lineMap_apply_one x y
  have hxK : ({x} : Finset E) ∈ K'.faces := hsub.singleton_mem
    (K.down_closed hε (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x {y}))
      (Finset.singleton_nonempty x))
  have hyK : ({y} : Finset E) ∈ K'.faces := hsub.singleton_mem
    (K.down_closed hε (Finset.singleton_subset_iff.mpr
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))) (Finset.singleton_nonempty y))
  set Λ : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ ({L t} : Finset E) ∈ K'.faces}
  have hΛfin : Λ.Finite := by
    refine Set.Finite.of_finite_image (f := fun t => ({L t} : Finset E))
      (hK'.subset ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ht.2
    · intro s _ t _ hst
      exact hLinj (Finset.singleton_injective hst)
  set Λf := hΛfin.toFinset with hΛf
  have hmemΛ : ∀ t, t ∈ Λf ↔ t ∈ Icc (0 : ℝ) 1 ∧ ({L t} : Finset E) ∈ K'.faces := fun t => by
    rw [hΛf, Set.Finite.mem_toFinset]
    rfl
  have h0 : (0 : ℝ) ∈ Λf := (hmemΛ 0).mpr ⟨⟨le_rfl, zero_le_one⟩, by rw [hL0]; exact hxK⟩
  have h1 : (1 : ℝ) ∈ Λf := (hmemΛ 1).mpr ⟨⟨zero_le_one, le_rfl⟩, by rw [hL1]; exact hyK⟩
  have hcard : 2 ≤ Λf.card := by
    have : ({0, 1} : Finset ℝ) ⊆ Λf := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact h0
      · rw [Finset.mem_singleton.mp ht]
        exact h1
    have h2 : ({0, 1} : Finset ℝ).card = 2 := Finset.card_pair zero_ne_one
    exact h2 ▸ Finset.card_le_card this
  set n := Λf.card - 1
  have hn : Λf.card = n + 1 := by omega
  set s := Λf.orderEmbOfFin hn with hsdef
  set c : ℕ → ℝ := fun i => if h : i < n + 1 then s ⟨i, h⟩ else 1 with hcdef
  have hc : ∀ i (h : i < n + 1), c i = s ⟨i, h⟩ := fun i h => by
    change (if h' : i < n + 1 then s ⟨i, h'⟩ else 1) = s ⟨i, h⟩
    rw [dite_eq_left h]
  have hcmem : ∀ i ≤ n, c i ∈ Λf := fun i hi => by
    rw [hc i (by omega)]
    exact Λf.orderEmbOfFin_mem hn _
  have hmono : StrictMonoOn c (Iic n) := by
    intro i hi j hj hij
    rw [hc i (by simp only [mem_Iic] at hi; omega), hc j (by simp only [mem_Iic] at hj; omega)]
    exact s.strictMono (Fin.mk_lt_mk.mpr hij)
  have hsurj : ∀ t ∈ Λf, ∃ i ≤ n, c i = t := by
    intro t ht
    have ht' : t ∈ Set.range s := by
      rw [hsdef, Finset.range_orderEmbOfFin]
      exact ht
    obtain ⟨⟨i, hi⟩, rfl⟩ := ht'
    exact ⟨i, by omega, hc i hi⟩
  have hΛIcc : ∀ t ∈ Λf, t ∈ Icc (0 : ℝ) 1 := fun t ht => ((hmemΛ t).mp ht).1
  have hc0 : c 0 = 0 := by
    rw [hc 0 (by omega), hsdef, Finset.orderEmbOfFin_zero hn (by omega)]
    exact le_antisymm (Finset.min'_le Λf 0 h0) (hΛIcc _ (Finset.min'_mem Λf _)).1
  have hcn : c n = 1 := by
    have hlast := Finset.orderEmbOfFin_last hn (by omega : 0 < n + 1)
    have hcn' : c n = Λf.max' ⟨0, h0⟩ := by
      rw [hc n (by omega), hsdef]
      exact hlast
    rw [hcn']
    exact le_antisymm (hΛIcc _ (Finset.max'_mem Λf _)).2 (Finset.le_max' Λf 1 h1)
  have hnpos : 0 < n := by
    by_contra h
    have hn0 : n = 0 := by omega
    have : c 0 = c n := by rw [hn0]
    rw [hc0, hcn] at this
    exact zero_ne_one this
  have hgap : ∀ i < n, ∀ t ∈ Λf, ¬ (c i < t ∧ t < c (i + 1)) := by
    rintro i hi t ht ⟨hlt, hgt⟩
    obtain ⟨j, hj, rfl⟩ := hsurj t ht
    have h1' : i < j := by
      by_contra h
      have hle : j ≤ i := by omega
      rcases hle.lt_or_eq with h' | h'
      · exact absurd (hmono (by simp only [mem_Iic]; omega) (by simp only [mem_Iic]; omega) h')
          (not_lt.mpr hlt.le)
      · rw [h'] at hlt
        exact lt_irrefl _ hlt
    have h2' : j < i + 1 := by
      by_contra h
      have hle : i + 1 ≤ j := by omega
      rcases hle.lt_or_eq with h' | h'
      · exact absurd (hmono (by simp only [mem_Iic]; omega) (by simp only [mem_Iic]; omega) h')
          (not_lt.mpr hgt.le)
      · rw [h'] at hgt
        exact lt_irrefl _ hgt
    omega
  have hparam : ∀ v ∈ segment ℝ x y, ∃ t ∈ Icc (0 : ℝ) 1, L t = v := by
    intro v hv
    rw [hseg] at hv
    obtain ⟨t, ht, rfl⟩ := hv
    exact ⟨t, ht, rfl⟩
  have hside : ∀ {σ : Finset E}, (σ : Set E) ⊆ segment ℝ x y → ∀ {m : ℝ},
      L m ∈ convexHull ℝ (σ : Set E) →
      (∃ u ∈ σ, ∃ tu ∈ Icc (0 : ℝ) 1, L tu = u ∧ tu ≤ m) ∧
        ∃ v ∈ σ, ∃ tv ∈ Icc (0 : ℝ) 1, L tv = v ∧ m ≤ tv := by
    intro σ hσ m hm
    constructor
    · by_contra hno
      push Not at hno
      have hsub' : (σ : Set E) ⊆ L '' Ioi m := by
        intro u hu
        obtain ⟨tu, htu, rfl⟩ := hparam u (hσ hu)
        exact ⟨tu, hno _ hu tu htu rfl, rfl⟩
      have hconv : convexHull ℝ (σ : Set E) ⊆ L '' Ioi m :=
        convexHull_min hsub' ((convex_Ioi m).affine_image L)
      obtain ⟨t, ht, htm⟩ := hconv hm
      exact lt_irrefl m (hLinj htm ▸ ht)
    · by_contra hno
      push Not at hno
      have hsub' : (σ : Set E) ⊆ L '' Iio m := by
        intro u hu
        obtain ⟨tu, htu, rfl⟩ := hparam u (hσ hu)
        exact ⟨tu, hno _ hu tu htu rfl, rfl⟩
      have hconv : convexHull ℝ (σ : Set E) ⊆ L '' Iio m :=
        convexHull_min hsub' ((convex_Iio m).affine_image L)
      obtain ⟨t, ht, htm⟩ := hconv hm
      exact lt_irrefl m (hLinj htm ▸ ht)
  have hbetween : ∀ {σ : Finset E} {a b t : ℝ}, a ≤ t → t ≤ b → L a ∈ σ → L b ∈ σ →
      L t ∈ convexHull ℝ (σ : Set E) := by
    intro σ a b t hat htb ha hb
    have hsegab : L t ∈ segment ℝ (L a) (L b) := by
      rw [← image_segment ℝ L a b, segment_eq_Icc (hat.trans htb)]
      exact ⟨t, ⟨hat, htb⟩, rfl⟩
    exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ha)
      (subset_convexHull ℝ _ hb) hsegab
  have hvert : ∀ i ≤ n, ({L (c i)} : Finset E) ∈ K'.faces := fun i hi =>
    ((hmemΛ _).mp (hcmem i hi)).2
  refine ⟨n, c, hnpos, hc0, hcn, hmono, hvert, ?_, ?_, ?_⟩
  · intro i hi
    set m := (c i + c (i + 1)) / 2 with hmdef
    have hci : c i < c (i + 1) := hmono (by simp only [mem_Iic]; omega)
      (by simp only [mem_Iic]; omega) (by omega)
    have hm1 : c i < m := by rw [hmdef]; linarith
    have hm2 : m < c (i + 1) := by rw [hmdef]; linarith
    have hmIcc : m ∈ Icc (0 : ℝ) 1 :=
      ⟨(hΛIcc _ (hcmem i hi.le)).1.trans hm1.le, hm2.le.trans (hΛIcc _ (hcmem (i + 1) hi)).2⟩
    have hmε : L m ∈ convexHull ℝ (({x, y} : Finset E) : Set E) := by
      rw [Finset.coe_pair, convexHull_pair, hseg]
      exact ⟨m, hmIcc, rfl⟩
    obtain ⟨σ, hσK, hmσ, hσε⟩ := hsub.exists_face_subset_of_mem hε hmε
    have hσseg : (σ : Set E) ⊆ segment ℝ x y := by
      rw [← convexHull_pair, ← Finset.coe_pair]
      exact (subset_convexHull ℝ _).trans hσε
    obtain ⟨⟨u, hu, tu, htu, rfl, htum⟩, ⟨v, hv, tv, htv, rfl, htvm⟩⟩ := hside hσseg hmσ
    have htuΛ : tu ∈ Λf := (hmemΛ tu).mpr ⟨htu, K'.down_closed hσK
      (Finset.singleton_subset_iff.mpr hu) (Finset.singleton_nonempty _)⟩
    have htvΛ : tv ∈ Λf := (hmemΛ tv).mpr ⟨htv, K'.down_closed hσK
      (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty _)⟩
    have htu' : tu ≤ c i := by
      by_contra h
      exact hgap i hi tu htuΛ ⟨lt_of_not_ge h, htum.trans_lt hm2⟩
    have htv' : c (i + 1) ≤ tv := by
      by_contra h
      exact hgap i hi tv htvΛ ⟨hm1.trans_le htvm, lt_of_not_ge h⟩
    have hpi : L (c i) ∈ σ := (Geometry.SimplicialComplex.vertex_mem_convexHull_iff (K := K') (hvert i hi.le) hσK).mp (hbetween htu' (hci.le.trans htv') hu hv)
    have hpi1 : L (c (i + 1)) ∈ σ := (Geometry.SimplicialComplex.vertex_mem_convexHull_iff (K := K') (hvert (i + 1) hi) hσK).mp (hbetween (htu'.trans hci.le) htv' hu hv)
    refine K'.down_closed hσK ?_ (Finset.insert_nonempty _ _)
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hpi
    · rw [Finset.mem_singleton.mp hz]
      exact hpi1
  · intro t ht htK
    exact hsurj t ((hmemΛ t).mpr ⟨ht, htK⟩)
  · intro σ hσK hσseg hσcard
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hσcard
    have hσseg' : (({u, v} : Finset E) : Set E) ⊆ segment ℝ x y :=
      (subset_convexHull ℝ _).trans hσseg
    obtain ⟨tu, htu, rfl⟩ := hparam u (hσseg' (by simp))
    obtain ⟨tv, htv, rfl⟩ := hparam v (hσseg' (by simp))
    have htuΛ : tu ∈ Λf := (hmemΛ tu).mpr ⟨htu, K'.down_closed hσK (by simp)
      (Finset.singleton_nonempty _)⟩
    have htvΛ : tv ∈ Λf := (hmemΛ tv).mpr ⟨htv, K'.down_closed hσK (by simp)
      (Finset.singleton_nonempty _)⟩
    obtain ⟨i, hi, rfl⟩ := hsurj tu htuΛ
    obtain ⟨j, hj, rfl⟩ := hsurj tv htvΛ
    have hij : i ≠ j := fun h => huv (by rw [h])
    have key : ∀ i j, i ≤ n → j ≤ n → i < j →
        ({L (c i), L (c j)} : Finset E) ∈ K'.faces → j = i + 1 := by
      intro i j hi hj hij hK
      by_contra hne
      have hlt : i + 1 < j := by omega
      have h1' : c i < c (i + 1) := hmono (by simp only [mem_Iic]; omega)
        (by simp only [mem_Iic]; omega) (by omega)
      have h2' : c (i + 1) < c j := hmono (by simp only [mem_Iic]; omega)
        (by simp only [mem_Iic]; omega) hlt
      have hmem := (Geometry.SimplicialComplex.vertex_mem_convexHull_iff (K := K') (hvert (i + 1) (by omega)) hK).mp (hbetween h1'.le h2'.le (by simp) (by simp))
      rcases Finset.mem_insert.mp hmem with h | h
      · exact absurd (hLinj h) h1'.ne'
      · exact absurd (hLinj (Finset.mem_singleton.mp h)) h2'.ne
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, by have := key i j hi hj h hσK; omega, by rw [key i j hi hj h hσK]⟩
    · refine ⟨j, by have := key j i hj hi h (by rw [Finset.pair_comm]; exact hσK); omega, ?_⟩
      rw [key j i hj hi h (by rw [Finset.pair_comm]; exact hσK), Finset.pair_comm]

end DifferentialGeometry.Topology.PiecewiseLinear

end SubdivisionEdgePathBody
