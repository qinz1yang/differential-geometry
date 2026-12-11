/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CellEquivalence
public import DifferentialGeometry.Topology.PiecewiseLinear.PLPath
public import DifferentialGeometry.Topology.PiecewiseLinear.Product
public import DifferentialGeometry.Topology.PiecewiseLinear.PLImage
public import DifferentialGeometry.Topology.PiecewiseLinear.SimplexGeometry
public import DifferentialGeometry.Topology.Simplex.Coordinates
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

section

open Set

open Convexity.StdSimplex (coordinateSet convex_coordinateSet single_mem_coordinateSet)

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {ι : Type*} [Fintype ι]

open Classical in
private theorem linearMap_eq_sum_stdSimplex (ℓ : (ι → ℝ) →ₗ[ℝ] ℝ) (x : ι → ℝ) :
    ℓ x = ∑ i, x i * ℓ (Pi.single i 1) := by
  classical
  have heq : x = ∑ i, x i • Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [heq]
  simp only [map_sum, map_smul, smul_eq_mul]

open Classical in
private theorem exists_pos_coordinate_height_lt
    (ℓ : (ι → ℝ) →ₗ[ℝ] ℝ) {x : ι → ℝ} (hx : x ∈ coordinateSet ℝ ι) {r : ℝ}
    (hxr : ℓ x ≤ r) (havoid : ∀ i, ℓ (Pi.single i 1) ≠ r) :
    ∃ i, 0 < x i ∧ ℓ (Pi.single i 1) < r := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨i, hi⟩ : ∃ i, 0 < x i := by
    by_contra h
    push Not at h
    have hsum := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    rw [hx.2] at hsum
    norm_num at hsum
  have hgt : ∀ j, 0 < x j → r < ℓ (Pi.single j 1) :=
    fun j hj => lt_of_le_of_ne (hno j hj) (havoid j).symm
  have hsum : (∑ j, x j * r) < ∑ j, x j * ℓ (Pi.single j 1) := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · rcases (hx.1 j).eq_or_lt with hj | hj
      · simp only [← hj, zero_mul, le_refl]
      · exact mul_le_mul_of_nonneg_left (hgt j hj).le (hx.1 j)
    · exact mul_lt_mul_of_pos_left (hgt i hi) hi
  rw [← Finset.sum_mul, hx.2, one_mul, ← linearMap_eq_sum_stdSimplex ℓ x] at hsum
  exact hsum.not_ge hxr

open Classical in
private theorem exists_stdSimplex_height_of_lt
    (ℓ : (ι → ℝ) →ₗ[ℝ] ℝ) {x : ι → ℝ} (hx : x ∈ coordinateSet ℝ ι)
    {i : ι} (hi : 0 < x i) {r : ℝ} (hlo : ℓ (Pi.single i 1) < r) (hhi : r < ℓ x) :
    ∃ y ∈ coordinateSet ℝ ι, ℓ y = r ∧ ∀ j, y j = 0 ↔ x j = 0 := by
  classical
  let c := ℓ (Pi.single i 1)
  let t := (r - c) / (ℓ x - c)
  have hden : 0 < ℓ x - c := by dsimp [c]; linarith
  have ht : 0 < t := div_pos (by dsimp [c]; linarith) hden
  have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
  have hmul : t * (ℓ x - c) = r - c := div_mul_cancel₀ _ hden.ne'
  let y := t • x + (1 - t) • Pi.single i 1
  have hy : y ∈ coordinateSet ℝ ι := (convex_coordinateSet ℝ ι) hx (single_mem_coordinateSet ℝ i)
    ht.le (sub_nonneg.mpr ht1.le) (by ring)
  refine ⟨y, hy, ?_, ?_⟩
  · change ℓ (t • x + (1 - t) • Pi.single i 1) = r
    simp only [map_add, map_smul, smul_eq_mul]
    change t * ℓ x + (1 - t) * c = r
    nlinarith
  · intro j
    have hj : y j = t * x j + (1 - t) * (Pi.single i (1 : ℝ) : ι → ℝ) j := by
      simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · intro hyj
      have hnonneg : 0 ≤ (Pi.single i (1 : ℝ) : ι → ℝ) j := (single_mem_coordinateSet ℝ i).1 j
      have hxj := hx.1 j
      nlinarith
    · intro hxj
      have hji : j ≠ i := by intro heq; subst j; linarith
      rw [hj, hxj, Pi.single_eq_of_ne hji]
      ring

open Classical in
theorem exists_stdSimplex_same_support_height
    (ℓ : (ι → ℝ) →ₗ[ℝ] ℝ) {a b : ℝ}
    (hvertices : ∀ i, ℓ (Pi.single i 1) < a ∨ b < ℓ (Pi.single i 1))
    {x : ι → ℝ} (hx : x ∈ coordinateSet ℝ ι) (hxa : a ≤ ℓ x) (hxb : ℓ x ≤ b)
    {r : ℝ} (hra : a ≤ r) (hrb : r ≤ b) :
    ∃ y ∈ coordinateSet ℝ ι, ℓ y = r ∧ ∀ j, y j = 0 ↔ x j = 0 := by
  classical
  rcases lt_trichotomy (ℓ x) r with hlt | heq | hgt
  · obtain ⟨i, hi, hlow⟩ := exists_pos_coordinate_height_lt (-ℓ) hx
      (by simpa using (neg_le_neg hxa)) (r := -a) (by
        intro i heq
        have hval : ℓ (Pi.single i 1) = a := by simpa only [LinearMap.neg_apply, neg_inj] using heq
        rcases hvertices i with h | h <;> linarith)
    have hlow' : (-ℓ) (Pi.single i 1) < -r := by
      simp only [LinearMap.neg_apply] at hlow ⊢
      rcases hvertices i with h | h <;> linarith
    obtain ⟨y, hy, hyr, hsupport⟩ := exists_stdSimplex_height_of_lt (-ℓ) hx hi hlow'
      (by simpa using (neg_lt_neg hlt))
    exact ⟨y, hy, by simpa only [LinearMap.neg_apply, neg_inj] using hyr, hsupport⟩
  · exact ⟨x, hx, heq, fun _ => Iff.rfl⟩
  · obtain ⟨i, hi, hlow⟩ := exists_pos_coordinate_height_lt ℓ hx hxb (by
      intro i heq
      rcases hvertices i with h | h <;> linarith)
    have hlow' : ℓ (Pi.single i 1) < r := by
      rcases hvertices i with h | h
      · linarith
      · linarith
    exact exists_stdSimplex_height_of_lt ℓ hx hi hlow' hgt

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem nonneg_of_sign_eq_or_zero {a b : ℝ}
    (h : SignType.sign a = SignType.sign b ∨ SignType.sign a = 0) (hb : 0 ≤ b) : 0 ≤ a := by
  apply sign_nonneg_iff.mp
  rcases h with h | h
  · rw [h]
    exact sign_nonneg_iff.mpr hb
  · rw [h]

private theorem nonpos_of_sign_eq_or_zero {a b : ℝ}
    (h : SignType.sign a = SignType.sign b ∨ SignType.sign a = 0) (hb : b ≤ 0) : a ≤ 0 := by
  apply sign_nonpos_iff.mp
  rcases h with h | h
  · rw [h]
    exact sign_nonpos_iff.mpr hb
  · rw [h]

private theorem sign_eq_of_nonneg_of_zero_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hzero : a = 0 ↔ b = 0) : SignType.sign a = SignType.sign b := by
  by_cases h : a = 0
  · rw [h, hzero.mp h]
  · rw [sign_eq_one_iff.mpr (lt_of_le_of_ne ha (Ne.symm h)),
      sign_eq_one_iff.mpr (lt_of_le_of_ne hb (Ne.symm (hzero.not.mp h)))]

variable {ι : Type} [Fintype ι]

private def simplexSlabArrangement (ℓ : (ι → ℝ) →ₗ[ℝ] ℝ) (a b : ℝ) :
    ι ⊕ Fin 4 → (ι → ℝ) →ᵃ[ℝ] ℝ :=
  Sum.elim (fun i => (LinearMap.proj i).toAffineMap)
    ![(∑ i, (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)).toAffineMap - AffineMap.const ℝ _ 1,
      0, ℓ.toAffineMap - AffineMap.const ℝ _ a, ℓ.toAffineMap - AffineMap.const ℝ _ b]

private def simplexPrismArrangement (ℓ : (ι → ℝ) →ₗ[ℝ] ℝ) (a b r : ℝ) :
    ι ⊕ Fin 4 → ((ι → ℝ) × ℝ) →ᵃ[ℝ] ℝ :=
  Sum.elim (fun i => ((LinearMap.proj i).comp (LinearMap.fst ℝ (ι → ℝ) ℝ)).toAffineMap)
    ![((∑ i, (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)).comp
        (LinearMap.fst ℝ (ι → ℝ) ℝ)).toAffineMap - AffineMap.const ℝ _ 1,
      (ℓ.comp (LinearMap.fst ℝ (ι → ℝ) ℝ)).toAffineMap - AffineMap.const ℝ _ r,
      (LinearMap.snd ℝ (ι → ℝ) ℝ).toAffineMap - AffineMap.const ℝ _ a,
      (LinearMap.snd ℝ (ι → ℝ) ℝ).toAffineMap - AffineMap.const ℝ _ b]

private theorem simplexSlabArrangement_apply (ℓ : (ι → ℝ) →ₗ[ℝ] ℝ) (a b : ℝ)
    (x : ι → ℝ) (i : ι ⊕ Fin 4) :
    simplexSlabArrangement ℓ a b i x = Sum.elim x ![∑ j, x j - 1, 0, ℓ x - a, ℓ x - b] i := by
  rcases i with i | i
  · rfl
  · fin_cases i <;> simp [simplexSlabArrangement]

private theorem simplexPrismArrangement_apply (ℓ : (ι → ℝ) →ₗ[ℝ] ℝ) (a b r : ℝ)
    (x : (ι → ℝ) × ℝ) (i : ι ⊕ Fin 4) :
    simplexPrismArrangement ℓ a b r i x =
      Sum.elim x.1 ![∑ j, x.1 j - 1, ℓ x.1 - r, x.2 - a, x.2 - b] i := by
  rcases i with i | i
  · rfl
  · fin_cases i <;> simp [simplexPrismArrangement]

private theorem isCellClosed_simplexSlab (ℓ : (ι → ℝ) →ₗ[ℝ] ℝ) (a b : ℝ) :
    IsCellClosed (simplexSlabArrangement ℓ a b)
      (Convexity.StdSimplex.coordinateSet ℝ ι ∩ {x | a ≤ ℓ x ∧ ℓ x ≤ b}) := by
  rintro x ⟨hx, hxa, hxb⟩ y hy
  have hsign (i) := hy i
  simp only [signVec, simplexSlabArrangement_apply] at hsign
  have hsum := hsign (Sum.inr 0)
  simp only [Sum.elim_inr, Matrix.cons_val_zero, hx.2, sub_self, sign_zero] at hsum
  have hyone : ∑ i, y i = 1 := by
    have hz := sign_eq_zero_iff.mp (hsum.elim id id)
    linarith
  refine ⟨⟨fun i => nonneg_of_sign_eq_or_zero (hsign (Sum.inl i)) (hx.1 i), hyone⟩, ?_, ?_⟩
  · have h := nonneg_of_sign_eq_or_zero (hsign (Sum.inr 2)) (sub_nonneg.mpr hxa)
    exact sub_nonneg.mp h
  · have h := nonpos_of_sign_eq_or_zero (hsign (Sum.inr 3)) (sub_nonpos.mpr hxb)
    exact sub_nonpos.mp h

private theorem isCellClosed_simplexPrism (ℓ : (ι → ℝ) →ₗ[ℝ] ℝ) (a b r : ℝ) :
    IsCellClosed (simplexPrismArrangement ℓ a b r)
      ((Convexity.StdSimplex.coordinateSet ℝ ι ∩ {x | ℓ x = r}) ×ˢ Icc a b) := by
  rintro x ⟨⟨hx, hxlevel⟩, hxa, hxb⟩ y hy
  change ℓ x.1 = r at hxlevel
  have hsign (i) := hy i
  simp only [signVec, simplexPrismArrangement_apply] at hsign
  have hsum := hsign (Sum.inr 0)
  simp only [Sum.elim_inr, Matrix.cons_val_zero, hx.2, sub_self, sign_zero] at hsum
  have hyone : ∑ i, y.1 i = 1 := by
    have hz := sign_eq_zero_iff.mp (hsum.elim id id)
    linarith
  have hlevel := hsign (Sum.inr 1)
  have hyzero : ℓ y.1 - r = 0 := by
    apply sign_eq_zero_iff.mp
    simpa only [Sum.elim_inr, Matrix.cons_val_one, Matrix.cons_val_zero,
      hxlevel, sub_self, sign_zero, or_self] using hlevel
  refine ⟨⟨⟨fun i => nonneg_of_sign_eq_or_zero (hsign (Sum.inl i)) (hx.1 i), hyone⟩,
    sub_eq_zero.mp hyzero⟩, ?_, ?_⟩
  · exact sub_nonneg.mp (nonneg_of_sign_eq_or_zero (hsign (Sum.inr 2)) (sub_nonneg.mpr hxa))
  · exact sub_nonpos.mp (nonpos_of_sign_eq_or_zero (hsign (Sum.inr 3)) (sub_nonpos.mpr hxb))

open Classical in
private theorem cellsOf_simplexSlab_eq_simplexPrism (ℓ : (ι → ℝ) →ₗ[ℝ] ℝ) {a b r : ℝ} (hr : r ∈ Icc
    a b)
    (hvertices : ∀ i, ℓ (Pi.single i 1) < a ∨ b < ℓ (Pi.single i 1)) :
    cellsOf (simplexSlabArrangement ℓ a b) (Convexity.StdSimplex.coordinateSet ℝ ι ∩ {x | a ≤ ℓ x ∧ ℓ x ≤ b}) =
      cellsOf (simplexPrismArrangement ℓ a b r) ((Convexity.StdSimplex.coordinateSet ℝ ι ∩ {x | ℓ x = r}) ×ˢ Icc a b) := by
  ext σ
  constructor
  · rintro ⟨x, ⟨hx, hxa, hxb⟩, rfl⟩
    obtain ⟨y, hy, hya, hsupport⟩ := exists_stdSimplex_same_support_height ℓ hvertices
      hx hxa hxb hr.1 hr.2
    refine ⟨(y, ℓ x), ⟨⟨hy, hya⟩, hxa, hxb⟩, ?_⟩
    funext i
    simp only [signVec, simplexSlabArrangement_apply, simplexPrismArrangement_apply]
    rcases i with i | i
    · exact sign_eq_of_nonneg_of_zero_iff (hy.1 i) (hx.1 i) (hsupport i)
    · fin_cases i <;> simp [hx.2, hy.2, hya]
  · rintro ⟨⟨x, t⟩, ⟨⟨hx, hxa⟩, hta, htb⟩, rfl⟩
    change ℓ x = r at hxa
    obtain ⟨y, hy, hyt, hsupport⟩ := exists_stdSimplex_same_support_height ℓ hvertices
      hx (hr.1.trans hxa.ge) (hxa.le.trans hr.2) (r := t) hta htb
    refine ⟨y, ⟨hy, hyt.symm ▸ hta, hyt.symm ▸ htb⟩, ?_⟩
    funext i
    simp only [signVec, simplexSlabArrangement_apply, simplexPrismArrangement_apply]
    rcases i with i | i
    · exact sign_eq_of_nonneg_of_zero_iff (hy.1 i) (hx.1 i) (hsupport i)
    · fin_cases i <;> simp [hx.2, hy.2, hxa, hyt]

open Classical in
theorem exists_isPLHomeomorphOn_stdSimplex_slab_prism
    (ℓ : (ι → ℝ) →ₗ[ℝ] ℝ) {a b r : ℝ} (hr : r ∈ Icc a b)
    (hvertices : ∀ i, ℓ (Pi.single i 1) < a ∨ b < ℓ (Pi.single i 1)) :
    ∃ f : (ι → ℝ) → (ι → ℝ) × ℝ,
      IsPLHomeomorphOn f (Convexity.StdSimplex.coordinateSet ℝ ι ∩ {x | a ≤ ℓ x ∧ ℓ x ≤ b})
        ((Convexity.StdSimplex.coordinateSet ℝ ι ∩ {x | ℓ x = r}) ×ˢ Icc a b) ∧
      ∀ x ∈ Convexity.StdSimplex.coordinateSet ℝ ι ∩ {x | a ≤ ℓ x ∧ ℓ x ≤ b},
        (∀ i, (f x).1 i = 0 ↔ x i = 0) ∧ ((f x).2 = a ↔ ℓ x = a) ∧
          ((f x).2 = b ↔ ℓ x = b) := by
  classical
  have hP : IsCompact (Convexity.StdSimplex.coordinateSet ℝ ι ∩ {x | a ≤ ℓ x ∧ ℓ x ≤ b}) :=
    (Convexity.StdSimplex.isCompact_coordinateSet ℝ ι).inter_right ((isClosed_le continuous_const
        ℓ.continuous_of_finiteDimensional).inter
      (isClosed_le ℓ.continuous_of_finiteDimensional continuous_const))
  have hQ : IsCompact ((Convexity.StdSimplex.coordinateSet ℝ ι ∩ {x | ℓ x = r}) ×ˢ Icc a b) :=
    ((Convexity.StdSimplex.isCompact_coordinateSet ℝ ι).inter_right
      (isClosed_eq ℓ.continuous_of_finiteDimensional continuous_const)).prod isCompact_Icc
  obtain ⟨f, hf, hsign⟩ := exists_isPLHomeomorphOn_of_cellsOf_eq
    (simplexSlabArrangement ℓ a b) _ (simplexPrismArrangement ℓ a b r) _
    (isCellClosed_simplexSlab ℓ a b) hP (isCellClosed_simplexPrism ℓ a b r) hQ
    (cellsOf_simplexSlab_eq_simplexPrism ℓ hr hvertices)
  refine ⟨f, hf, ?_⟩
  intro x hx
  have heq (i) := congrFun (hsign x hx) i
  simp only [signVec, simplexSlabArrangement_apply, simplexPrismArrangement_apply] at heq
  refine ⟨fun i => ?_, ?_, ?_⟩
  · exact sign_eq_zero_iff.symm.trans ((congrArg (· = 0) (heq (Sum.inl i))).to_iff.trans
      sign_eq_zero_iff)
  · have h := (congrArg (· = 0) (heq (Sum.inr 2))).to_iff
    simpa [sign_eq_zero_iff, sub_eq_zero] using h
  · have h := (congrArg (· = 0) (heq (Sum.inr 3))).to_iff
    simpa [sign_eq_zero_iff, sub_eq_zero] using h

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_isPLHomeomorphOn_slab_prism_of_affineIndependent
    {ι : Type} [Finite ι] {v : ι → E} (hv : AffineIndependent ℝ v)
    (ℓ : E →ₗ[ℝ] ℝ) {a b r : ℝ} (hr : r ∈ Icc a b) (hvertices : ∀ i, ℓ (v i) < a ∨ b < ℓ (v i)) :
    ∃ f : E → E × ℝ,
      IsPLHomeomorphOn f (convexHull ℝ (range v) ∩ {x | a ≤ ℓ x ∧ ℓ x ≤ b})
        ((convexHull ℝ (range v) ∩ {x | ℓ x = r}) ×ˢ Icc a b) ∧
      ∀ x ∈ convexHull ℝ (range v) ∩ {x | a ≤ ℓ x ∧ ℓ x ≤ b},
        (∀ J : Set ι, (f x).1 ∈ convexHull ℝ (v '' J) ↔ x ∈ convexHull ℝ (v '' J)) ∧
        ((f x).2 = a ↔ ℓ x = a) ∧ ((f x).2 = b ↔ ℓ x = b) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let A := Fintype.linearCombination ℝ v
  let g := ℓ.comp A
  let P := Convexity.StdSimplex.coordinateSet ℝ ι ∩ {x | a ≤ g x ∧ g x ≤ b}
  let Q := Convexity.StdSimplex.coordinateSet ℝ ι ∩ {x | g x = r}
  have hA : IsPLHomeomorphOn A (Convexity.StdSimplex.coordinateSet ℝ ι) (convexHull ℝ (range v)) :=
    isPLHomeomorphOn_linearCombination_of_affineIndependent hv
  have hP : IsPolyhedron P :=
    ((isHPolytope_stdSimplex ι).inter_preimage isHPolytope_Icc g.toAffineMap).isPolyhedron
  have hsingle : IsHPolytope ({r} : Set ℝ) := by
    simpa only [Icc_self] using (isHPolytope_Icc (a := r) (b := r))
  have hQ : IsPolyhedron Q :=
    ((isHPolytope_stdSimplex ι).inter_preimage hsingle g.toAffineMap).isPolyhedron
  have hAslab : A '' P = convexHull ℝ (range v) ∩ {x | a ≤ ℓ x ∧ ℓ x ≤ b} := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy, hya, hyb⟩, rfl⟩
      exact ⟨hA.bijOn.mapsTo hy, hya, hyb⟩
    · rintro ⟨hx, hxa, hxb⟩
      obtain ⟨y, hy, rfl⟩ := hA.bijOn.surjOn hx
      exact ⟨y, ⟨hy, hxa, hxb⟩, rfl⟩
  have hAlevel : A '' Q = convexHull ℝ (range v) ∩ {x | ℓ x = r} := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy, hya⟩, rfl⟩
      exact ⟨hA.bijOn.mapsTo hy, hya⟩
    · rintro ⟨hx, hxa⟩
      obtain ⟨y, hy, rfl⟩ := hA.bijOn.surjOn hx
      exact ⟨y, ⟨hy, hxa⟩, rfl⟩
  have hfA := hA.restrict hP inter_subset_left
  have hfQ := hA.restrict hQ inter_subset_left
  rw [hAslab] at hfA
  rw [hAlevel] at hfQ
  have hgvertices : ∀ i, g (Pi.single i 1) < a ∨ b < g (Pi.single i 1) := by
    intro i
    simpa only [g, LinearMap.comp_apply, A, Fintype.linearCombination_apply_single, one_smul] using
        hvertices i
  obtain ⟨f₀, hf₀, hcontrol⟩ := exists_isPLHomeomorphOn_stdSimplex_slab_prism g hr hgvertices
  let f := Prod.map A id ∘ f₀ ∘ Function.invFunOn A P
  have hprod := hfQ.prodMap (isPLHomeomorphOn_id_of_isHPolytope (isHPolytope_Icc (a := a) (b := b)))
  refine ⟨f, (hfA.symm.trans hf₀).trans hprod, ?_⟩
  intro x hx
  let z := Function.invFunOn A P x
  have hz : z ∈ P := hfA.symm.bijOn.mapsTo hx
  have hAz : A z = x := hfA.bijOn.invOn_invFunOn.2 hx
  have himage := hf₀.bijOn.mapsTo hz
  obtain ⟨hsupport, hlow, hhigh⟩ := hcontrol z hz
  refine ⟨?_, ?_, ?_⟩
  · intro J
    change A (f₀ z).1 ∈ convexHull ℝ (v '' J) ↔ x ∈ convexHull ℝ (v '' J)
    rw [← hAz, linearCombination_mem_convexHull_image_iff_of_affineIndependent hv J himage.1.1,
      linearCombination_mem_convexHull_image_iff_of_affineIndependent hv J hz.1]
    exact forall_congr' fun i => imp_congr_right (fun _ => hsupport i)
  · change (f₀ z).2 = a ↔ ℓ x = a
    simpa only [g, LinearMap.comp_apply, hAz] using hlow
  · change (f₀ z).2 = b ↔ ℓ x = b
    simpa only [g, LinearMap.comp_apply, hAz] using hhigh

theorem exists_isPLHomeomorphOn_convexHull_slab_prism
    (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E))
    (ℓ : E →ₗ[ℝ] ℝ) {a b r : ℝ} (hr : r ∈ Icc a b) (hvertices : ∀ v ∈ T, ℓ v < a ∨ b < ℓ v) :
    ∃ f : E → E × ℝ,
      IsPLHomeomorphOn f (convexHull ℝ (T : Set E) ∩ {x | a ≤ ℓ x ∧ ℓ x ≤ b})
        ((convexHull ℝ (T : Set E) ∩ {x | ℓ x = r}) ×ˢ Icc a b) ∧
      ∀ x ∈ convexHull ℝ (T : Set E) ∩ {x | a ≤ ℓ x ∧ ℓ x ≤ b},
        (∀ t ⊆ T, (f x).1 ∈ convexHull ℝ (t : Set E) ↔ x ∈ convexHull ℝ (t : Set E)) ∧
        ((f x).2 = a ↔ ℓ x = a) ∧ ((f x).2 = b ↔ ℓ x = b) := by
  classical
  let e : Fin T.card ≃ T := T.equivFin.symm
  let v : Fin T.card → E := fun i => e i
  have hv : AffineIndependent ℝ v := hT.comp_embedding e.toEmbedding
  have hrange : range v = (T : Set E) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩
  obtain ⟨f, hf, hcontrol⟩ := exists_isPLHomeomorphOn_slab_prism_of_affineIndependent hv ℓ hr
    (fun i => hvertices (v i) (e i).property)
  rw [hrange] at hf hcontrol
  refine ⟨f, hf, ?_⟩
  intro x hx
  obtain ⟨hfaces, hlow, hhigh⟩ := hcontrol x hx
  refine ⟨?_, hlow, hhigh⟩
  intro t ht
  have himage : v '' {i | v i ∈ t} = (t : Set E) := by
    apply Subset.antisymm
    · rintro _ ⟨i, hi, rfl⟩
      exact hi
    · intro y hy
      obtain ⟨i, rfl⟩ := hrange.symm.subset (ht hy)
      exact ⟨i, hy, rfl⟩
  simpa only [himage] using hfaces {i | v i ∈ t}

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_isPLHomeomorphOn_face_slab_prism
    (K : Geometry.SimplicialComplex ℝ E) {T : Finset E} (hT : T ∈ K.faces)
    (ℓ : E →ₗ[ℝ] ℝ) {a b r : ℝ} (hr : r ∈ Icc a b)
    (hvertices : ∀ v ∈ T, ℓ v < a ∨ b < ℓ v) :
    ∃ f : E → E × ℝ,
      IsPLHomeomorphOn f (convexHull ℝ (T : Set E) ∩ {x | a ≤ ℓ x ∧ ℓ x ≤ b})
        ((convexHull ℝ (T : Set E) ∩ {x | ℓ x = r}) ×ˢ Icc a b) ∧
      ∀ x ∈ convexHull ℝ (T : Set E) ∩ {x | a ≤ ℓ x ∧ ℓ x ≤ b},
        (∀ A : Geometry.SimplicialComplex ℝ E, A.faces ⊆ K.faces →
          ((f x).1 ∈ A.space ↔ x ∈ A.space)) ∧
        ((f x).2 = a ↔ ℓ x = a) ∧ ((f x).2 = b ↔ ℓ x = b) := by
  classical
  obtain ⟨f, hf, hcontrol⟩ := exists_isPLHomeomorphOn_convexHull_slab_prism T (K.indep hT) ℓ hr
      hvertices
  refine ⟨f, hf, ?_⟩
  intro x hx
  obtain ⟨hfaces, hlow, hhigh⟩ := hcontrol x hx
  have hy := hf.bijOn.mapsTo hx
  have hface (t : Finset E) (ht : t ∈ K.faces) :
      (f x).1 ∈ convexHull ℝ (t : Set E) ↔ x ∈ convexHull ℝ (t : Set E) := by
    have hsub := hfaces (T ∩ t) Finset.inter_subset_left
    constructor
    · intro hyt
      have hyi : (f x).1 ∈ convexHull ℝ ((T ∩ t : Finset E) : Set E) := by
        simpa only [Finset.coe_inter] using K.inter_subset_convexHull hT ht ⟨hy.1.1, hyt⟩
      exact convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_right) (hsub.mp hyi)
    · intro hxt
      have hxi : x ∈ convexHull ℝ ((T ∩ t : Finset E) : Set E) := by
        simpa only [Finset.coe_inter] using K.inter_subset_convexHull hT ht ⟨hx.1, hxt⟩
      exact convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_right) (hsub.mpr hxi)
  refine ⟨?_, hlow, hhigh⟩
  intro A hA
  constructor
  · intro hyA
    obtain ⟨t, ht, hyt⟩ := A.mem_space_iff.mp hyA
    exact A.convexHull_subset_space ht ((hface t (hA ht)).mp hyt)
  · intro hxA
    obtain ⟨t, ht, hxt⟩ := A.mem_space_iff.mp hxA
    exact A.convexHull_subset_space ht ((hface t (hA ht)).mpr hxt)

end DifferentialGeometry.Topology.PiecewiseLinear
