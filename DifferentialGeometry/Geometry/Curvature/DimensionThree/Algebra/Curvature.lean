import Mathlib.Tactic
import DifferentialGeometry.Tensor.Alternating.Fin3Components
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Multilinear.Basic
import DifferentialGeometry.Geometry.Curvature.Algebraic.Form

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open scoped BigOperators InnerProductSpace

def delta3 (i j : Fin 3) : Real :=
  if i = j then 1 else 0

def standardRicci3 (R : Fin 3 -> Fin 3 -> Fin 3 -> Fin 3 -> Real)
    (i j : Fin 3) : Real :=
  R 0 i 0 j + R 1 i 1 j + R 2 i 2 j

def standardScalar3 (R : Fin 3 -> Fin 3 -> Fin 3 -> Fin 3 -> Real) : Real :=
  standardRicci3 R 0 0 + standardRicci3 R 1 1 + standardRicci3 R 2 2

def standardRiemannFromRicciRhs3
    (R : Fin 3 -> Fin 3 -> Fin 3 -> Fin 3 -> Real)
    (i j k l : Fin 3) : Real :=
  delta3 i k * standardRicci3 R j l
    - delta3 i l * standardRicci3 R j k
    - delta3 j k * standardRicci3 R i l
    + delta3 j l * standardRicci3 R i k
    - (1 / 2 : Real) * standardScalar3 R *
        (delta3 i k * delta3 j l - delta3 i l * delta3 j k)

def displayedRiemannFromRicciRhs3
    (R : Fin 3 -> Fin 3 -> Fin 3 -> Fin 3 -> Real)
    (i j k l : Fin 3) : Real :=
  standardRicci3 R i l * delta3 j k
    - standardRicci3 R j l * delta3 i k
    - standardRicci3 R i k * delta3 j l
    + standardRicci3 R j k * delta3 i l
    - (1 / 2 : Real) * standardScalar3 R *
        (delta3 i l * delta3 j k - delta3 j l * delta3 i k)

def standardRiemannFromRicciResidual3
    (R : Fin 3 -> Fin 3 -> Fin 3 -> Fin 3 -> Real)
    (i j k l : Fin 3) : Real :=
  R i j k l - standardRiemannFromRicciRhs3 R i j k l

structure AlgebraicCurvatureSymmetries3
    (R : Fin 3 -> Fin 3 -> Fin 3 -> Fin 3 -> Real) : Prop where
  anti_first : forall i j k l, R j i k l = -R i j k l
  anti_last : forall i j k l, R i j l k = -R i j k l
  block_symm : forall i j k l, R k l i j = R i j k l

private theorem standardRicci3_symm_of_block
    {R : Fin 3 -> Fin 3 -> Fin 3 -> Fin 3 -> Real}
    (h_block : forall i j k l, R k l i j = R i j k l) :
    forall i j, standardRicci3 R i j = standardRicci3 R j i := by
  intro i j
  unfold standardRicci3
  have h0 := h_block 0 i 0 j
  have h1 := h_block 1 i 1 j
  have h2 := h_block 2 i 2 j
  linarith

private theorem standardRiemannFromRicciRhs3_anti_first
    {R : Fin 3 -> Fin 3 -> Fin 3 -> Fin 3 -> Real}
    (hRic_symm : forall i j, standardRicci3 R i j = standardRicci3 R j i) :
    forall i j k l,
      standardRiemannFromRicciRhs3 R j i k l =
        -standardRiemannFromRicciRhs3 R i j k l := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [standardRiemannFromRicciRhs3, standardScalar3, delta3, hRic_symm] <;> ring

private theorem standardRiemannFromRicciRhs3_anti_last
    {R : Fin 3 -> Fin 3 -> Fin 3 -> Fin 3 -> Real}
    (hRic_symm : forall i j, standardRicci3 R i j = standardRicci3 R j i) :
    forall i j k l,
      standardRiemannFromRicciRhs3 R i j l k =
        -standardRiemannFromRicciRhs3 R i j k l := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [standardRiemannFromRicciRhs3, standardScalar3, delta3, hRic_symm] <;> ring

private theorem standardRiemannFromRicciRhs3_block_symm
    {R : Fin 3 -> Fin 3 -> Fin 3 -> Fin 3 -> Real}
    (hRic_symm : forall i j, standardRicci3 R i j = standardRicci3 R j i) :
    forall i j k l,
      standardRiemannFromRicciRhs3 R k l i j =
        standardRiemannFromRicciRhs3 R i j k l := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [standardRiemannFromRicciRhs3, standardScalar3, delta3, hRic_symm] <;> ring

private theorem displayedRiemannFromRicciRhs3_eq_neg_standardRhs
    {R : Fin 3 -> Fin 3 -> Fin 3 -> Fin 3 -> Real}
    (hRic_symm : forall i j, standardRicci3 R i j = standardRicci3 R j i) :
    forall i j k l,
      displayedRiemannFromRicciRhs3 R i j k l =
        -standardRiemannFromRicciRhs3 R i j k l := by
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [displayedRiemannFromRicciRhs3, standardRiemannFromRicciRhs3, standardScalar3,
      delta3, hRic_symm] <;> ring

theorem tensor04_fin3_eq_zero_of_ordered_pair_components
    (T : Fin 3 -> Fin 3 -> Fin 3 -> Fin 3 -> Real)
    (h_anti_first : forall i j k l, T j i k l = -T i j k l)
    (h_anti_last : forall i j k l, T i j l k = -T i j k l)
    (h_components : forall i j k l, i < j -> k < l -> T i j k l = 0) :
    forall i j k l, T i j k l = 0 :=
  DifferentialGeometry.eq_zero_of_ordered_pair_components_fin3
    T h_anti_first h_anti_last h_components

theorem tensor04_fin3_eq_zero_of_ordered_block_components
    (T : Fin 3 -> Fin 3 -> Fin 3 -> Fin 3 -> Real)
    (h_anti_first : forall i j k l, T j i k l = -T i j k l)
    (h_anti_last : forall i j k l, T i j l k = -T i j k l)
    (h_block : forall i j k l, T k l i j = T i j k l)
    (h_components : forall i j k l, i < j -> k < l ->
      (i < k \/ (i = k /\ j <= l)) -> T i j k l = 0) :
    forall i j k l, T i j k l = 0 := by
  apply DifferentialGeometry.eq_zero_of_ordered_pair_components_fin3 T h_anti_first h_anti_last
  intro i j k l hij hkl
  by_cases hlex : i < k \/ (i = k /\ j <= l)
  · exact h_components i j k l hij hkl hlex
  · have hswap_lex : k < i \/ (k = i /\ l <= j) := by
      have h_not_i_lt_k : ¬ i < k := by
        intro hik
        exact hlex (Or.inl hik)
      have hki : k <= i := le_of_not_gt h_not_i_lt_k
      rcases lt_or_eq_of_le hki with hki_lt | hki_eq
      · exact Or.inl hki_lt
      · have hik_eq : i = k := hki_eq.symm
        have h_not_j_le_l : ¬ j <= l := by
          intro hjl
          exact hlex (Or.inr ⟨hik_eq, hjl⟩)
        have hlj : l <= j := le_of_lt (lt_of_not_ge h_not_j_le_l)
        exact Or.inr ⟨hki_eq, hlj⟩
    calc
      T i j k l = T k l i j := by
        exact (h_block i j k l).symm
      _ = 0 := h_components k l i j hkl hij hswap_lex

private structure RiemannFromRicci3DResidualPackage
    (R : Fin 3 -> Fin 3 -> Fin 3 -> Fin 3 -> Real) : Prop where
  anti_first : forall i j k l,
    standardRiemannFromRicciResidual3 R j i k l =
      -standardRiemannFromRicciResidual3 R i j k l
  anti_last : forall i j k l,
    standardRiemannFromRicciResidual3 R i j l k =
      -standardRiemannFromRicciResidual3 R i j k l
  block_symm : forall i j k l,
    standardRiemannFromRicciResidual3 R k l i j =
      standardRiemannFromRicciResidual3 R i j k l
  c0101 : standardRiemannFromRicciResidual3 R 0 1 0 1 = 0
  c0102 : standardRiemannFromRicciResidual3 R 0 1 0 2 = 0
  c0112 : standardRiemannFromRicciResidual3 R 0 1 1 2 = 0
  c0202 : standardRiemannFromRicciResidual3 R 0 2 0 2 = 0
  c0212 : standardRiemannFromRicciResidual3 R 0 2 1 2 = 0
  c1212 : standardRiemannFromRicciResidual3 R 1 2 1 2 = 0

private theorem residual_package_of_algebraic_curvature_symmetries3
    {R : Fin 3 -> Fin 3 -> Fin 3 -> Fin 3 -> Real}
    (h : AlgebraicCurvatureSymmetries3 R) :
    RiemannFromRicci3DResidualPackage R := by
  have hRic_symm : forall i j, standardRicci3 R i j = standardRicci3 R j i :=
    standardRicci3_symm_of_block h.block_symm
  refine
    { anti_first := ?_
      anti_last := ?_
      block_symm := ?_
      c0101 := ?_
      c0102 := ?_
      c0112 := ?_
      c0202 := ?_
      c0212 := ?_
      c1212 := ?_ }
  · intro i j k l
    have hR := h.anti_first i j k l
    have hRhs := standardRiemannFromRicciRhs3_anti_first hRic_symm i j k l
    unfold standardRiemannFromRicciResidual3
    linarith
  · intro i j k l
    have hR := h.anti_last i j k l
    have hRhs := standardRiemannFromRicciRhs3_anti_last hRic_symm i j k l
    unfold standardRiemannFromRicciResidual3
    linarith
  · intro i j k l
    have hR := h.block_symm i j k l
    have hRhs := standardRiemannFromRicciRhs3_block_symm hRic_symm i j k l
    unfold standardRiemannFromRicciResidual3
    linarith
  · simp [standardRiemannFromRicciResidual3, standardRiemannFromRicciRhs3, standardRicci3,
      standardScalar3, delta3]
    linarith [h.anti_first 0 0 0 0, h.anti_first 1 1 1 1,
      h.anti_first 2 2 2 2, h.anti_first 1 0 1 0,
      h.anti_last 0 1 0 1, h.anti_first 2 0 2 0,
      h.anti_last 0 2 0 2, h.anti_first 2 1 2 1,
      h.anti_last 1 2 1 2]
  · simp [standardRiemannFromRicciResidual3, standardRiemannFromRicciRhs3, standardRicci3,
      standardScalar3, delta3]
    linarith [h.anti_first 1 1 1 2, h.anti_last 2 1 2 2,
      h.anti_first 2 1 2 2]
  · simp [standardRiemannFromRicciResidual3, standardRiemannFromRicciRhs3, standardRicci3,
      standardScalar3, delta3]
    linarith [h.anti_first 0 0 0 2, h.anti_last 2 0 2 2,
      h.anti_first 1 0 1 2, h.anti_last 0 1 2 1]
  · simp [standardRiemannFromRicciResidual3, standardRiemannFromRicciRhs3, standardRicci3,
      standardScalar3, delta3]
    linarith [h.anti_first 0 0 0 0, h.anti_first 1 1 1 1,
      h.anti_first 2 2 2 2, h.anti_first 1 0 1 0,
      h.anti_last 0 1 0 1, h.anti_first 2 0 2 0,
      h.anti_last 0 2 0 2, h.anti_first 2 1 2 1,
      h.anti_last 1 2 1 2]
  · simp [standardRiemannFromRicciResidual3, standardRiemannFromRicciRhs3, standardRicci3,
      standardScalar3, delta3]
    linarith [h.anti_first 0 0 0 1, h.anti_last 1 0 1 1,
      h.anti_first 2 0 2 1, h.anti_last 0 2 1 2]
  · simp [standardRiemannFromRicciResidual3, standardRiemannFromRicciRhs3, standardRicci3,
      standardScalar3, delta3]
    linarith [h.anti_first 0 0 0 0, h.anti_first 1 1 1 1,
      h.anti_first 2 2 2 2, h.anti_first 1 0 1 0,
      h.anti_last 0 1 0 1, h.anti_first 2 0 2 0,
      h.anti_last 0 2 0 2, h.anti_first 2 1 2 1,
      h.anti_last 1 2 1 2]

private theorem residual_ordered_components_of_package
    {R : Fin 3 -> Fin 3 -> Fin 3 -> Fin 3 -> Real}
    (pkg : RiemannFromRicci3DResidualPackage R) :
    forall i j k l, i < j -> k < l ->
      (i < k \/ (i = k /\ j <= l)) ->
      standardRiemannFromRicciResidual3 R i j k l = 0 := by
  intro i j k l hij hkl hlex
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp at hij hkl hlex
  all_goals
    first
    | simpa using pkg.c0101
    | simpa using pkg.c0102
    | simpa using pkg.c0112
    | simpa using pkg.c0202
    | simpa using pkg.c0212
    | simpa using pkg.c1212

private theorem standardRiemannFromRicci3D_of_residual_package
    {R : Fin 3 -> Fin 3 -> Fin 3 -> Fin 3 -> Real}
    (pkg : RiemannFromRicci3DResidualPackage R) :
    forall i j k l, R i j k l = standardRiemannFromRicciRhs3 R i j k l := by
  intro i j k l
  have hz :
      standardRiemannFromRicciResidual3 R i j k l = 0 :=
    tensor04_fin3_eq_zero_of_ordered_block_components
      (standardRiemannFromRicciResidual3 R)
      pkg.anti_first pkg.anti_last pkg.block_symm
      (residual_ordered_components_of_package pkg) i j k l
  unfold standardRiemannFromRicciResidual3 at hz
  linarith

theorem standardRiemannFromRicci3D_of_algebraic_curvature_symmetries
    {R : Fin 3 -> Fin 3 -> Fin 3 -> Fin 3 -> Real}
    (h : AlgebraicCurvatureSymmetries3 R) :
    forall i j k l, R i j k l = standardRiemannFromRicciRhs3 R i j k l :=
  standardRiemannFromRicci3D_of_residual_package
    (residual_package_of_algebraic_curvature_symmetries3 h)

theorem displayedRiemannFromRicci3D_of_algebraic_curvature_symmetries
    {R : Fin 3 -> Fin 3 -> Fin 3 -> Fin 3 -> Real}
    (h : AlgebraicCurvatureSymmetries3 R) :
    forall i j k l, R i j l k = displayedRiemannFromRicciRhs3 R i j k l := by
  intro i j k l
  have hRic_symm : forall a b, standardRicci3 R a b = standardRicci3 R b a :=
    standardRicci3_symm_of_block h.block_symm
  have hstd := standardRiemannFromRicci3D_of_algebraic_curvature_symmetries h i j k l
  have hflip := h.anti_last i j k l
  have hrhs := displayedRiemannFromRicciRhs3_eq_neg_standardRhs hRic_symm i j k l
  linarith

private def fin4Slots3 (i j k l : Fin 3) : Fin 4 -> Fin 3 :=
  fun a => if a = 0 then i else if a = 1 then j else if a = 2 then k else l

private def fin4SlotsEquiv3 : (Fin 4 -> Fin 3) ≃ (((Fin 3 × Fin 3) × Fin 3) × Fin 3) where
  toFun f := (((f 0, f 1), f 2), f 3)
  invFun p := fin4Slots3 p.1.1.1 p.1.1.2 p.1.2 p.2
  left_inv f := by
    funext a
    fin_cases a <;> simp [fin4Slots3]
  right_inv p := by
    rcases p with ⟨⟨⟨i, j⟩, k⟩, l⟩
    simp [fin4Slots3]

private theorem sum_fin_four_slots {α : Type*} [AddCommMonoid α]
    (F : (Fin 4 -> Fin 3) -> α) :
    (∑ r : Fin 4 -> Fin 3, F r) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        F (fin4Slots3 i j k l) := by
  classical
  rw [Fintype.sum_equiv fin4SlotsEquiv3 F
    (fun p : (((Fin 3 × Fin 3) × Fin 3) × Fin 3) =>
      F (fin4Slots3 p.1.1.1 p.1.1.2 p.1.2 p.2))]
  · repeat rw [Fintype.sum_prod_type]
  · intro r
    have h : fin4Slots3 (fin4SlotsEquiv3 r).1.1.1 (fin4SlotsEquiv3 r).1.1.2
        (fin4SlotsEquiv3 r).1.2 (fin4SlotsEquiv3 r).2 = r := by
      change fin4SlotsEquiv3.symm (fin4SlotsEquiv3 r) = r
      exact fin4SlotsEquiv3.left_inv r
    rw [h]

private def fin2Slots3 (i j : Fin 3) : Fin 2 -> Fin 3 :=
  fun a => if a = 0 then i else j

private def fin2SlotsEquiv3 : (Fin 2 -> Fin 3) ≃ (Fin 3 × Fin 3) where
  toFun f := (f 0, f 1)
  invFun p := fin2Slots3 p.1 p.2
  left_inv f := by
    funext a
    fin_cases a <;> simp [fin2Slots3]
  right_inv p := by
    rcases p with ⟨i, j⟩
    simp [fin2Slots3]

private theorem sum_fin_two_slots {α : Type*} [AddCommMonoid α]
    (F : (Fin 2 -> Fin 3) -> α) :
    (∑ r : Fin 2 -> Fin 3, F r) = ∑ i : Fin 3, ∑ j : Fin 3, F (fin2Slots3 i j) := by
  classical
  rw [Fintype.sum_equiv fin2SlotsEquiv3 F
    (fun p : Fin 3 × Fin 3 => F (fin2Slots3 p.1 p.2))]
  · rw [Fintype.sum_prod_type]
  · intro r
    have h : fin2Slots3 (fin2SlotsEquiv3 r).1 (fin2SlotsEquiv3 r).2 = r := by
      change fin2SlotsEquiv3.symm (fin2SlotsEquiv3 r) = r
      exact fin2SlotsEquiv3.left_inv r
    rw [h]

private theorem isAlgCurvForm_smul_second {V : Type*} [AddCommGroup V] [Module Real V]
    {R : V -> V -> V -> V -> Real} (hR : IsAlgCurvForm R)
    (c : Real) (x y z w : V) :
    R x (c • y) z w = c * R x y z w := by
  rw [hR.anti_first x (c • y), hR.smul_left c y x, hR.anti_first y x]
  ring

private theorem isAlgCurvForm_smul_third {V : Type*} [AddCommGroup V] [Module Real V]
    {R : V -> V -> V -> V -> Real} (hR : IsAlgCurvForm R)
    (c : Real) (x y z w : V) :
    R x y (c • z) w = c * R x y z w := by
  rw [hR.pair_swap x y (c • z) w, hR.smul_left c z w x y, hR.pair_swap z w x y]

private theorem isAlgCurvForm_smul_fourth {V : Type*} [AddCommGroup V] [Module Real V]
    {R : V -> V -> V -> V -> Real} (hR : IsAlgCurvForm R)
    (c : Real) (x y z w : V) :
    R x y z (c • w) = c * R x y z w := by
  rw [hR.anti_last x y z (c • w), isAlgCurvForm_smul_third hR c x y w z,
    hR.anti_last x y z w]
  ring

theorem eq_ricci_formula_of_finrank_eq_three {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace Real V] [FiniteDimensional Real V]
    (_h : Module.finrank Real V = 3) (R : V -> V -> V -> V -> Real)
    (hR : IsAlgCurvForm R) (Ric : V -> V -> Real) (S : Real)
    (b : OrthonormalBasis (Fin 3) Real V)
    (hRic : forall x z, Ric x z = ∑ i, R (b i) x (b i) z)
    (hS : S = ∑ i, Ric (b i) (b i)) :
    forall x y z w, R x y z w =
      Ric x z * inner ℝ y w - Ric y z * inner ℝ x w - Ric x w * inner ℝ y z +
        Ric y w * inner ℝ x z - (S / 2) *
          (inner ℝ x z * inner ℝ y w - inner ℝ y z * inner ℝ x w) := by
  classical
  intro x y z w
  let C : Fin 3 -> Fin 3 -> Fin 3 -> Fin 3 -> Real :=
    fun i j k l => R (b i) (b j) (b k) (b l)
  have hC : AlgebraicCurvatureSymmetries3 C := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j k l
      have hh := hR.anti_first (b i) (b j) (b k) (b l)
      change C i j k l = -C j i k l at hh
      linarith
    · intro i j k l
      have hh := hR.anti_last (b i) (b j) (b k) (b l)
      change C i j k l = -C i j l k at hh
      linarith
    · intro i j k l
      exact (hR.pair_swap (b i) (b j) (b k) (b l)).symm
  have hstd : forall i j k l, C i j k l = standardRiemannFromRicciRhs3 C i j k l :=
    standardRiemannFromRicci3D_of_algebraic_curvature_symmetries hC
  have hRicC : forall a c, standardRicci3 C a c = Ric (b a) (b c) := by
    intro a c
    rw [hRic (b a) (b c)]
    simp only [standardRicci3, C, Fin.sum_univ_three]
  have hSC : standardScalar3 C = S := by
    rw [hS]
    simp only [standardScalar3, standardRicci3, C, Fin.sum_univ_three]
    rw [hRic (b 0) (b 0), hRic (b 1) (b 1), hRic (b 2) (b 2)]
    simp only [Fin.sum_univ_three]
  have hsmul2 := fun c x y z w => isAlgCurvForm_smul_second hR c x y z w
  have hsmul3 := fun c x y z w => isAlgCurvForm_smul_third hR c x y z w
  have hsmul4 := fun c x y z w => isAlgCurvForm_smul_fourth hR c x y z w
  let Rm : MultilinearMap Real (fun _ : Fin 4 => V) Real :=
    MultilinearMap.mk' (fun m => R (m 0) (m 1) (m 2) (m 3))
      (by
        intro m i x y
        fin_cases i <;>
          simp [Function.update, hR.add_left, hR.add_two, hR.add_three, hR.add_four])
      (by
        intro m i c x
        fin_cases i <;>
          simp [Function.update, hR.smul_left, hsmul2, hsmul3, hsmul4])
  let mvec : Fin 4 -> V := ![x, y, z, w]
  let coeff : Fin 4 -> Fin 3 -> Real := fun i j => b.repr (mvec i) j
  have hmvec : mvec = fun i => ∑ j, coeff i j • b j := by
    funext i
    fin_cases i <;> simp [mvec, coeff, b.sum_repr]
  have hexp : R x y z w = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      coeff 0 i * coeff 1 j * coeff 2 k * coeff 3 l * C i j k l := by
    calc
      R x y z w = Rm mvec := rfl
      _ = Rm (fun i => ∑ j, coeff i j • b j) := by rw [hmvec]
      _ = ∑ r : Fin 4 -> Fin 3, Rm (fun i => coeff i (r i) • b (r i)) := by
        rw [MultilinearMap.map_sum]
      _ = ∑ r : Fin 4 -> Fin 3,
          (∏ i : Fin 4, coeff i (r i)) * R (b (r 0)) (b (r 1)) (b (r 2)) (b (r 3)) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [MultilinearMap.map_smul_univ]
        simp [Rm, smul_eq_mul]
      _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          (coeff 0 i * coeff 1 j * coeff 2 k * coeff 3 l) * C i j k l := by
        rw [sum_fin_four_slots]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        simp [fin4Slots3, C, Fin.prod_univ_four, mul_assoc]
      _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          coeff 0 i * coeff 1 j * coeff 2 k * coeff 3 l * C i j k l := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        ring
  let Ricm : MultilinearMap Real (fun _ : Fin 2 => V) Real :=
    MultilinearMap.mk' (fun m => Ric (m 0) (m 1))
      (by
        intro m i x y
        fin_cases i <;>
          simp [Function.update, hRic, hR.add_two, hR.add_four, Finset.sum_add_distrib])
      (by
        intro m i c x
        fin_cases i <;>
          simp [Function.update, hRic, hsmul2, hsmul4, Finset.mul_sum])
  have hRicExp : forall p q, Ric p q =
      ∑ i : Fin 3, ∑ j : Fin 3, b.repr p i * b.repr q j * Ric (b i) (b j) := by
    intro p q
    let nvec : Fin 2 -> V := ![p, q]
    let dcoeff : Fin 2 -> Fin 3 -> Real := fun i j => b.repr (nvec i) j
    have hnvec : nvec = fun i => ∑ j, dcoeff i j • b j := by
      funext i
      fin_cases i <;> simp [nvec, dcoeff, b.sum_repr]
    calc
      Ric p q = Ricm nvec := rfl
      _ = Ricm (fun i => ∑ j, dcoeff i j • b j) := by rw [hnvec]
      _ = ∑ r : Fin 2 -> Fin 3, Ricm (fun i => dcoeff i (r i) • b (r i)) := by
        rw [MultilinearMap.map_sum]
      _ = ∑ r : Fin 2 -> Fin 3,
          (∏ i : Fin 2, dcoeff i (r i)) * Ric (b (r 0)) (b (r 1)) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [MultilinearMap.map_smul_univ]
        simp [Ricm, smul_eq_mul]
      _ = ∑ i : Fin 3, ∑ j : Fin 3,
          dcoeff 0 i * dcoeff 1 j * Ric (b i) (b j) := by
        rw [sum_fin_two_slots]
        simp [fin2Slots3, Fin.prod_univ_two]
  have hinner : forall p q, inner ℝ p q = ∑ i : Fin 3, b.repr p i * b.repr q i := by
    intro p q
    rw [← b.sum_inner_mul_inner p q]
    apply Finset.sum_congr rfl
    intro i _
    rw [b.repr_apply_apply, b.repr_apply_apply, real_inner_comm]
  rw [hexp]
  rw [hinner y w, hinner x w, hinner y z, hinner x z]
  rw [hRicExp x z, hRicExp y z, hRicExp x w, hRicExp y w]
  simp only [Fin.sum_univ_three]
  simp_rw [hstd]
  unfold standardRiemannFromRicciRhs3
  simp only [hRicC]
  rw [hSC]
  simp [delta3, Fin.reduceEq, coeff, mvec]
  ring

end DifferentialGeometry.Geometry.Curvature
