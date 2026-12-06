module

public import DifferentialGeometry.Topology.Morse.Attachment.ModelCell.Defs
public import DifferentialGeometry.Topology.Attachment.EuclideanSplit
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

public section

namespace DifferentialGeometry.Topology.Morse

open Filter

open scoped _root_.Topology

noncomputable section

namespace CellAttachment

namespace Real

open Set Function Polynomial

theorem smoothTransition_deriv_zero_of_nonpos (x : ℝ) (hx : x ≤ 0) :
    deriv Real.smoothTransition x = 0 := by
  by_cases hx0 : x < 0
  · have hconst' : Filter.EventuallyEq (nhds x)
        (fun y : ℝ => Real.smoothTransition y) (fun _ => (0 : ℝ)) := by
      rw [Filter.EventuallyEq]
      filter_upwards [Iio_mem_nhds hx0] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    have hd : HasDerivAt Real.smoothTransition 0 x := by
      exact (hasDerivAt_const (x := x) (c := (0 : ℝ))).congr_of_eventuallyEq hconst'
    rw [hd.deriv]
  · have hxeq : x = 0 := le_antisymm hx (le_of_not_gt hx0)
    subst x
    have hτw : HasDerivWithinAt Real.smoothTransition 0 (Set.Iic 0) 0 := by
      have hconst : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Set.Iic 0) 0 :=
        hasDerivWithinAt_const (x := (0 : ℝ)) (s := Set.Iic 0) (c := (0 : ℝ))
      refine hconst.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy
      · simp
    exact HasDerivWithinAt.deriv_eq_zero hτw (uniqueDiffWithinAt_Iic 0)

theorem smoothTransition_deriv_zero_of_one_le (x : ℝ) (hx : 1 ≤ x) :
    deriv Real.smoothTransition x = 0 := by
  by_cases hx0 : 1 < x
  · have hconst' : Filter.EventuallyEq (nhds x)
        (fun y : ℝ => Real.smoothTransition y) (fun _ => (1 : ℝ)) := by
      rw [Filter.EventuallyEq]
      filter_upwards [Ioi_mem_nhds hx0] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    have hd : HasDerivAt Real.smoothTransition 0 x := by
      exact (hasDerivAt_const (x := x) (c := (1 : ℝ))).congr_of_eventuallyEq hconst'
    rw [hd.deriv]
  · have hxeq : x = 1 := le_antisymm (by linarith) hx
    subst x
    have hτw : HasDerivWithinAt Real.smoothTransition 0 (Set.Ici 1) 1 := by
      have hconst : HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) 0 (Set.Ici 1) 1 :=
        hasDerivWithinAt_const (x := (1 : ℝ)) (s := Set.Ici 1) (c := (1 : ℝ))
      refine hconst.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact Real.smoothTransition.one_of_one_le hy
      · simp
    exact HasDerivWithinAt.deriv_eq_zero hτw (uniqueDiffWithinAt_Ici 1)

end Real

theorem negPart_eq_split {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) :
    negPart hk y = EuclideanSplit.negPart hk (WithLp.toLp 2 y) := rfl

theorem posPart_eq_split {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) :
    posPart hk y = EuclideanSplit.posPart hk (WithLp.toLp 2 y) := rfl

theorem recombine_eq_split {n k : ℕ} (hk : k ≤ n) (a : EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin (n - k))) :
    WithLp.toLp 2 (recombine hk a b) = EuclideanSplit.recombine hk a b := rfl

theorem ofLp_recombine_eq_split {n k : ℕ} (hk : k ≤ n) (a : EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin (n - k))) :
    recombine hk a b = WithLp.ofLp (EuclideanSplit.recombine hk a b) := rfl

theorem recombine_decompose {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) :
    recombine hk (negPart hk y) (posPart hk y) = y := by
  have h := congrArg WithLp.ofLp (EuclideanSplit.recombine_decompose hk (WithLp.toLp 2 y))
  simpa [negPart_eq_split, posPart_eq_split, ofLp_recombine_eq_split] using h

theorem morseNormalForm_split {n k : ℕ} (hk : k ≤ n) (c : ℝ) (y : MorseModel n) :
    morseNormalForm hk c y =
      c + (1 / 2) * (‖posPart hk y‖ ^ 2 - ‖negPart hk y‖ ^ 2) := by
  dsimp [morseNormalForm]
  have hneg : (∑ i : Fin k, - (y (negIdx hk i)) ^ 2) = -‖negPart hk y‖ ^ 2 := by
    calc
      (∑ i : Fin k, - (y (negIdx hk i)) ^ 2) = -(∑ i : Fin k, (negPart hk y i) ^ 2) := by
        rw [Finset.sum_neg_distrib]
        congr 1
      _ = -‖negPart hk y‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq (negPart hk y)]
  have hpos : (∑ j : Fin (n - k), (y (posIdx hk j)) ^ 2) = ‖posPart hk y‖ ^ 2 := by
    calc
      (∑ j : Fin (n - k), (y (posIdx hk j)) ^ 2)
          = ∑ j : Fin (n - k), (posPart hk y j) ^ 2 := by
            apply Finset.sum_congr rfl
            intro j hj
            rfl
      _ = ‖posPart hk y‖ ^ 2 := by
        exact (EuclideanSpace.real_norm_sq_eq (posPart hk y)).symm
  rw [hneg, hpos]
  ring_nf

theorem morseNorm_piNorm_le {n : ℕ} (y : MorseModel n) : ‖y‖ ≤ morseNorm n y := by
  exact (pi_norm_le_iff_of_nonneg (ι := Fin n) (x := y) (r := morseNorm n y)
      (norm_nonneg _)).mpr (by
    intro i
    have h := PiLp.norm_apply_le (p := 2) (x := WithLp.toLp 2 y) i
    simpa [morseNorm] using h)

theorem morseNorm_sq_eq_negPart_add_posPart {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) :
    morseNorm n y ^ 2 = ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 := by
  rw [morseNorm, negPart_eq_split, posPart_eq_split]
  exact EuclideanSplit.norm_sq_eq_negPart_add_posPart hk (WithLp.toLp 2 y)

theorem negPart_recombine {n k : ℕ} (hk : k ≤ n) (a : EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin (n - k))) :
    negPart hk (recombine hk a b) = a := by
  rw [negPart_eq_split, recombine_eq_split]
  exact EuclideanSplit.negPart_recombine hk a b
theorem posPart_recombine {n k : ℕ} (hk : k ≤ n) (a : EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin (n - k))) :
    posPart hk (recombine hk a b) = b := by
  rw [posPart_eq_split, recombine_eq_split]
  exact EuclideanSplit.posPart_recombine hk a b

@[expose] noncomputable def coordClm {n : ℕ} (i : Fin n) : MorseModel n →L[ℝ] ℝ :=
  { toFun := fun y => y i
    map_add' := by intro x y; rfl
    map_smul' := by intro a x; rfl
    cont := continuous_apply i }

theorem fderiv_coord_sq {n : ℕ} (i : Fin n) (y w : MorseModel n) :
    fderiv ℝ (fun y : MorseModel n => (y i) ^ 2) y w =
      2 * (y i) * (w i) := by
  let L : MorseModel n →L[ℝ] ℝ := coordClm i
  have hL : fderiv ℝ (fun y : MorseModel n => L y) y = L := L.fderiv
  have hproj : fderiv ℝ (fun y : MorseModel n => y i) y = L := by
    change fderiv ℝ (fun y : MorseModel n => L y) y = L
    exact hL
  have hpow : fderiv ℝ (fun z : ℝ => z ^ 2) (y i) =
      (2 * y i) • (1 : ℝ →L[ℝ] ℝ) := by
    rw [show (fun z : ℝ => z ^ 2) = (fun z : ℝ => z) ^ 2 by rfl]
    rw [fderiv_pow (𝕜 := ℝ) (f := fun z : ℝ => z) (n := 2) (x := y i)
      differentiableAt_id]
    apply ContinuousLinearMap.ext
    intro z
    simp
  have hfun : (fun y : MorseModel n => (y i) ^ 2) =
      (fun z : ℝ => z ^ 2) ∘ (fun y : MorseModel n => L y) := by
    funext y
    change (y i) ^ 2 = (fun z : ℝ => z ^ 2) (L y)
    rfl
  calc
    fderiv ℝ (fun y : MorseModel n => (y i) ^ 2) y w
        = fderiv ℝ ((fun z : ℝ => z ^ 2) ∘ (fun y : MorseModel n => L y)) y w := by
          rw [hfun]
    _ = (fderiv ℝ (fun z : ℝ => z ^ 2) (L y) ∘ₗ fderiv ℝ (fun y : MorseModel n => L y) y) w := by
          exact congrArg (fun φ : MorseModel n →L[ℝ] ℝ => φ w)
            (fderiv_comp (x := y) (hg := (differentiableAt_id (x := L y)).pow 2)
              (hf := L.differentiableAt))
    _ = 2 * (y i) * (w i) := by
          simp [coordClm, L, hproj]
          ring

theorem fderiv_posPart_normSq {n k : ℕ} (hk : k ≤ n) (y w : MorseModel n) :
    fderiv ℝ (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) y w =
      2 * ∑ j : Fin (n - k), (posPart hk y j) * (posPart hk w j) := by
  have hfun : (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) =
      ∑ j ∈ (Finset.univ : Finset (Fin (n - k))),
        (fun y : MorseModel n => (posPart hk y j) ^ 2) := by
    funext y
    rw [EuclideanSpace.real_norm_sq_eq (posPart hk y)]
    rw [Finset.sum_apply]
  rw [hfun]
  rw [fderiv_sum]
  · rw [FunLike.coe_sum]
    rw [Finset.sum_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (by
      intro j hj
      have hcoord := fderiv_coord_sq (posIdx hk j) y w
      simpa [posPart, mul_assoc] using hcoord)
  · intro j hj
    exact ((coordClm (posIdx hk j)).differentiableAt.pow 2)

theorem fderiv_negPart_normSq {n k : ℕ} (hk : k ≤ n) (y w : MorseModel n) :
    fderiv ℝ (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) y w =
      2 * ∑ i : Fin k, (negPart hk y i) * (negPart hk w i) := by
  have hfun : (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) =
      ∑ i ∈ (Finset.univ : Finset (Fin k)),
        (fun y : MorseModel n => (negPart hk y i) ^ 2) := by
    funext y
    rw [EuclideanSpace.real_norm_sq_eq (negPart hk y)]
    rw [Finset.sum_apply]
  rw [hfun]
  rw [fderiv_sum]
  · rw [FunLike.coe_sum]
    rw [Finset.sum_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (by
      intro i hi
      have hcoord : fderiv ℝ (fun y : MorseModel n => (y (negIdx hk i)) ^ 2) y w =
          2 * (y (negIdx hk i)) * (w (negIdx hk i)) := fderiv_coord_sq (negIdx hk i) y w
      simpa [negPart, mul_assoc] using hcoord)
  · intro i hi
    exact ((coordClm (negIdx hk i)).differentiableAt.pow 2)

theorem fderiv_posPart_normSq_self {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) :
    fderiv ℝ (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) y
      (recombine hk (0 : EuclideanSpace ℝ (Fin k)) (posPart hk y)) = 2 * ‖posPart hk y‖ ^ 2 := by
  rw [fderiv_posPart_normSq]
  have hw : posPart hk (recombine hk (0 : EuclideanSpace ℝ (Fin k)) (posPart hk y)) =
      posPart hk y :=
    posPart_recombine hk (0 : EuclideanSpace ℝ (Fin k)) (posPart hk y)
  rw [hw]
  have hsum : ∑ j : Fin (n - k), (posPart hk y j) * (posPart hk y j) =
      ‖posPart hk y‖ ^ 2 := by
    have hn := EuclideanSpace.real_norm_sq_eq (posPart hk y)
    rw [hn]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hsum]

theorem fderiv_negPart_normSq_zero_direction {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) :
    fderiv ℝ (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) y
      (recombine hk (0 : EuclideanSpace ℝ (Fin k)) (posPart hk y)) = 0 := by
  rw [fderiv_negPart_normSq]
  have hw : negPart hk (recombine hk (0 : EuclideanSpace ℝ (Fin k)) (posPart hk y)) =
      (0 : EuclideanSpace ℝ (Fin k)) :=
    DifferentialGeometry.Topology.Morse.CellAttachment.negPart_recombine hk (0 : EuclideanSpace ℝ (Fin k)) (posPart hk y)
  rw [hw]
  simp

theorem contDiff_negPart_normSq {n k : ℕ} (hk : k ≤ n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) := by
  rw [show (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) =
      fun y : MorseModel n => ∑ i : Fin k, (negPart hk y i) ^ 2 by
    funext y
    exact EuclideanSpace.real_norm_sq_eq (negPart hk y)]
  unfold negPart
  fun_prop

theorem contDiff_posPart_normSq {n k : ℕ} (hk : k ≤ n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) := by
  rw [show (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) =
      fun y : MorseModel n => ∑ j : Fin (n - k), (posPart hk y j) ^ 2 by
    funext y
    exact EuclideanSpace.real_norm_sq_eq (posPart hk y)]
  unfold posPart
  fun_prop

theorem fderiv_negPart_normSq_self {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) :
    fderiv ℝ (fun y : MorseModel n => ‖negPart hk y‖ ^ 2) y
      (recombine hk (negPart hk y) (0 : EuclideanSpace ℝ (Fin (n - k)))) =
      2 * ‖negPart hk y‖ ^ 2 := by
  rw [fderiv_negPart_normSq]
  have hw : negPart hk (recombine hk (negPart hk y) (0 : EuclideanSpace ℝ (Fin (n - k)))) =
      negPart hk y :=
    DifferentialGeometry.Topology.Morse.CellAttachment.negPart_recombine hk (negPart hk y) (0 : EuclideanSpace ℝ (Fin (n - k)))
  rw [hw]
  have hsum : ∑ i : Fin k, (negPart hk y i) * (negPart hk y i) =
      ‖negPart hk y‖ ^ 2 := by
    have hn := EuclideanSpace.real_norm_sq_eq (negPart hk y)
    rw [hn]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hsum]

theorem fderiv_posPart_normSq_zero_direction {n k : ℕ} (hk : k ≤ n) (y : MorseModel n) :
    fderiv ℝ (fun y : MorseModel n => ‖posPart hk y‖ ^ 2) y
      (recombine hk (negPart hk y) (0 : EuclideanSpace ℝ (Fin (n - k)))) = 0 := by
  rw [fderiv_posPart_normSq]
  have hw : posPart hk (recombine hk (negPart hk y) (0 : EuclideanSpace ℝ (Fin (n - k)))) =
      (0 : EuclideanSpace ℝ (Fin (n - k))) :=
    posPart_recombine hk (negPart hk y) (0 : EuclideanSpace ℝ (Fin (n - k)))
  rw [hw]
  simp

theorem exists_reindexEquiv {n k : ℕ} (hk : k ≤ n) (w : Fin n → ℝ)
    (hw : ∀ i, w i = -1 ∨ w i = 1) (hcard : {i : Fin n | w i < 0}.ncard = k) :
    ∃ σe : Fin n ≃ Fin n,
      (∀ i : Fin k, w (σe (negIdx hk i)) = -1) ∧
      (∀ j : Fin (n - k), w (σe (posIdx hk j)) = 1) := by
  let negs : Finset (Fin n) := Finset.univ.filter (fun i => w i = -1)
  let poss : Finset (Fin n) := Finset.univ.filter (fun i => w i = 1)
  have hneg_card : negs.card = k := by
    have hset : {i : Fin n | w i < 0} = {i : Fin n | w i = -1} := by
      ext i
      constructor
      · intro hi
        rcases hw i with h | h
        · exact h
        · exfalso
          norm_num [h] at hi
      · intro hi
        change w i < 0
        rw [hi]
        norm_num
    have hcard' : ({i : Fin n | w i = -1} : Set (Fin n)).ncard = k := by
      simpa [hset] using hcard
    have hto : ({i : Fin n | w i = -1} : Set (Fin n)).toFinset = negs := by
      ext i
      simp [negs]
    have hncard := Set.ncard_eq_toFinset_card ({i : Fin n | w i = -1} : Set (Fin n)) (Set.toFinite _)
    have hto' : (Set.toFinite ({i : Fin n | w i = -1} : Set (Fin n))).toFinset = negs := by
      ext i
      simp [negs]
    rw [← hto']
    exact hncard.symm.trans hcard'
  have hdisj : Disjoint negs poss := by
    rw [Finset.disjoint_left]
    intro i hi hp
    have h1 : w i = -1 := (Finset.mem_filter.mp hi).2
    have h2 : w i = 1 := (Finset.mem_filter.mp hp).2
    linarith
  have hpos_card : poss.card = n - k := by
    have hunion : negs ∪ poss = Finset.univ := by
      ext i
      rcases hw i with h | h
      · simp [negs, poss, h]
      · simp [negs, poss, h]
    have hcard' : negs.card + poss.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  let e0 : Sum (Fin k) (Fin (n - k)) ≃ Fin n :=
    { toFun := Sum.elim (negIdx hk) (posIdx hk)
      invFun := fun z => if h : z.val < k then Sum.inl ⟨z.val, h⟩ else Sum.inr ⟨z.val - k, by
        have hkle : k ≤ z.val := le_of_not_gt h
        have hz : z.val < n := z.isLt
        omega⟩
      left_inv := by
        intro s
        cases s with
        | inl i => simp [negIdx]
        | inr j => simp [posIdx]
      right_inv := by
        intro z
        by_cases h : z.val < k
        · simp [h, negIdx]
        · apply Fin.ext
          simp [h, posIdx]
          omega }
  let e1 : Sum (Fin k) (Fin (n - k)) ≃ Fin n :=
    { toFun := Sum.elim (fun i : Fin k => ((negs.orderIsoOfFin hneg_card) i : Fin n))
        (fun j : Fin (n - k) => ((poss.orderIsoOfFin hpos_card) j : Fin n))
      invFun := fun z => if h : z ∈ negs then
          Sum.inl ((negs.orderIsoOfFin hneg_card).symm ⟨z, h⟩)
        else
          Sum.inr ((poss.orderIsoOfFin hpos_card).symm ⟨z, by
            have hne : w z ≠ -1 := by
              intro hz
              exact h (by simp [negs, hz])
            rcases hw z with hwz | hwz
            · exact (hne hwz).elim
            · simp [poss, hwz]⟩)
      left_inv := by
        intro s
        cases s with
        | inl i =>
            have hmem : ((negs.orderIsoOfFin hneg_card) i : Fin n) ∈ negs :=
              ((negs.orderIsoOfFin hneg_card) i).2
            have hmem' : negs.orderEmbOfFin hneg_card i ∈ negs := by
              rw [← Finset.coe_orderIsoOfFin_apply]
              exact hmem
            dsimp
            rw [dite_eq_left hmem']
            apply congrArg Sum.inl
            exact (negs.orderIsoOfFin hneg_card).symm_apply_apply i
        | inr j =>
            have hmem : ((poss.orderIsoOfFin hpos_card) j : Fin n) ∈ poss :=
              ((poss.orderIsoOfFin hpos_card) j).2
            have hnot : ((poss.orderIsoOfFin hpos_card) j : Fin n) ∉ negs := by
              exact (Finset.disjoint_left.mp (Disjoint.symm hdisj)) hmem
            have hnot' : poss.orderEmbOfFin hpos_card j ∉ negs := by
              rw [← Finset.coe_orderIsoOfFin_apply]
              exact hnot
            dsimp
            rw [dite_eq_right hnot']
            apply congrArg Sum.inr
            calc
              (poss.orderIsoOfFin hpos_card).symm ⟨poss.orderEmbOfFin hpos_card j, _⟩ =
                  (poss.orderIsoOfFin hpos_card).symm ((poss.orderIsoOfFin hpos_card) j) := by
                    apply congrArg (poss.orderIsoOfFin hpos_card).symm
                    apply Subtype.ext
                    rfl
              _ = j := (poss.orderIsoOfFin hpos_card).symm_apply_apply j
      right_inv := by
        intro z
        by_cases h : z ∈ negs
        · dsimp
          rw [dite_eq_left h]
          exact congrArg (fun w : negs => (w : Fin n))
            ((negs.orderIsoOfFin hneg_card).apply_symm_apply ⟨z, h⟩)
        · have hposs' : z ∈ poss := by
            have hne : w z ≠ -1 := by
              intro hz
              exact h (by simp [negs, hz])
            rcases hw z with hwz | hwz
            · exact (hne hwz).elim
            · simp [poss, hwz]
          dsimp
          rw [dite_eq_right h]
          exact congrArg (fun w : poss => (w : Fin n))
            ((poss.orderIsoOfFin hpos_card).apply_symm_apply ⟨z, hposs'⟩) }
  refine ⟨e0.symm.trans e1, ?_, ?_⟩
  · intro i
    have hz : e0.symm (negIdx hk i) = Sum.inl i := by
      dsimp [e0]
      simp [negIdx]
    change w (e1 (e0.symm (negIdx hk i))) = -1
    rw [hz]
    change w ((negs.orderIsoOfFin hneg_card) i : Fin n) = -1
    exact (Finset.mem_filter.mp ((negs.orderIsoOfFin hneg_card) i).2).2
  · intro j
    have hz : e0.symm (posIdx hk j) = Sum.inr j := by
      dsimp [e0]
      simp [posIdx]
    change w (e1 (e0.symm (posIdx hk j))) = 1
    rw [hz]
    change w ((poss.orderIsoOfFin hpos_card) j : Fin n) = 1
    exact (Finset.mem_filter.mp ((poss.orderIsoOfFin hpos_card) j).2).2

theorem w_sum_reindexed {n k : ℕ} (hk : k ≤ n) (w : Fin n → ℝ)
    (σe : Fin n ≃ Fin n) (hwneg : ∀ i : Fin k, w (σe (negIdx hk i)) = -1)
    (hwpos : ∀ j : Fin (n - k), w (σe (posIdx hk j)) = 1) (y : MorseModel n) :
    (∑ i : Fin n, w i * (y (σe.symm i)) ^ 2) =
      (∑ i : Fin k, - (y (negIdx hk i)) ^ 2) + (∑ j : Fin (n - k), (y (posIdx hk j)) ^ 2) := by
  calc
    (∑ i : Fin n, w i * (y (σe.symm i)) ^ 2)
        = ∑ j : Fin n, w (σe j) * (y j) ^ 2 := by
          symm
          exact Fintype.sum_equiv σe
            (fun j : Fin n => w (σe j) * (y j) ^ 2)
            (fun i : Fin n => w i * (y (σe.symm i)) ^ 2)
            (by intro j; simp)
    _ = (∑ i : Fin k, - (y (negIdx hk i)) ^ 2) + (∑ j : Fin (n - k), (y (posIdx hk j)) ^ 2) := by
      rw [EuclideanSplit.sum_split_fin hk (fun j : Fin n => w (σe j) * (y j) ^ 2)]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        rw [show w (σe (EuclideanSplit.negIdx hk i)) = -1 from hwneg i]
        rw [show negIdx hk i = EuclideanSplit.negIdx hk i from rfl]
        ring
      · apply Finset.sum_congr rfl
        intro j hj
        rw [show w (σe (EuclideanSplit.posIdx hk j)) = 1 from hwpos j]
        rw [show posIdx hk j = EuclideanSplit.posIdx hk j from rfl]
        simp

@[expose] def addHomeo (n : ℕ) (a : MorseModel n) : MorseModel n ≃ₜ MorseModel n where
  toFun := fun z => a + z
  invFun := fun z => z - a
  left_inv := by intro z; simp
  right_inv := by intro z; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[expose] def reindexHomeo {n : ℕ} (σe : Fin n ≃ Fin n) : MorseModel n ≃ₜ MorseModel n where
  toFun := fun y => y ∘ σe.symm
  invFun := fun y => y ∘ σe
  left_inv := by
    intro y
    funext i
    simp
  right_inv := by
    intro y
    funext i
    simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end CellAttachment

end
end DifferentialGeometry.Topology.Morse
