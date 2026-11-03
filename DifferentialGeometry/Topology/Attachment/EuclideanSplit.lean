module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

namespace DifferentialGeometry.Topology.EuclideanSplit

noncomputable section

open scoped NNReal

variable {n k : ℕ}

def negIdx (hk : k ≤ n) (i : Fin k) : Fin n :=
  Fin.castLE hk i

def posIdx (hk : k ≤ n) (j : Fin (n - k)) : Fin n :=
  ⟨k + j, by omega⟩

@[simp]
theorem negIdx_val (hk : k ≤ n) (i : Fin k) : (negIdx hk i).val = i.val := rfl

@[simp]
theorem posIdx_val (hk : k ≤ n) (j : Fin (n - k)) : (posIdx hk j).val = k + j.val := rfl

def negPart (hk : k ≤ n) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i : Fin k => y.ofLp (negIdx hk i))

def posPart (hk : k ≤ n) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n - k)) :=
  WithLp.toLp 2 (fun j : Fin (n - k) => y.ofLp (posIdx hk j))

def recombine (hk : k ≤ n) (a : EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin (n - k))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => if h : i.val < k then a.ofLp ⟨i.val, h⟩ else b.ofLp ⟨i.val - k, by
    have hkle : k ≤ i.val := le_of_not_gt h
    have hi : i.val < n := i.isLt
    omega⟩)

theorem recombine_negPart {n k : ℕ} (hk : k ≤ n) (a : EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin (n - k))) (i : Fin k) :
    recombine hk a b (negIdx hk i) = a i := by
  dsimp [recombine, negIdx]
  simp [i.isLt]

theorem recombine_posPart {n k : ℕ} (hk : k ≤ n) (a : EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin (n - k))) (j : Fin (n - k)) :
    recombine hk a b (posIdx hk j) = b j := by
  dsimp [recombine, posIdx]
  rw [dite_eq_right (by omega : ¬ k + (j : ℕ) < k)]
  apply congrArg b.ofLp
  apply Fin.ext
  simp

theorem negPart_recombine {n k : ℕ} (hk : k ≤ n) (a : EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin (n - k))) :
    negPart hk (recombine hk a b) = a := by
  apply WithLp.ofLp_injective
  funext i
  change recombine hk a b (negIdx hk i) = a.ofLp i
  rw [recombine_negPart]

theorem posPart_recombine {n k : ℕ} (hk : k ≤ n) (a : EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin (n - k))) :
    posPart hk (recombine hk a b) = b := by
  apply WithLp.ofLp_injective
  funext j
  change recombine hk a b (posIdx hk j) = b.ofLp j
  rw [recombine_posPart]

theorem recombine_decompose {n k : ℕ} (hk : k ≤ n) (y : EuclideanSpace ℝ (Fin n)) :
    recombine hk (negPart hk y) (posPart hk y) = y := by
  apply WithLp.ofLp_injective
  funext i
  by_cases h : i.val < k
  · have hi : i = negIdx hk ⟨i.val, h⟩ := Fin.ext rfl
    calc
      recombine hk (negPart hk y) (posPart hk y) i
          = recombine hk (negPart hk y) (posPart hk y) (negIdx hk ⟨i.val, h⟩) := by rw [← hi]
      _ = negPart hk y ⟨i.val, h⟩ := recombine_negPart hk (negPart hk y) (posPart hk y) ⟨i.val, h⟩
      _ = y.ofLp i := by
        change y.ofLp (negIdx hk ⟨i.val, h⟩) = y.ofLp i
        exact congrArg (fun z => y.ofLp z) hi.symm
  · have hi : i = posIdx hk ⟨i.val - k, by
        have hkle : k ≤ i.val := le_of_not_gt h
        have hi' : i.val < n := i.isLt
        omega⟩ := by
      apply Fin.ext
      have hkle : k ≤ i.val := le_of_not_gt h
      change ↑i = k + (↑i - k)
      rw [Nat.add_sub_of_le hkle]
    calc
      recombine hk (negPart hk y) (posPart hk y) i
          = recombine hk (negPart hk y) (posPart hk y) (posIdx hk ⟨i.val - k, _⟩) := by
            rw [← hi]
      _ = posPart hk y ⟨i.val - k, _⟩ :=
        recombine_posPart hk (negPart hk y) (posPart hk y) ⟨i.val - k, _⟩
      _ = y.ofLp i := by
        change y.ofLp (posIdx hk ⟨i.val - k, _⟩) = y.ofLp i
        exact congrArg (fun z => y.ofLp z) hi.symm

theorem sum_split_fin {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) =
      (∑ i : Fin k, f (negIdx hk i)) + (∑ j : Fin (n - k), f (posIdx hk j)) := by
  let e : Sum (Fin k) (Fin (n - k)) ≃ Fin n :=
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
  calc
    (∑ i : Fin n, f i) = ∑ s : Sum (Fin k) (Fin (n - k)), f (e s) := by
      symm
      exact Fintype.sum_equiv e (fun s : Sum (Fin k) (Fin (n - k)) => f (e s))
        (fun i : Fin n => f i) (by intro s; rfl)
    _ = (∑ i : Fin k, f (e (Sum.inl i))) + (∑ j : Fin (n - k), f (e (Sum.inr j))) := by
      rw [Fintype.sum_sum_type]
    _ = (∑ i : Fin k, f (negIdx hk i)) + (∑ j : Fin (n - k), f (posIdx hk j)) := by
      simp [e]

theorem norm_sq_eq_negPart_add_posPart {n k : ℕ} (hk : k ≤ n)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖y‖ ^ 2 = ‖negPart hk y‖ ^ 2 + ‖posPart hk y‖ ^ 2 := by
  have h1 : ‖y‖ ^ 2 = ∑ i : Fin n, (y.ofLp i) ^ 2 := EuclideanSpace.real_norm_sq_eq y
  have h2 : ‖negPart hk y‖ ^ 2 = ∑ i : Fin k, ((negPart hk y).ofLp i) ^ 2 :=
    EuclideanSpace.real_norm_sq_eq (negPart hk y)
  have h3 : ‖posPart hk y‖ ^ 2 = ∑ j : Fin (n - k), ((posPart hk y).ofLp j) ^ 2 :=
    EuclideanSpace.real_norm_sq_eq (posPart hk y)
  rw [h1, h2, h3, sum_split_fin hk (fun i : Fin n => (y.ofLp i) ^ 2)]
  have hk_eq : (∑ i : Fin k, (y.ofLp (negIdx hk i)) ^ 2) =
      ∑ i : Fin k, ((negPart hk y).ofLp i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rfl
  have hp_eq : (∑ j : Fin (n - k), (y.ofLp (posIdx hk j)) ^ 2) =
      ∑ j : Fin (n - k), ((posPart hk y).ofLp j) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j _
    rfl
  rw [hk_eq, hp_eq]

theorem norm_recombine_sq {n k : ℕ} (hk : k ≤ n) (a : EuclideanSpace ℝ (Fin k))
    (b : EuclideanSpace ℝ (Fin (n - k))) :
    ‖recombine hk a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [norm_sq_eq_negPart_add_posPart hk (recombine hk a b), negPart_recombine,
    posPart_recombine]

noncomputable def finSplit {n k : ℕ} (hk : k ≤ n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k))) where
  toFun := fun y => WithLp.toLp 2 (negPart hk y, posPart hk y)
  invFun := fun q => recombine hk q.ofLp.1 q.ofLp.2
  left_inv := fun y => by
    change recombine hk (WithLp.ofLp (WithLp.toLp 2 (negPart hk y, posPart hk y))).1
      (WithLp.ofLp (WithLp.toLp 2 (negPart hk y, posPart hk y))).2 = y
    exact recombine_decompose hk y
  right_inv := fun q => by
    have h : WithLp.toLp 2 (negPart hk (recombine hk q.ofLp.1 q.ofLp.2),
        posPart hk (recombine hk q.ofLp.1 q.ofLp.2)) = WithLp.toLp 2 q.ofLp := by
      rw [negPart_recombine, posPart_recombine]
    rwa [WithLp.toLp_ofLp] at h
  map_add' := fun y z => by
    apply WithLp.ofLp_injective
    simp only [WithLp.ofLp_add]
    exact Prod.ext rfl rfl
  map_smul' := fun c y => by
    apply WithLp.ofLp_injective
    simp only [WithLp.ofLp_smul]
    exact Prod.ext rfl rfl
  norm_map' := fun y => by
    have h2 : ‖WithLp.toLp 2 (negPart hk y, posPart hk y)‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
      exact (norm_sq_eq_negPart_add_posPart hk y).symm
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

@[simp]
theorem finSplit_apply {n k : ℕ} (hk : k ≤ n) (y : EuclideanSpace ℝ (Fin n)) :
    finSplit hk y = WithLp.toLp 2 (negPart hk y, posPart hk y) := rfl

@[simp]
theorem finSplit_symm_apply {n k : ℕ} (hk : k ≤ n)
    (q : WithLp 2 (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)))) :
    (finSplit hk).symm q = recombine hk q.ofLp.1 q.ofLp.2 := rfl

theorem finSplit_fst {n k : ℕ} (hk : k ≤ n) (y : EuclideanSpace ℝ (Fin n)) :
    (finSplit hk y).fst = negPart hk y := by
  rw [finSplit_apply, WithLp.toLp_fst]

theorem finSplit_snd {n k : ℕ} (hk : k ≤ n) (y : EuclideanSpace ℝ (Fin n)) :
    (finSplit hk y).snd = posPart hk y := by
  rw [finSplit_apply, WithLp.toLp_snd]

theorem recombine_injective {n k : ℕ} (hk : k ≤ n) :
    Function.Injective (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
      recombine hk q.1 q.2) := by
  intro p q h
  apply Prod.ext
  · have hneg := congrArg (negPart hk) h
    simpa only [negPart_recombine] using hneg
  · have hpos := congrArg (posPart hk) h
    simpa only [posPart_recombine] using hpos

protected theorem continuous_negPart {n k : ℕ} (hk : k ≤ n) :
    Continuous (fun y : EuclideanSpace ℝ (Fin n) => negPart hk y) := by
  have h : Continuous
      (fun y : EuclideanSpace ℝ (Fin n) => WithLp.ofLp (finSplit hk y)) :=
    (WithLp.prod_continuous_ofLp (2 : ENNReal) _ _).comp (finSplit hk).continuous
  have h' : Continuous
      (fun y : EuclideanSpace ℝ (Fin n) => (WithLp.ofLp (finSplit hk y)).1) :=
    continuous_fst.comp h
  simpa only [finSplit_apply] using h'

protected theorem continuous_posPart {n k : ℕ} (hk : k ≤ n) :
    Continuous (fun y : EuclideanSpace ℝ (Fin n) => posPart hk y) := by
  have h : Continuous
      (fun y : EuclideanSpace ℝ (Fin n) => WithLp.ofLp (finSplit hk y)) :=
    (WithLp.prod_continuous_ofLp (2 : ENNReal) _ _).comp (finSplit hk).continuous
  have h' : Continuous
      (fun y : EuclideanSpace ℝ (Fin n) => (WithLp.ofLp (finSplit hk y)).2) :=
    continuous_snd.comp h
  simpa only [finSplit_apply] using h'

theorem continuous_recombine {n k : ℕ} (hk : k ≤ n) :
    Continuous (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
      recombine hk q.1 q.2) := by
  have h : Continuous (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n - k)) =>
      (finSplit hk).symm (WithLp.toLp 2 q)) :=
    (finSplit hk).symm.continuous.comp (WithLp.prod_continuous_toLp (2 : ENNReal) _ _)
  simpa only [finSplit_symm_apply, WithLp.ofLp_toLp] using h

end

end DifferentialGeometry.Topology.EuclideanSplit
