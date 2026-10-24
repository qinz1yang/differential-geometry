import DifferentialGeometry.Analysis.Heat.MultiNormHeat
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Curvature.NormHeatEquation
import DifferentialGeometry.Geometry.Connection.Laplacian.HeatCommutator
import DifferentialGeometry.Analysis.Parabolic.HigherCurvatureContraction

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open scoped BigOperators

variable {Idx : Type*}

theorem curvatureSlotContraction_eq_curvatureSlotActionContraction
    [Fintype Idx] {q : ℕ}
    (R : Idx → Idx → Idx → Idx → Real)
    (DA : Idx → (Fin q → Idx) → Real)
    (P Z : SlotArray Idx)
    (hP : ∀ σ : ℕ → Idx, P σ = R (σ 0) (σ 1) (σ 2) (σ 3))
    (hZ : ∀ σ : ℕ → Idx, Z σ = DA (σ 0) (fun t : Fin q => σ ((t : ℕ) + 1)))
    (s : ℕ → Idx) :
    curvatureSlotContraction q P Z s =
      curvatureSlotActionContraction R DA (s 0) (fun t : Fin q => s ((t : ℕ) + 1)) := by
  classical
  unfold curvatureSlotContraction curvatureSlotActionContraction
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hP, hZ]
  have hslots :
      (fun t : Fin q =>
          consSlot e (Function.update (tailSlot s) (r : ℕ) d) ((t : ℕ) + 1)) =
        Function.update (fun t : Fin q => s ((t : ℕ) + 1)) r d := by
    funext t
    by_cases htr : t = r
    · subst htr
      simp
    · have hval : (t : ℕ) ≠ (r : ℕ) := fun h => htr (Fin.ext h)
      simp [htr, hval]
  rw [hslots]
  rfl

def curvatureSquarePair [Fintype Idx]
    (P S : SlotArray Idx) (a b c d : Idx) : Real :=
  (1 / 2 : Real) * ∑ e : Idx, ∑ f : Idx,
    (P (slotIndexArray a e b f) * S (slotIndexArray c e d f) +
      S (slotIndexArray a e b f) * P (slotIndexArray c e d f))

def curvatureReactionPair [Fintype Idx] : ContractionMap Idx :=
  fun P S s =>
    2 * (curvatureSquarePair P S (s 0) (s 1) (s 2) (s 3) -
        curvatureSquarePair P S (s 0) (s 1) (s 3) (s 2) +
        curvatureSquarePair P S (s 0) (s 2) (s 1) (s 3) -
        curvatureSquarePair P S (s 0) (s 3) (s 1) (s 2))

theorem curvatureSquarePair_self_eq_bTensorDown [Fintype Idx]
    (R : Idx → Idx → Idx → Idx → Real) (P : SlotArray Idx)
    (hP : ∀ σ : ℕ → Idx, P σ = R (σ 0) (σ 1) (σ 2) (σ 3))
    (a b c d : Idx) :
    curvatureSquarePair P P a b c d = bTensorDown R a b c d := by
  unfold curvatureSquarePair bTensorDown
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hP, hP]
  simp only [slotIndexArray]
  ring

theorem curvatureReactionPair_self_eq [Fintype Idx]
    (R : Idx → Idx → Idx → Idx → Real) (P : SlotArray Idx)
    (hP : ∀ σ : ℕ → Idx, P σ = R (σ 0) (σ 1) (σ 2) (σ 3))
    (s : ℕ → Idx) :
    curvatureReactionPair P P s =
      2 * (bTensorDown R (s 0) (s 1) (s 2) (s 3) -
          bTensorDown R (s 0) (s 1) (s 3) (s 2) +
          bTensorDown R (s 0) (s 2) (s 1) (s 3) -
          bTensorDown R (s 0) (s 3) (s 1) (s 2)) := by
  unfold curvatureReactionPair
  rw [curvatureSquarePair_self_eq_bTensorDown R P hP,
    curvatureSquarePair_self_eq_bTensorDown R P hP,
    curvatureSquarePair_self_eq_bTensorDown R P hP,
    curvatureSquarePair_self_eq_bTensorDown R P hP]

theorem der_sum_range (der : SlotArray Idx → SlotArray Idx → Prop)
    (hzero : der (fun _ => 0) (fun _ => 0))
    (hadd : ∀ X X' Y Y' : SlotArray Idx, der X X' → der Y Y' →
      der (fun s => X s + Y s) (fun s => X' s + Y' s))
    (f g : ℕ → SlotArray Idx) (h : ∀ i : ℕ, der (f i) (g i)) (n : ℕ) :
    der (fun s => ∑ i ∈ Finset.range n, f i s)
      (fun s => ∑ i ∈ Finset.range n, g i s) := by
  induction n with
  | zero => simpa using hzero
  | succ n ih =>
      have hf : (fun s => ∑ i ∈ Finset.range (n + 1), f i s) =
          (fun s : ℕ → Idx => (∑ i ∈ Finset.range n, f i s) + f n s) := by
        funext s
        exact Finset.sum_range_succ (fun i => f i s) n
      have hg : (fun s => ∑ i ∈ Finset.range (n + 1), g i s) =
          (fun s : ℕ → Idx => (∑ i ∈ Finset.range n, g i s) + g n s) := by
        funext s
        exact Finset.sum_range_succ (fun i => g i s) n
      rw [hf, hg]
      exact hadd _ _ _ _ ih (h n)

theorem uhlenbeck_higher_curvature_evolution_of_commutator [Fintype Idx]
    (Q : ContractionMap Idx) (A LA DLA : ℕ → SlotArray Idx)
    (der : SlotArray Idx → SlotArray Idx → Prop)
    (hzero : der (fun _ => 0) (fun _ => 0))
    (hadd : ∀ X X' Y Y' : SlotArray Idx, der X X' → der Y Y' →
      der (fun s => X s + Y s) (fun s => X' s + Y' s))
    (huniq : ∀ X Y Z : SlotArray Idx, der X Y → der X Z → Y = Z)
    (hleibniz : ∀ (i j : ℕ) (X X' Y Y' : SlotArray Idx), der X X' → der Y Y' →
      der (recursiveCurvatureContraction Q i j X Y)
        (fun s =>
          firstSlotDerivativeLift (recursiveCurvatureContraction Q i j) X' Y s +
            secondSlotDerivativeLift (recursiveCurvatureContraction Q i j) X Y' s))
    (hderA : ∀ i : ℕ, der (A i) (A (i + 1)))
    (hderLA : ∀ i : ℕ, der (LA i) (DLA i))
    (hbase : ∀ s : ℕ → Idx, LA 0 s = Q (A 0) (A 0) s)
    (hcomm : ∀ (i : ℕ) (s : ℕ → Idx),
      LA (i + 1) s = DLA i s + curvatureSlotContraction (4 + i) (A 0) (A (i + 1)) s)
    (k : ℕ) :
    LA k = fun s => ∑ i ∈ Finset.range (k + 1),
      recursiveCurvatureContraction Q i (k - i) (A i) (A (k - i)) s := by
  classical
  induction k with
  | zero =>
      funext s
      rw [hbase s]
      rw [Finset.sum_range_one]
      have h0 : (0 : ℕ) - 0 = 0 := by omega
      rw [h0, recursiveCurvatureContraction_zero_zero]
  | succ k ih =>
      have hder1 :
          der (fun s => ∑ i ∈ Finset.range (k + 1),
              recursiveCurvatureContraction Q i (k - i) (A i) (A (k - i)) s)
            (fun s => ∑ i ∈ Finset.range (k + 1),
              (firstSlotDerivativeLift (recursiveCurvatureContraction Q i (k - i))
                  (A (i + 1)) (A (k - i)) s +
                secondSlotDerivativeLift (recursiveCurvatureContraction Q i (k - i))
                  (A i) (A (k - i + 1)) s)) :=
        der_sum_range der hzero hadd
          (fun i => recursiveCurvatureContraction Q i (k - i) (A i) (A (k - i)))
          (fun i s =>
            firstSlotDerivativeLift (recursiveCurvatureContraction Q i (k - i))
                (A (i + 1)) (A (k - i)) s +
              secondSlotDerivativeLift (recursiveCurvatureContraction Q i (k - i))
                (A i) (A (k - i + 1)) s)
          (fun i => hleibniz i (k - i) (A i) (A (i + 1)) (A (k - i)) (A (k - i + 1))
            (hderA i) (hderA (k - i))) (k + 1)
      have hderLAk := hderLA k
      rw [ih] at hderLAk
      have hDLA := huniq _ _ _ hderLAk hder1
      funext s
      rw [hcomm k s, congrFun hDLA s]
      exact (sum_recursiveCurvatureContraction_succ Q A k s).symm

theorem uhlenbeck_heat_covariantDerivative_commutator_slotArray
    [Fintype Idx] [DecidableEq Idx] {q : ℕ}
    (R : Idx → Idx → Idx → Idx → Real)
    (nablaR : Idx → Idx → Idx → Idx → Idx → Real)
    (Ric : Idx → Idx → Real)
    (nablaRic : Idx → Idx → Idx → Real)
    (A : (Fin q → Idx) → Real)
    (DA : Idx → (Fin q → Idx) → Real)
    (nablaDtA : Idx → (Fin q → Idx) → Real)
    (D3A : Idx → Idx → Idx → (Fin q → Idx) → Real)
    (P Z : SlotArray Idx)
    (hP : ∀ σ : ℕ → Idx, P σ = R (σ 0) (σ 1) (σ 2) (σ 3))
    (hZ : ∀ σ : ℕ → Idx, Z σ = DA (σ 0) (fun t : Fin q => σ ((t : ℕ) + 1)))
    (hdiff : differentiatedTensorRicciIdentityComponents R nablaR A DA D3A)
    (hgrad : tensorGradientRicciIdentityComponents R DA D3A)
    (hcontract : contractedCurvatureDerivativeComponents nablaR nablaRic)
    (hskewFirst : ∀ a e c d, R a e c d = -R e a c d)
    (hskewLast : ∀ a e c d, R a e c d = -R a e d c)
    (htrace : curvatureRicciTraceComponents R Ric)
    (s : ℕ → Idx) :
    (uhlenbeckTimeDerivativeOfCovariantDerivative Ric nablaRic A DA nablaDtA
          (s 0) (fun t : Fin q => s ((t : ℕ) + 1)) -
        roughLaplacianCovariantDerivativeComponents D3A
          (s 0) (fun t : Fin q => s ((t : ℕ) + 1))) -
      (uhlenbeckCovariantDerivativeOfTimeDerivative Ric nablaRic A DA nablaDtA
          (s 0) (fun t : Fin q => s ((t : ℕ) + 1)) -
        covariantDerivativeRoughLaplacianComponents D3A
          (s 0) (fun t : Fin q => s ((t : ℕ) + 1))) =
      curvatureSlotContraction q P Z s := by
  rw [uhlenbeck_heat_covariantDerivative_commutator R nablaR Ric nablaRic A DA nablaDtA D3A
    hdiff hgrad hcontract hskewFirst hskewLast htrace (s 0)
    (fun t : Fin q => s ((t : ℕ) + 1))]
  exact (curvatureSlotContraction_eq_curvatureSlotActionContraction R DA P Z hP hZ s).symm

theorem components_eq_sum_recursiveCurvatureContraction [Fintype Idx]
    (Q : ContractionMap Idx) (A : ℕ → SlotArray Idx) (k : ℕ)
    (L : (Fin (4 + k) → Idx) → Real)
    (hL : slotArrayOfComponents L =
      fun s => ∑ i ∈ Finset.range (k + 1),
        recursiveCurvatureContraction Q i (k - i) (A i) (A (k - i)) s)
    (m : Fin (4 + k) → Idx) :
    L m = ∑ i ∈ Finset.range (k + 1),
      recursiveCurvatureContraction Q i (k - i) (A i) (A (k - i)) (componentSlotSeq m) := by
  rw [← slotArrayOfComponents_componentSlotSeq L m, hL]

theorem abs_curvatureSquarePair_le [Fintype Idx]
    (X Y : SlotArray Idx) (p r : Real)
    (hX : ∀ s : ℕ → Idx, |X s| ≤ p) (hY : ∀ s : ℕ → Idx, |Y s| ≤ r)
    (a b c d : Idx) :
    |curvatureSquarePair X Y a b c d| ≤ (Fintype.card Idx : Real) ^ 2 * (p * r) := by
  classical
  have hp : (0 : Real) ≤ p := le_trans (abs_nonneg _) (hX (fun _ => a))
  have hr : (0 : Real) ≤ r := le_trans (abs_nonneg _) (hY (fun _ => a))
  have hterm : ∀ e : Idx,
      |∑ f : Idx,
          (X (slotIndexArray a e b f) * Y (slotIndexArray c e d f) +
            Y (slotIndexArray a e b f) * X (slotIndexArray c e d f))| ≤
        (Fintype.card Idx : Real) * (2 * (p * r)) := by
    intro e
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum (g := fun _ : Idx => 2 * (p * r)) fun f _ => ?_) ?_
    · refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_mul]
      have h1 : |X (slotIndexArray a e b f)| * |Y (slotIndexArray c e d f)| ≤ p * r :=
        mul_le_mul (hX _) (hY _) (abs_nonneg _) hp
      have h2 : |Y (slotIndexArray a e b f)| * |X (slotIndexArray c e d f)| ≤ r * p :=
        mul_le_mul (hY _) (hX _) (abs_nonneg _) hr
      calc
        |X (slotIndexArray a e b f)| * |Y (slotIndexArray c e d f)| +
            |Y (slotIndexArray a e b f)| * |X (slotIndexArray c e d f)|
            ≤ p * r + r * p := add_le_add h1 h2
        _ = 2 * (p * r) := by ring
    · exact le_of_eq (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  unfold curvatureSquarePair
  set S : Real := ∑ e : Idx, ∑ f : Idx,
      (X (slotIndexArray a e b f) * Y (slotIndexArray c e d f) +
        Y (slotIndexArray a e b f) * X (slotIndexArray c e d f)) with hS
  have hsum : |S| ≤
      (Fintype.card Idx : Real) * ((Fintype.card Idx : Real) * (2 * (p * r))) := by
    rw [hS]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum
      (g := fun _ : Idx => (Fintype.card Idx : Real) * (2 * (p * r))) fun e _ => hterm e) ?_
    exact le_of_eq (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  rw [abs_mul]
  have habs : |(1 / 2 : Real)| = 1 / 2 := by norm_num
  rw [habs]
  calc
    (1 / 2 : Real) * |S| ≤
        (1 / 2 : Real) *
          ((Fintype.card Idx : Real) * ((Fintype.card Idx : Real) * (2 * (p * r)))) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = (Fintype.card Idx : Real) ^ 2 * (p * r) := by ring

theorem contractionBoundedBy_curvatureReactionPair [Fintype Idx] :
    contractionBoundedBy (Idx := Idx) curvatureReactionPair
      (8 * (Fintype.card Idx : Real) ^ 2) := by
  intro X Y p r hX hY s
  unfold curvatureReactionPair
  have h1 := abs_curvatureSquarePair_le X Y p r hX hY (s 0) (s 1) (s 2) (s 3)
  have h2 := abs_curvatureSquarePair_le X Y p r hX hY (s 0) (s 1) (s 3) (s 2)
  have h3 := abs_curvatureSquarePair_le X Y p r hX hY (s 0) (s 2) (s 1) (s 3)
  have h4 := abs_curvatureSquarePair_le X Y p r hX hY (s 0) (s 3) (s 1) (s 2)
  have hb1 := abs_le.mp h1
  have hb2 := abs_le.mp h2
  have hb3 := abs_le.mp h3
  have hb4 := abs_le.mp h4
  rw [abs_le]
  have hC : (8 * (Fintype.card Idx : Real) ^ 2) * (p * r) =
      8 * ((Fintype.card Idx : Real) ^ 2 * (p * r)) := by ring
  rw [hC]
  constructor
  · linarith only [hb1.1, hb2.2, hb3.1, hb4.2]
  · linarith only [hb1.2, hb2.1, hb3.2, hb4.1]

theorem abs_sum_recursiveCurvatureContraction_le [Fintype Idx]
    (Q : ContractionMap Idx) (κ : Real)
    (hQ : contractionBoundedBy Q (8 * κ))
    (hC : ∀ q : ℕ,
      contractionBoundedBy (Idx := Idx) (curvatureSlotContraction q) (2 * (q : Real) * κ))
    (A : ℕ → SlotArray Idx) (b : ℕ → Real)
    (hA : ∀ (i : ℕ) (s : ℕ → Idx), |A i s| ≤ b i) (k : ℕ) (s : ℕ → Idx) :
    |∑ i ∈ Finset.range (k + 1),
        recursiveCurvatureContraction Q i (k - i) (A i) (A (k - i)) s| ≤
      ∑ i ∈ Finset.range (k + 1),
        contractionBoundConstant κ i (k - i) * (b i * b (k - i)) :=
  DifferentialGeometry.Analysis.Parabolic.abs_sum_recursiveContraction_le Q κ hQ hC A b hA k s

theorem sum_contractionBoundConstant_succ (κ : Real) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1 + 1), contractionBoundConstant κ i (k + 1 - i)) =
      2 * (∑ i ∈ Finset.range (k + 1), contractionBoundConstant κ i (k - i)) +
        2 * ((4 + k : ℕ) : Real) * κ :=
  DifferentialGeometry.Analysis.Parabolic.sum_recursiveContractionBound_succ κ k

theorem sum_contractionBoundConstant_eq (κ : Real) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), contractionBoundConstant κ i (k - i)) =
      (18 * 2 ^ k - 2 * (k : Real) - 10) * κ :=
  DifferentialGeometry.Analysis.Parabolic.sum_recursiveContractionBound_eq κ k

theorem compPairMulti_sum [Fintype Idx] {r n : ℕ}
    (F : ℕ → (Fin r → Idx) → Real) (B : (Fin r → Idx) → Real) :
    compPairMulti (fun m => ∑ i ∈ Finset.range n, F i m) B =
      ∑ i ∈ Finset.range n, compPairMulti (F i) B := by
  unfold compPairMulti
  have hstep : ∀ m : Fin r → Idx,
      (∑ i ∈ Finset.range n, F i m) * B m = ∑ i ∈ Finset.range n, F i m * B m := by
    intro m
    exact Finset.sum_mul _ _ _
  simp_rw [hstep]
  exact Finset.sum_comm

theorem abs_compPairMulti_le [Fintype Idx] {r : ℕ}
    (F G : (Fin r → Idx) → Real) (u v : Real)
    (hF : ∀ m : Fin r → Idx, |F m| ≤ u) (hG : ∀ m : Fin r → Idx, |G m| ≤ v) :
    |compPairMulti F G| ≤ (Fintype.card Idx : Real) ^ r * (u * v) := by
  classical
  unfold compPairMulti
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ : Fin r → Idx => u * v) fun m _ => ?_) ?_
  · rw [abs_mul]
    have hu : (0 : Real) ≤ u := le_trans (abs_nonneg _) (hF m)
    exact mul_le_mul (hF m) (hG m) (abs_nonneg _) hu
  · refine le_of_eq ?_
    have hcard : (Fintype.card (Fin r → Idx) : Real) = (Fintype.card Idx : Real) ^ r := by
      rw [Fintype.card_pi]
      simp [Finset.prod_const, Finset.card_univ]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]

theorem multiReactionDown_eq_contraction_pair_sum
    [Fintype Idx] {M : Type*} {k : ℕ}
    (level levelDt levelLap : Real → M → (Fin (4 + k) → Idx) → Real)
    (Q : ContractionMap Idx) (A : ℕ → SlotArray Idx) (t : Real) (x : M)
    (hres : ∀ m : Fin (4 + k) → Idx,
      levelDt t x m - levelLap t x m =
        ∑ i ∈ Finset.range (k + 1),
          recursiveCurvatureContraction Q i (k - i) (A i) (A (k - i)) (componentSlotSeq m)) :
    multiReactionDown level levelDt levelLap t x =
      2 * ∑ i ∈ Finset.range (k + 1),
        compPairMulti
          (fun m : Fin (4 + k) → Idx =>
            recursiveCurvatureContraction Q i (k - i) (A i) (A (k - i)) (componentSlotSeq m))
          (level t x) := by
  rw [multiReactionDown_eq_of_residual level levelDt levelLap
    (fun _ _ m => ∑ i ∈ Finset.range (k + 1),
      recursiveCurvatureContraction Q i (k - i) (A i) (A (k - i)) (componentSlotSeq m)) t x hres,
    compPairMulti_sum]

theorem abs_multiReactionDown_le_contractionBoundConstant
    [Fintype Idx] {M : Type*} {k : ℕ}
    (level levelDt levelLap : Real → M → (Fin (4 + k) → Idx) → Real)
    (Q : ContractionMap Idx) (κ : Real)
    (hQ : contractionBoundedBy Q (8 * κ))
    (hC : ∀ q : ℕ,
      contractionBoundedBy (Idx := Idx) (curvatureSlotContraction q) (2 * (q : Real) * κ))
    (A : ℕ → SlotArray Idx) (b : ℕ → Real)
    (hA : ∀ (i : ℕ) (s : ℕ → Idx), |A i s| ≤ b i)
    (t : Real) (x : M)
    (hlevel : ∀ m : Fin (4 + k) → Idx, |level t x m| ≤ b k)
    (hres : ∀ m : Fin (4 + k) → Idx,
      levelDt t x m - levelLap t x m =
        ∑ i ∈ Finset.range (k + 1),
          recursiveCurvatureContraction Q i (k - i) (A i) (A (k - i)) (componentSlotSeq m)) :
    |multiReactionDown level levelDt levelLap t x| ≤
      2 * ((Fintype.card Idx : Real) ^ (4 + k) *
        ((∑ i ∈ Finset.range (k + 1),
            contractionBoundConstant κ i (k - i) * (b i * b (k - i))) * b k)) := by
  rw [multiReactionDown_eq_of_residual level levelDt levelLap
    (fun _ _ m => ∑ i ∈ Finset.range (k + 1),
      recursiveCurvatureContraction Q i (k - i) (A i) (A (k - i)) (componentSlotSeq m)) t x hres]
  have hbound : ∀ m : Fin (4 + k) → Idx,
      |∑ i ∈ Finset.range (k + 1),
          recursiveCurvatureContraction Q i (k - i) (A i) (A (k - i)) (componentSlotSeq m)| ≤
        ∑ i ∈ Finset.range (k + 1),
          contractionBoundConstant κ i (k - i) * (b i * b (k - i)) := fun m =>
    abs_sum_recursiveCurvatureContraction_le Q κ hQ hC A b hA k (componentSlotSeq m)
  rw [abs_mul]
  have habs2 : |(2 : Real)| = 2 := by norm_num
  rw [habs2]
  have hpair := abs_compPairMulti_le
    (fun m : Fin (4 + k) → Idx =>
      ∑ i ∈ Finset.range (k + 1),
        recursiveCurvatureContraction Q i (k - i) (A i) (A (k - i)) (componentSlotSeq m))
    (level t x)
    (∑ i ∈ Finset.range (k + 1),
      contractionBoundConstant κ i (k - i) * (b i * b (k - i)))
    (b k) hbound hlevel
  exact mul_le_mul_of_nonneg_left hpair (by norm_num)

end DifferentialGeometry.RicciFlow
