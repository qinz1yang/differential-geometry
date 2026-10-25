import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section

open scoped BigOperators ENNReal RealInnerProductSpace InnerProductSpace
open Set Filter

namespace DifferentialGeometry
namespace Analysis

structure WeightedL2 {ι : Type*} (w : ι → ℝ) where
  coeff : ι → ℝ
  weighted_summable : Summable (fun i => w i * (coeff i) ^ 2)

namespace WeightedL2

variable {ι : Type*} {w v u : ι → ℝ}

@[ext] theorem ext {S T : WeightedL2 w} (h : S.coeff = T.coeff) : S = T := by
  cases S; cases T; cases h; rfl

instance instZero : Zero (WeightedL2 w) where
  zero := ⟨fun _ => 0, by simp⟩

@[simp] lemma zero_coeff :
    (0 : WeightedL2 w).coeff = (fun _ => 0) := rfl

instance instAdd [Fact (∀ i, 0 < w i)] : Add (WeightedL2 w) where
  add S T :=
    { coeff := fun i => S.coeff i + T.coeff i
      weighted_summable := by
        have hw : ∀ i, 0 < w i := Fact.out
        have hS := S.weighted_summable
        have hT := T.weighted_summable
        have h_dom : Summable
            (fun i => 2 * (w i * (S.coeff i) ^ 2) +
              2 * (w i * (T.coeff i) ^ 2)) :=
          (hS.mul_left 2).add (hT.mul_left 2)
        refine Summable.of_nonneg_of_le ?_ ?_ h_dom
        · intro i
          exact mul_nonneg (hw i).le (sq_nonneg _)
        · intro i
          have h_sq : (S.coeff i + T.coeff i) ^ 2 ≤
              2 * (S.coeff i) ^ 2 + 2 * (T.coeff i) ^ 2 := by
            nlinarith [sq_nonneg (S.coeff i - T.coeff i)]
          calc
            w i * (S.coeff i + T.coeff i) ^ 2
                ≤ w i * (2 * (S.coeff i) ^ 2 + 2 * (T.coeff i) ^ 2) :=
                  mul_le_mul_of_nonneg_left h_sq (hw i).le
            _ = 2 * (w i * (S.coeff i) ^ 2) +
                  2 * (w i * (T.coeff i) ^ 2) := by ring }

@[simp] lemma add_coeff [Fact (∀ i, 0 < w i)]
    (S T : WeightedL2 w) :
    (S + T).coeff = (fun i => S.coeff i + T.coeff i) := rfl

instance instNeg : Neg (WeightedL2 w) where
  neg S :=
    { coeff := fun i => -S.coeff i
      weighted_summable := by
        have hS := S.weighted_summable
        have h_eq :
            (fun i => w i * (-S.coeff i) ^ 2) =
            (fun i => w i * (S.coeff i) ^ 2) := by
          funext i; ring
        rwa [h_eq] }

@[simp] lemma neg_coeff (S : WeightedL2 w) :
    (-S).coeff = (fun i => -S.coeff i) := rfl

instance instSub [Fact (∀ i, 0 < w i)] : Sub (WeightedL2 w) where
  sub S T :=
    { coeff := fun i => S.coeff i - T.coeff i
      weighted_summable := by
        have hw : ∀ i, 0 < w i := Fact.out
        have hS := S.weighted_summable
        have hT := T.weighted_summable
        have h_dom : Summable
            (fun i => 2 * (w i * (S.coeff i) ^ 2) +
              2 * (w i * (T.coeff i) ^ 2)) :=
          (hS.mul_left 2).add (hT.mul_left 2)
        refine Summable.of_nonneg_of_le ?_ ?_ h_dom
        · intro i
          exact mul_nonneg (hw i).le (sq_nonneg _)
        · intro i
          have h_sq : (S.coeff i - T.coeff i) ^ 2 ≤
              2 * (S.coeff i) ^ 2 + 2 * (T.coeff i) ^ 2 := by
            nlinarith [sq_nonneg (S.coeff i + T.coeff i)]
          calc
            w i * (S.coeff i - T.coeff i) ^ 2
                ≤ w i * (2 * (S.coeff i) ^ 2 + 2 * (T.coeff i) ^ 2) :=
                  mul_le_mul_of_nonneg_left h_sq (hw i).le
            _ = 2 * (w i * (S.coeff i) ^ 2) +
                  2 * (w i * (T.coeff i) ^ 2) := by ring }

@[simp] lemma sub_coeff [Fact (∀ i, 0 < w i)]
    (S T : WeightedL2 w) :
    (S - T).coeff = (fun i => S.coeff i - T.coeff i) := rfl

instance instSMul : SMul ℝ (WeightedL2 w) where
  smul c S :=
    { coeff := fun i => c * S.coeff i
      weighted_summable := by
        have hS := S.weighted_summable
        have h_eq :
            (fun i => w i * (c * S.coeff i) ^ 2) =
            (fun i => c ^ 2 * (w i * (S.coeff i) ^ 2)) := by
          funext i; ring
        rw [h_eq]
        exact hS.mul_left _ }

@[simp] lemma smul_coeff (c : ℝ) (S : WeightedL2 w) :
    (c • S).coeff = (fun i => c * S.coeff i) := rfl

instance instAddCommGroup [Fact (∀ i, 0 < w i)] : AddCommGroup (WeightedL2 w) where
  add_assoc S T U := by ext i; simp [add_assoc]
  zero_add S := by ext i; simp
  add_zero S := by ext i; simp
  add_comm S T := by ext i; simp [add_comm]
  neg_add_cancel S := by ext i; simp
  sub_eq_add_neg S T := by ext i; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModule [Fact (∀ i, 0 < w i)] : Module ℝ (WeightedL2 w) where
  one_smul S := by ext i; simp
  mul_smul a b S := by ext i; simp [mul_assoc]
  smul_zero c := by ext i; simp
  smul_add c S T := by ext i; simp [mul_add]
  add_smul a b S := by ext i; simp [add_mul]
  zero_smul S := by ext i; simp

lemma weightedProd_summable [Fact (∀ i, 0 < w i)]
    (S T : WeightedL2 w) :
    Summable (fun i => w i * (S.coeff i * T.coeff i)) := by
  have hw : ∀ i, 0 < w i := Fact.out
  have hS := S.weighted_summable
  have hT := T.weighted_summable
  have h_dom : Summable
      (fun i => (1 / 2) * (w i * (S.coeff i) ^ 2) +
        (1 / 2) * (w i * (T.coeff i) ^ 2)) :=
    (hS.mul_left _).add (hT.mul_left _)
  refine Summable.of_norm_bounded h_dom ?_
  intro i
  have h_amgm :
      |w i * (S.coeff i * T.coeff i)| ≤
        (1 / 2) * (w i * (S.coeff i) ^ 2) +
          (1 / 2) * (w i * (T.coeff i) ^ 2) := by
    rw [abs_mul, abs_of_nonneg (hw i).le]
    have h_prod : |S.coeff i * T.coeff i| ≤
        (1 / 2) * (S.coeff i) ^ 2 + (1 / 2) * (T.coeff i) ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_nonneg (|S.coeff i| - |T.coeff i|),
        abs_nonneg (S.coeff i), abs_nonneg (T.coeff i),
        sq_abs (S.coeff i), sq_abs (T.coeff i)]
    calc
      w i * |S.coeff i * T.coeff i|
          ≤ w i * ((1 / 2) * (S.coeff i) ^ 2 + (1 / 2) * (T.coeff i) ^ 2) :=
            mul_le_mul_of_nonneg_left h_prod (hw i).le
      _ = (1 / 2) * (w i * (S.coeff i) ^ 2) +
            (1 / 2) * (w i * (T.coeff i) ^ 2) := by ring
  simpa using h_amgm

def innerFun [Fact (∀ i, 0 < w i)] (S T : WeightedL2 w) : ℝ :=
  ∑' i, w i * (S.coeff i * T.coeff i)

lemma innerFun_self [Fact (∀ i, 0 < w i)] (T : WeightedL2 w) :
    innerFun T T = ∑' i, w i * (T.coeff i) ^ 2 := by
  unfold innerFun
  refine tsum_congr (fun i => ?_)
  rw [sq]

@[reducible] def innerCore [Fact (∀ i, 0 < w i)] :
    InnerProductSpace.Core ℝ (WeightedL2 w) where
  inner S T := innerFun S T
  conj_inner_symm S T := by
    simp only [conj_trivial]
    unfold innerFun
    refine tsum_congr (fun i => ?_)
    ring
  re_inner_nonneg T := by
    simp only [RCLike.re_to_real]
    rw [show innerFun T T = ∑' i, w i * (T.coeff i) ^ 2 from innerFun_self T]
    have hw : ∀ i, 0 < w i := Fact.out
    exact tsum_nonneg (fun i => mul_nonneg (hw i).le (sq_nonneg _))
  add_left S T U := by
    change innerFun (S + T) U = innerFun S U + innerFun T U
    unfold innerFun
    rw [← Summable.tsum_add (weightedProd_summable S U)
      (weightedProd_summable T U)]
    refine tsum_congr (fun i => ?_)
    simp only [add_coeff]
    ring
  smul_left S T c := by
    simp only [conj_trivial]
    change innerFun (c • S) T = c * innerFun S T
    unfold innerFun
    rw [← tsum_mul_left]
    refine tsum_congr (fun i => ?_)
    simp only [smul_coeff]
    ring
  definite T hT := by
    rw [show innerFun T T = ∑' i, w i * (T.coeff i) ^ 2 from innerFun_self T] at hT
    have hw : ∀ i, 0 < w i := Fact.out
    have h_nonneg : ∀ i, 0 ≤ w i * (T.coeff i) ^ 2 :=
      fun i => mul_nonneg (hw i).le (sq_nonneg _)
    have h_zero : ∀ i, w i * (T.coeff i) ^ 2 = 0 := by
      intro i
      have h_le := Summable.le_tsum T.weighted_summable i
        (fun j _ => h_nonneg j)
      rw [hT] at h_le
      exact le_antisymm h_le (h_nonneg i)
    ext i
    have hwi : w i * (T.coeff i) ^ 2 = 0 := h_zero i
    have hw_ne : w i ≠ 0 := (hw i).ne'
    have h_sq : (T.coeff i) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hwi with h | h
      · exact absurd h hw_ne
      · exact h
    have : T.coeff i = 0 := by nlinarith [h_sq]
    simpa using this

instance instNormedAddCommGroup [Fact (∀ i, 0 < w i)] :
    NormedAddCommGroup (WeightedL2 w) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

instance instInnerProductSpace [Fact (∀ i, 0 < w i)] :
    InnerProductSpace ℝ (WeightedL2 w) :=
  InnerProductSpace.ofCore (innerCore).1

lemma inner_def [Fact (∀ i, 0 < w i)] (S T : WeightedL2 w) :
    (inner ℝ S T : ℝ) = ∑' i, w i * (S.coeff i * T.coeff i) := rfl

lemma inner_self_eq [Fact (∀ i, 0 < w i)] (T : WeightedL2 w) :
    (inner ℝ T T : ℝ) = ∑' i, w i * (T.coeff i) ^ 2 :=
  innerFun_self T

theorem norm_sq_eq_tsum [Fact (∀ i, 0 < w i)] (T : WeightedL2 w) :
    ‖T‖ ^ 2 = ∑' i, w i * (T.coeff i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_self_eq]

theorem norm_eq_sqrt_tsum [Fact (∀ i, 0 < w i)] (T : WeightedL2 w) :
    ‖T‖ = Real.sqrt (∑' i, w i * (T.coeff i) ^ 2) := by
  rw [← norm_sq_eq_tsum]
  exact (Real.sqrt_sq (norm_nonneg T)).symm

end WeightedL2
end Analysis
end DifferentialGeometry

end
