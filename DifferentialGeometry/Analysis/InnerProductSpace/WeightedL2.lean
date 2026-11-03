module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Inclusion.Core.Elab

@[expose] public section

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

noncomputable section

open scoped BigOperators ENNReal RealInnerProductSpace InnerProductSpace
open Set Filter

namespace DifferentialGeometry
namespace Analysis

namespace WeightedL2

variable {ι : Type*} {w v u : ι → ℝ}

lemma memℓp_sqrt_smul (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (S : WeightedL2 w) :
    Memℓp (fun i => Real.sqrt (w i) * S.coeff i) 2 := by
  apply memℓp_gen
  have h_eq :
      (fun i =>
        ‖Real.sqrt (w i) * S.coeff i‖ ^ (2 : ℝ≥0∞).toReal) =
      (fun i => w i * (S.coeff i) ^ 2) := by
    funext i
    have hpr :
        ‖Real.sqrt (w i) * S.coeff i‖ ^ (2 : ℝ≥0∞).toReal =
        ‖Real.sqrt (w i) * S.coeff i‖ ^ (2 : ℕ) := by
      rw [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hsq : Real.sqrt (w i) ^ 2 = w i :=
      Real.sq_sqrt (hw i).le
    rw [hpr, Real.norm_eq_abs, sq_abs, mul_pow, hsq]
  rw [h_eq]
  exact S.weighted_summable

def toLp (w : ι → ℝ) (hw : ∀ i, 0 < w i) (S : WeightedL2 w) :
    lp (fun _ : ι => ℝ) 2 :=
  ⟨fun i => Real.sqrt (w i) * S.coeff i, memℓp_sqrt_smul w hw S⟩

@[simp] lemma toLp_apply (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (S : WeightedL2 w) (i : ι) :
    (toLp w hw S : ι → ℝ) i = Real.sqrt (w i) * S.coeff i := rfl

lemma weighted_summable_of_fromLp (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (f : lp (fun _ : ι => ℝ) 2) :
    Summable (fun i => w i * ((Real.sqrt (w i))⁻¹ * (f : ι → ℝ) i) ^ 2) := by
  have hf : Summable (fun i => ((f : ι → ℝ) i) ^ 2) := by
    have hmem := lp.memℓp f
    have h := hmem.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hpr : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have h_eq :
        (fun i => ‖(f : ι → ℝ) i‖ ^ (2 : ℝ≥0∞).toReal) =
        (fun i => ((f : ι → ℝ) i) ^ 2) := by
      funext i
      rw [hpr, Real.norm_eq_abs, ← sq_abs]
      norm_num
    rwa [h_eq] at h
  have h_eq :
      (fun i => w i * ((Real.sqrt (w i))⁻¹ * (f : ι → ℝ) i) ^ 2) =
      (fun i => ((f : ι → ℝ) i) ^ 2) := by
    funext i
    have hw_pos : 0 < w i := hw i
    have hsq : Real.sqrt (w i) ^ 2 = w i := Real.sq_sqrt hw_pos.le
    rw [mul_pow, inv_pow, hsq]
    rw [← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul]
  rw [h_eq]
  exact hf

def fromLp (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (f : lp (fun _ : ι => ℝ) 2) : WeightedL2 w where
  coeff i := (Real.sqrt (w i))⁻¹ * (f : ι → ℝ) i
  weighted_summable := weighted_summable_of_fromLp w hw f

@[simp] lemma fromLp_coeff (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (f : lp (fun _ : ι => ℝ) 2) (i : ι) :
    (fromLp w hw f).coeff i = (Real.sqrt (w i))⁻¹ * (f : ι → ℝ) i := rfl

lemma fromLp_toLp (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (S : WeightedL2 w) : fromLp w hw (toLp w hw S) = S := by
  ext i
  simp only [fromLp_coeff, toLp_apply]
  have hsqrt_pos : 0 < Real.sqrt (w i) := Real.sqrt_pos.mpr (hw i)
  rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]

lemma toLp_fromLp (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (f : lp (fun _ : ι => ℝ) 2) : toLp w hw (fromLp w hw f) = f := by
  apply lp.ext
  funext i
  simp only [toLp_apply, fromLp_coeff]
  have hsqrt_pos : 0 < Real.sqrt (w i) := Real.sqrt_pos.mpr (hw i)
  rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]

def rescaleEquivLp (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    [Fact (∀ i, 0 < w i)] :
    WeightedL2 w ≃ₗᵢ[ℝ] lp (fun _ : ι => ℝ) 2 := by
  refine
    { toFun := toLp w hw
      invFun := fromLp w hw
      map_add' := ?_
      map_smul' := ?_
      left_inv := fromLp_toLp w hw
      right_inv := toLp_fromLp w hw
      norm_map' := ?_ }
  · intro S T
    apply lp.ext
    funext i
    simp only [toLp_apply, lp.coeFn_add, Pi.add_apply, add_coeff]
    ring
  · intro c T
    apply lp.ext
    funext i
    simp only [toLp_apply, lp.coeFn_smul, Pi.smul_apply, smul_coeff,
      smul_eq_mul, RingHom.id_apply]
    ring
  · intro T
    have hpr : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have h_lp_sq : ‖toLp w hw T‖ ^ 2 =
        ∑' i, w i * (T.coeff i) ^ 2 := by
      have h := lp.norm_rpow_eq_tsum
        (p := 2) (E := fun _ : ι => ℝ) (by norm_num) (toLp w hw T)
      rw [hpr] at h
      have h_lhs : ‖toLp w hw T‖ ^ (2 : ℝ) = ‖toLp w hw T‖ ^ 2 := by
        norm_cast
      rw [h_lhs] at h
      rw [h]
      refine tsum_congr (fun i => ?_)
      have hsq : Real.sqrt (w i) ^ 2 = w i := Real.sq_sqrt (hw i).le
      have hcast : ‖(toLp w hw T : ι → ℝ) i‖ ^ (2 : ℝ) =
          ‖(toLp w hw T : ι → ℝ) i‖ ^ (2 : ℕ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hcast, toLp_apply, Real.norm_eq_abs, sq_abs, mul_pow, hsq]
    have h_norm_sq : ‖T‖ ^ 2 =
        ∑' i, w i * (T.coeff i) ^ 2 := norm_sq_eq_tsum T
    have h_eq_sq : ‖toLp w hw T‖ ^ 2 = ‖T‖ ^ 2 := by
      rw [h_lp_sq, h_norm_sq]
    have h1 : 0 ≤ ‖toLp w hw T‖ := norm_nonneg _
    have h2 : 0 ≤ ‖T‖ := norm_nonneg T
    have hsqrt := congrArg Real.sqrt h_eq_sq
    rwa [Real.sqrt_sq h1, Real.sqrt_sq h2] at hsqrt

@[simp] lemma rescaleEquivLp_apply (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    [Fact (∀ i, 0 < w i)] (S : WeightedL2 w) (i : ι) :
    ((rescaleEquivLp w hw S : lp (fun _ : ι => ℝ) 2) : ι → ℝ) i =
      Real.sqrt (w i) * S.coeff i := rfl

noncomputable def equivLp (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    [Fact (∀ i, 0 < w i)] :
    WeightedL2 w ≃ₗᵢ[ℝ] lp (fun _ : ι => ℝ) 2 :=
  rescaleEquivLp w hw

@[simp] lemma equivLp_apply (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    [Fact (∀ i, 0 < w i)] (S : WeightedL2 w) :
    (equivLp w hw S : ι → ℝ) =
      fun i => Real.sqrt (w i) * S.coeff i := rfl

instance instCompleteSpace [Fact (∀ i, 0 < w i)] :
    CompleteSpace (WeightedL2 w) :=
  (rescaleEquivLp w Fact.out).toIsometryEquiv.completeSpace

lemma inclusion_weighted_summable (w v : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hwv : ∀ i, w i ≤ v i) (S : WeightedL2 v) :
    Summable (fun i => w i * (S.coeff i) ^ 2) := by
  refine Summable.of_nonneg_of_le
    (fun i => mul_nonneg (hw i).le (sq_nonneg _)) ?_ S.weighted_summable
  intro i
  exact mul_le_mul_of_nonneg_right (hwv i) (sq_nonneg _)

def inclusion (w v : ι → ℝ) (hw : ∀ i, 0 < w i) (_hv : ∀ i, 0 < v i)
    [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < v i)]
    (hwv : ∀ i, w i ≤ v i) : WeightedL2 v →L[ℝ] WeightedL2 w := by
  refine LinearMap.mkContinuous
    { toFun := fun S => ⟨S.coeff, inclusion_weighted_summable w v hw hwv S⟩
      map_add' := ?_
      map_smul' := ?_ } 1 ?_
  · intro S T
    ext i
    simp only [add_coeff]
  · intro c S
    ext i
    simp [smul_coeff]
  · intro S
    change ‖(⟨S.coeff, inclusion_weighted_summable w v hw hwv S⟩ : WeightedL2 w)‖
      ≤ 1 * ‖S‖
    rw [one_mul]
    have h_t_sq :
        ‖(⟨S.coeff, inclusion_weighted_summable w v hw hwv S⟩ : WeightedL2 w)‖ ^ 2 =
        ∑' i, w i * (S.coeff i) ^ 2 :=
      norm_sq_eq_tsum _
    have h_s_sq : ‖S‖ ^ 2 = ∑' i, v i * (S.coeff i) ^ 2 :=
      norm_sq_eq_tsum S
    have h_summ : Summable (fun i => w i * (S.coeff i) ^ 2) :=
      inclusion_weighted_summable w v hw hwv S
    have h_le_terms :
        ∀ i, w i * (S.coeff i) ^ 2 ≤ v i * (S.coeff i) ^ 2 :=
      fun i => mul_le_mul_of_nonneg_right (hwv i) (sq_nonneg _)
    have h_tsum_le :
        ∑' i, w i * (S.coeff i) ^ 2 ≤
          ∑' i, v i * (S.coeff i) ^ 2 :=
      Summable.tsum_le_tsum h_le_terms h_summ S.weighted_summable
    have h_sq_le :
        ‖(⟨S.coeff, inclusion_weighted_summable w v hw hwv S⟩ : WeightedL2 w)‖ ^ 2
          ≤ ‖S‖ ^ 2 := by
      rw [h_t_sq, h_s_sq]
      exact h_tsum_le
    have h1 : 0 ≤
        ‖(⟨S.coeff, inclusion_weighted_summable w v hw hwv S⟩ : WeightedL2 w)‖ :=
      norm_nonneg _
    have h2 : 0 ≤ ‖S‖ := norm_nonneg _
    exact (sq_le_sq₀ h1 h2).mp h_sq_le

@[simp] lemma inclusion_coeff (w v : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hv : ∀ i, 0 < v i) [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < v i)]
    (hwv : ∀ i, w i ≤ v i)
    (S : WeightedL2 v) :
    (inclusion w v hw hv hwv S).coeff = S.coeff := rfl

@[simp] lemma inclusion_coeff_apply (w v : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hv : ∀ i, 0 < v i) [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < v i)]
    (hwv : ∀ i, w i ≤ v i)
    (S : WeightedL2 v) (i : ι) :
    (inclusion w v hw hv hwv S).coeff i = S.coeff i := rfl

theorem norm_inclusion_apply_le (w v : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hv : ∀ i, 0 < v i) [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < v i)]
    (hwv : ∀ i, w i ≤ v i)
    (S : WeightedL2 v) :
    ‖inclusion w v hw hv hwv S‖ ≤ ‖S‖ := by
  change ‖(⟨S.coeff, inclusion_weighted_summable w v hw hwv S⟩ : WeightedL2 w)‖
    ≤ ‖S‖
  have h_t_sq :
      ‖(⟨S.coeff, inclusion_weighted_summable w v hw hwv S⟩ : WeightedL2 w)‖ ^ 2 =
      ∑' i, w i * (S.coeff i) ^ 2 :=
    norm_sq_eq_tsum _
  have h_s_sq : ‖S‖ ^ 2 = ∑' i, v i * (S.coeff i) ^ 2 :=
    norm_sq_eq_tsum S
  have h_summ : Summable (fun i => w i * (S.coeff i) ^ 2) :=
    inclusion_weighted_summable w v hw hwv S
  have h_le_terms : ∀ i, w i * (S.coeff i) ^ 2 ≤ v i * (S.coeff i) ^ 2 :=
    fun i => mul_le_mul_of_nonneg_right (hwv i) (sq_nonneg _)
  have h_tsum_le :
      ∑' i, w i * (S.coeff i) ^ 2 ≤
        ∑' i, v i * (S.coeff i) ^ 2 :=
    Summable.tsum_le_tsum h_le_terms h_summ S.weighted_summable
  have h_sq_le :
      ‖(⟨S.coeff, inclusion_weighted_summable w v hw hwv S⟩ : WeightedL2 w)‖ ^ 2
        ≤ ‖S‖ ^ 2 := by
    rw [h_t_sq, h_s_sq]
    exact h_tsum_le
  have h1 : 0 ≤
      ‖(⟨S.coeff, inclusion_weighted_summable w v hw hwv S⟩ : WeightedL2 w)‖ :=
    norm_nonneg _
  have h2 : 0 ≤ ‖S‖ := norm_nonneg _
  exact (sq_le_sq₀ h1 h2).mp h_sq_le

theorem inclusion_opNorm_le_one (w v : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hv : ∀ i, 0 < v i) [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < v i)]
    (hwv : ∀ i, w i ≤ v i) :
    ‖inclusion w v hw hv hwv‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun S => by simpa using norm_inclusion_apply_le w v hw hv hwv S)

theorem inclusion_injective (w v : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hv : ∀ i, 0 < v i) [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < v i)]
    (hwv : ∀ i, w i ≤ v i) :
    Function.Injective (inclusion w v hw hv hwv) := by
  intro S T hST
  ext i
  have h := congrArg (fun U => (U : WeightedL2 w).coeff i) hST
  simpa only [inclusion_coeff_apply] using h

theorem inclusion_refl (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    [Fact (∀ i, 0 < w i)] :
    inclusion w w hw hw (fun i => le_refl (w i)) =
      ContinuousLinearMap.id ℝ (WeightedL2 w) := by
  refine ContinuousLinearMap.ext (fun S => ?_)
  ext i
  simp only [inclusion_coeff_apply, ContinuousLinearMap.id_apply]

theorem inclusion_trans (w v u : ι → ℝ) (hw : ∀ i, 0 < w i)
    (hv : ∀ i, 0 < v i) (hu : ∀ i, 0 < u i)
    [Fact (∀ i, 0 < w i)] [Fact (∀ i, 0 < v i)] [Fact (∀ i, 0 < u i)]
    (hwv : ∀ i, w i ≤ v i) (hvu : ∀ i, v i ≤ u i) :
    inclusion w u hw hu (fun i => (hwv i).trans (hvu i)) =
      (inclusion w v hw hv hwv).comp (inclusion v u hv hu hvu) := by
  refine ContinuousLinearMap.ext (fun S => ?_)
  ext i
  simp only [inclusion_coeff_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply]

def ofFiniteSupport (w : ι → ℝ) (f : ι → ℝ)
    (hf : (Function.support f).Finite) : WeightedL2 w where
  coeff := f
  weighted_summable := by
    apply summable_of_hasFiniteSupport
    apply Set.Finite.subset hf
    intro i hi
    simp only [Function.mem_support] at hi ⊢
    intro hfi
    apply hi
    rw [hfi]
    ring

@[simp] lemma ofFiniteSupport_coeff (w : ι → ℝ) (f : ι → ℝ)
    (hf : (Function.support f).Finite) :
    (ofFiniteSupport w f hf).coeff = f := rfl

def finiteSupportSubmodule (w : ι → ℝ) [Fact (∀ i, 0 < w i)] :
    Submodule ℝ (WeightedL2 w) where
  carrier := {S | (Function.support S.coeff).Finite}
  add_mem' := by
    intro S T hS hT
    refine Set.Finite.subset (hS.union hT) ?_
    intro i hi
    simp only [Function.mem_support, add_coeff, ne_eq] at hi
    by_contra hcon
    simp only [Set.mem_union, Function.mem_support, ne_eq, not_or,
      not_not] at hcon
    exact hi (by rw [hcon.1, hcon.2, add_zero])
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, zero_coeff]
    refine Set.finite_empty.subset ?_
    intro i hi
    simp only [Function.mem_support, ne_eq, not_true_eq_false] at hi
  smul_mem' := by
    intro c T hT
    refine Set.Finite.subset hT ?_
    intro i hi
    simp only [Function.mem_support, smul_coeff, ne_eq] at hi
    simp only [Function.mem_support, ne_eq]
    intro hcon
    exact hi (by rw [hcon, mul_zero])

@[simp] lemma mem_finiteSupportSubmodule (w : ι → ℝ)
    [Fact (∀ i, 0 < w i)] (S : WeightedL2 w) :
    S ∈ finiteSupportSubmodule w ↔ (Function.support S.coeff).Finite := Iff.rfl

open scoped Classical in
def basisVec (w : ι → ℝ) [Fact (∀ i, 0 < w i)] (i : ι) :
    WeightedL2 w :=
  ofFiniteSupport w (fun j => if j = i then (1 : ℝ) else 0)
    (by
      apply Set.Finite.subset (Set.finite_singleton i)
      intro j hj
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff,
        one_ne_zero, imp_false, not_not] at hj
      simpa using hj)

open scoped Classical in
@[simp] lemma basisVec_coeff (w : ι → ℝ) [Fact (∀ i, 0 < w i)]
    (i j : ι) :
    (basisVec w i).coeff j = (if j = i then (1 : ℝ) else 0) := rfl

open scoped Classical in
theorem hasSum_smul_basisVec (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    [Fact (∀ i, 0 < w i)] (S : WeightedL2 w) :
    HasSum (fun i => S.coeff i • basisVec w i) S := by
  classical
  rw [← ContinuousLinearEquiv.hasSum'
    (e := (rescaleEquivLp w hw).toContinuousLinearEquiv)]
  have h_l2 : HasSum
      (fun i => lp.single 2 i (Real.sqrt (w i) * S.coeff i))
      (rescaleEquivLp w hw S) := by
    have h := lp.hasSum_single (α := ι) (E := fun _ => ℝ) (p := 2)
      (by norm_num) (rescaleEquivLp w hw S)
    refine h.congr_fun (fun i => ?_)
    rw [rescaleEquivLp_apply]
  refine h_l2.congr_fun (fun i => ?_)
  rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  apply lp.ext
  funext j
  rw [rescaleEquivLp_apply, lp.single_apply]
  simp only [smul_coeff, basisVec_coeff]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem mem_closure_finiteSupportSubmodule (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    [Fact (∀ i, 0 < w i)] (S : WeightedL2 w) :
    S ∈ closure (finiteSupportSubmodule w : Set (WeightedL2 w)) := by
  classical
  refine mem_closure_of_tendsto (hasSum_smul_basisVec w hw S) ?_
  refine Filter.Eventually.of_forall (fun u => ?_)
  refine Submodule.sum_mem _ (fun i _ => ?_)
  refine Submodule.smul_mem _ _ ?_
  rw [mem_finiteSupportSubmodule]
  refine Set.Finite.subset (Set.finite_singleton i) ?_
  intro j hj
  simp only [Function.mem_support, basisVec_coeff, ne_eq,
    ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hj
  simpa using hj

instance instSeparableSpace [Countable ι] [Fact (∀ i, 0 < w i)] :
    TopologicalSpace.SeparableSpace (WeightedL2 w) := by
  classical
  let b : HilbertBasis ι ℝ (WeightedL2 w) :=
    HilbertBasis.ofRepr (rescaleEquivLp w Fact.out)
  have hd : Dense (Submodule.span ℝ (Set.range b) : Set (WeightedL2 w)) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, b.dense_span]
    rfl
  exact hd.isSeparable_iff.mp (Set.countable_range b).isSeparable.span

theorem dense_finiteSupport (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    [Fact (∀ i, 0 < w i)] :
    Dense (finiteSupportSubmodule w : Set (WeightedL2 w)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  rw [eq_top_iff]
  intro S _
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  exact mem_closure_finiteSupportSubmodule w hw S

end WeightedL2
end Analysis
end DifferentialGeometry

end
