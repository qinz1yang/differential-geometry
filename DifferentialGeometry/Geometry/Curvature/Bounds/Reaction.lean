module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
public import DifferentialGeometry.Analysis.Normed.FiniteSum
public import DifferentialGeometry.Geometry.Curvature.Riemann.Tensor
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Norm

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle DifferentialGeometry.Geometry.TensorField.Coordinates

open scoped Manifold ContDiff BigOperators

variable {Idx : Type*} [Fintype Idx]

def compNormSq4 (R : Idx → Idx → Idx → Idx → Real) : Real :=
  ∑ a : Idx, ∑ b : Idx, ∑ c : Idx, ∑ d : Idx, (R a b c d) ^ 2

def bTensorDown (R : Idx → Idx → Idx → Idx → Real)
    (a b c d : Idx) : Real :=
  ∑ e : Idx, ∑ f : Idx, R a e b f * R c e d f

private theorem compNormSq4_nonneg (R : Idx → Idx → Idx → Idx → Real) :
    0 ≤ compNormSq4 R := by
  unfold compNormSq4
  refine Finset.sum_nonneg fun a _ => ?_
  refine Finset.sum_nonneg fun b _ => ?_
  refine Finset.sum_nonneg fun c _ => ?_
  refine Finset.sum_nonneg fun d _ => ?_
  exact sq_nonneg _

private theorem sq_le_compNormSq4
    (R : Idx → Idx → Idx → Idx → Real) (a b c d : Idx) :
    (R a b c d) ^ 2 ≤ compNormSq4 R := by
  classical
  unfold compNormSq4
  have hd : (R a b c d) ^ 2 ≤ ∑ d' : Idx, (R a b c d') ^ 2 :=
    Finset.single_le_sum (f := fun d' : Idx => (R a b c d') ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ d)
  have hc : (∑ d' : Idx, (R a b c d') ^ 2) ≤
      ∑ c' : Idx, ∑ d' : Idx, (R a b c' d') ^ 2 :=
    Finset.single_le_sum
      (f := fun c' : Idx => ∑ d' : Idx, (R a b c' d') ^ 2)
      (fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ c)
  have hb : (∑ c' : Idx, ∑ d' : Idx, (R a b c' d') ^ 2) ≤
      ∑ b' : Idx, ∑ c' : Idx, ∑ d' : Idx, (R a b' c' d') ^ 2 :=
    Finset.single_le_sum
      (f := fun b' : Idx => ∑ c' : Idx, ∑ d' : Idx, (R a b' c' d') ^ 2)
      (fun i _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ b)
  have ha : (∑ b' : Idx, ∑ c' : Idx, ∑ d' : Idx, (R a b' c' d') ^ 2) ≤
      ∑ a' : Idx, ∑ b' : Idx, ∑ c' : Idx, ∑ d' : Idx, (R a' b' c' d') ^ 2 :=
    Finset.single_le_sum
      (f := fun a' : Idx => ∑ b' : Idx, ∑ c' : Idx, ∑ d' : Idx, (R a' b' c' d') ^ 2)
      (fun i _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  exact le_trans hd (le_trans hc (le_trans hb ha))

private theorem abs_le_sqrt_compNormSq4
    (R : Idx → Idx → Idx → Idx → Real) (a b c d : Idx) :
    |R a b c d| ≤ Real.sqrt (compNormSq4 R) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_le_compNormSq4 R a b c d)

private theorem abs_bTensorDown_le
    (R : Idx → Idx → Idx → Idx → Real) (a b c d : Idx) :
    |bTensorDown R a b c d| ≤
      (Fintype.card Idx : Real) ^ 2 * compNormSq4 R := by
  classical
  have hStep :
      |bTensorDown R a b c d| ≤
        ∑ e : Idx, ∑ f : Idx, |R a e b f * R c e d f| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun e _ => ?_
    exact Finset.abs_sum_le_sum_abs _ _
  refine le_trans hStep ?_
  have hTerm : ∀ e f : Idx,
      |R a e b f * R c e d f| ≤ compNormSq4 R := by
    intro e f
    rw [abs_mul]
    have hbnd : |R a e b f| ≤ Real.sqrt (compNormSq4 R) :=
      abs_le_sqrt_compNormSq4 R a e b f
    have hbnd2 : |R c e d f| ≤ Real.sqrt (compNormSq4 R) :=
      abs_le_sqrt_compNormSq4 R c e d f
    have hsqrt_nonneg : 0 ≤ Real.sqrt (compNormSq4 R) := Real.sqrt_nonneg _
    calc
      |R a e b f| * |R c e d f|
          ≤ Real.sqrt (compNormSq4 R) * Real.sqrt (compNormSq4 R) :=
            mul_le_mul hbnd hbnd2 (abs_nonneg _) hsqrt_nonneg
      _ = compNormSq4 R := Real.mul_self_sqrt (compNormSq4_nonneg R)
  calc
    (∑ e : Idx, ∑ f : Idx, |R a e b f * R c e d f|)
        ≤ ∑ e : Idx, ∑ f : Idx, compNormSq4 R := by
          refine Finset.sum_le_sum fun e _ => ?_
          exact Finset.sum_le_sum fun f _ => hTerm e f
    _ = (Fintype.card Idx : Real) ^ 2 * compNormSq4 R := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq]
          ring

private theorem abs_four_bracket_le (w x y z : Real) :
    |w - x + y - z| ≤ |w| + |x| + |y| + |z| := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hw := neg_abs_le w
    have hx := le_abs_self x
    have hy := neg_abs_le y
    have hz := le_abs_self z
    linarith
  · have hw := le_abs_self w
    have hx := neg_abs_le x
    have hy := le_abs_self y
    have hz := neg_abs_le z
    linarith

private theorem abs_bracket_le
    (R : Idx → Idx → Idx → Idx → Real) (a b c d : Idx) :
    |bTensorDown R a b c d - bTensorDown R a b d c +
        bTensorDown R a c b d - bTensorDown R a d b c| ≤
      4 * ((Fintype.card Idx : Real) ^ 2 * compNormSq4 R) := by
  have h1 := abs_bTensorDown_le R a b c d
  have h2 := abs_bTensorDown_le R a b d c
  have h3 := abs_bTensorDown_le R a c b d
  have h4 := abs_bTensorDown_le R a d b c
  calc
    |bTensorDown R a b c d - bTensorDown R a b d c +
        bTensorDown R a c b d - bTensorDown R a d b c|
        ≤ |bTensorDown R a b c d| + |bTensorDown R a b d c| +
            |bTensorDown R a c b d| + |bTensorDown R a d b c| :=
          abs_four_bracket_le _ _ _ _
    _ ≤ ((Fintype.card Idx : Real) ^ 2 * compNormSq4 R) +
          ((Fintype.card Idx : Real) ^ 2 * compNormSq4 R) +
          ((Fintype.card Idx : Real) ^ 2 * compNormSq4 R) +
          ((Fintype.card Idx : Real) ^ 2 * compNormSq4 R) := by
          gcongr
    _ = 4 * ((Fintype.card Idx : Real) ^ 2 * compNormSq4 R) := by ring

theorem abs_rmReaction_le
    (R : Idx → Idx → Idx → Idx → Real) :
    |4 * ∑ a : Idx, ∑ b : Idx, ∑ c : Idx, ∑ d : Idx,
        R a b c d *
          (bTensorDown R a b c d - bTensorDown R a b d c +
            bTensorDown R a c b d - bTensorDown R a d b c)| ≤
      16 * (Fintype.card Idx : Real) ^ 6 *
        (compNormSq4 R * Real.sqrt (compNormSq4 R)) := by
  classical
  set N : Real := compNormSq4 R with hN
  have hNnonneg : 0 ≤ N := compNormSq4_nonneg R
  have hsqrt_nonneg : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hInner :
      |∑ a : Idx, ∑ b : Idx, ∑ c : Idx, ∑ d : Idx,
          R a b c d *
            (bTensorDown R a b c d - bTensorDown R a b d c +
              bTensorDown R a c b d - bTensorDown R a d b c)| ≤
        ∑ a : Idx, ∑ b : Idx, ∑ c : Idx, ∑ d : Idx,
          (Real.sqrt N * (4 * ((Fintype.card Idx : Real) ^ 2 * N))) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun a _ => ?_
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun b _ => ?_
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun c _ => ?_
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun d _ => ?_
    rw [abs_mul]
    have hbnd1 : |R a b c d| ≤ Real.sqrt N := by
      rw [hN]; exact abs_le_sqrt_compNormSq4 R a b c d
    have hbnd2 :
        |bTensorDown R a b c d - bTensorDown R a b d c +
            bTensorDown R a c b d - bTensorDown R a d b c| ≤
          4 * ((Fintype.card Idx : Real) ^ 2 * N) := by
      rw [hN]; exact abs_bracket_le R a b c d
    have hnn : (0 : Real) ≤ 4 * ((Fintype.card Idx : Real) ^ 2 * N) := by
      have : (0 : Real) ≤ (Fintype.card Idx : Real) ^ 2 * N :=
        mul_nonneg (by positivity) hNnonneg
      linarith
    exact mul_le_mul hbnd1 hbnd2 (abs_nonneg _) hsqrt_nonneg
  have hConst :
      (∑ a : Idx, ∑ b : Idx, ∑ c : Idx, ∑ d : Idx,
          (Real.sqrt N * (4 * ((Fintype.card Idx : Real) ^ 2 * N)))) =
        (Fintype.card Idx : Real) ^ 4 *
          (Real.sqrt N * (4 * ((Fintype.card Idx : Real) ^ 2 * N))) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hN] at hInner hConst ⊢
  have h4 : |(4 : Real)| = 4 := by norm_num
  rw [abs_mul, h4]
  calc
    4 * |∑ a : Idx, ∑ b : Idx, ∑ c : Idx, ∑ d : Idx,
          R a b c d *
            (bTensorDown R a b c d - bTensorDown R a b d c +
              bTensorDown R a c b d - bTensorDown R a d b c)|
        ≤ 4 * ((Fintype.card Idx : Real) ^ 4 *
            (Real.sqrt (compNormSq4 R) *
              (4 * ((Fintype.card Idx : Real) ^ 2 * compNormSq4 R)))) := by
          have hInner' := le_trans hInner (le_of_eq hConst)
          exact mul_le_mul_of_nonneg_left hInner' (by norm_num)
    _ = 16 * (Fintype.card Idx : Real) ^ 6 *
          (compNormSq4 R * Real.sqrt (compNormSq4 R)) := by
          ring


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section
variable [IsManifold I 1 M]
omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] in
theorem compNormSqMulti_eq_compNormSq4
    {n : ℕ} {x₀ : M}
    (T : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x₀)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x₀)) :
    compNormSqMulti (fun idx : Fin 4 → Fin n => T (fun p => basis (idx p))) =
      compNormSq4 (fun i j k l : Fin n =>
        T (vec4 (I := I) (basis i) (basis j) (basis k) (basis l))) := by
  classical
  set A : (Fin 4 → Fin n) → Real := fun idx => T (fun p => basis (idx p)) with hA
  unfold compNormSqMulti compNormSq4
  rw [Finset.sum_pi_fin_succ (fun idx => (A idx) ^ 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_pi_fin_succ (fun idx => (A (Fin.cons i idx)) ^ 2)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_pi_fin_succ (fun idx => (A (Fin.cons i (Fin.cons j idx))) ^ 2)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_pi_fin_succ (fun idx => (A (Fin.cons i (Fin.cons j (Fin.cons k idx)))) ^ 2)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_eq_single (default : Fin 0 → Fin n)]
  · have htuple :
        (Fin.cons i (Fin.cons j (Fin.cons k
          (Fin.cons l (default : Fin 0 → Fin n)))) : Fin 4 → Fin n) =
          ![i, j, k, l] := by
      funext p; fin_cases p <;> rfl
    change (A (Fin.cons i (Fin.cons j (Fin.cons k (Fin.cons l (default : Fin 0 → Fin n)))))) ^ 2 = _
    rw [htuple, hA]
    dsimp only
    have hvec : (fun p : Fin 4 => basis ((![i, j, k, l] : Fin 4 → Fin n) p)) =
        vec4 (I := I) (basis i) (basis j) (basis k) (basis l) := by
      funext p; fin_cases p <;> rfl
    rw [hvec]
  · intro y _ hy; exact absurd (Subsingleton.elim y default) hy
  · intro h; exact absurd (Finset.mem_univ _) h

end

end DifferentialGeometry.Geometry.Curvature
