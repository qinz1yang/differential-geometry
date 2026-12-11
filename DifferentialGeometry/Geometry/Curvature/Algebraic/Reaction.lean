module

public import DifferentialGeometry.Geometry.Curvature.QuadraticContraction
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.Product

@[expose] public section

noncomputable section


open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def curvatureReactionComponent (R : ι → ι → ι → ι → ℝ) (a b c d : ι) : ℝ :=
  2 * (-(∑ e, ∑ f, R a e b f * R c e d f) +
    (∑ e, ∑ f, R a e b f * R d e c f) -
    (∑ e, ∑ f, R a e c f * R b e d f) +
    (∑ e, ∑ f, R a e d f * R b e c f))

private theorem sumSix_swap_cd
    (F : ι → ι → ι → ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b d c e f := by
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

theorem sum_two_swap
    (F : ι → ι → ℝ) :
    (∑ a, ∑ b, F a b) = ∑ a, ∑ b, F b a := by
  rw [Finset.sum_comm]

private theorem sumSix_lastTwo_first
    (F : ι → ι → ι → ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f) =
      ∑ e, ∑ f, ∑ a, ∑ b, ∑ c, ∑ d, F a b c d e f := by
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f) =
        ∑ a, ∑ b, ∑ c, ∑ e, ∑ d, ∑ f, F a b c d e f := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, ∑ e, ∑ f, ∑ d, F a b c d e f := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ e, ∑ c, ∑ f, ∑ d, F a b c d e f := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ e, ∑ f, ∑ c, ∑ d, F a b c d e f := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = ∑ a, ∑ e, ∑ b, ∑ f, ∑ c, ∑ d, F a b c d e f := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ e, ∑ f, ∑ b, ∑ c, ∑ d, F a b c d e f := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun e _ => Finset.sum_comm
    _ = ∑ e, ∑ a, ∑ f, ∑ b, ∑ c, ∑ d, F a b c d e f := Finset.sum_comm
    _ = ∑ e, ∑ f, ∑ a, ∑ b, ∑ c, ∑ d, F a b c d e f := by
      refine Finset.sum_congr rfl fun e _ => Finset.sum_comm

private theorem sumSix_neg
    (F : ι → ι → ι → ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, -F a b c d e f) =
      -(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f, F a b c d e f) := by
  simp only [Finset.sum_neg_distrib]

private theorem sumTwo_neg (F : ι → ι → ℝ) :
    (∑ a, ∑ b, -F a b) = -(∑ a, ∑ b, F a b) := by
  simp only [Finset.sum_neg_distrib]

variable [DecidableEq ι]

omit [DecidableEq ι] in
theorem curvatureReaction_quadraticForm_eq
    (R : ι → ι → ι → ι → ℝ) (U : ι → ι → ℝ)
    (hRm : Rm04Symm R) (hU : ∀ a b, U a b = -U b a) :
    (∑ a, ∑ b, ∑ c, ∑ d,
      curvatureReactionComponent R a b d c * U a b * U c d) =
      4 * (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
        R a e f c * R b e f d * U a b * U c d) +
      ∑ a, ∑ b, (∑ c, ∑ d, R a b d c * U c d) ^ 2 := by
  classical
  let T := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
    R a e b f * R c e d f * U a b * U c d
  let E := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
    R a e c f * R b e d f * U a b * U c d
  let C := fun e f => ∑ a, ∑ b, R a b e f * U a b
  have hfirst :
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
        R a e b f * R d e c f * U a b * U c d) = -T := by
    rw [sumSix_swap_cd]
    unfold T
    rw [← sumSix_neg (fun a b c d e f =>
      R a e b f * R c e d f * U a b * U c d)]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hU d c]
    ring
  have hthird :
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
        R a e d f * R b e c f * U a b * U c d) = -E := by
    rw [sumSix_swap_cd]
    unfold E
    rw [← sumSix_neg (fun a b c d e f =>
      R a e c f * R b e d f * U a b * U c d)]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hU d c]
    ring
  have hfirst' :
      (∑ a, ∑ b, ∑ c, ∑ d,
        (∑ e, ∑ f, R a e b f * R d e c f) * U a b * U c d) = -T := by
    rw [← hfirst]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_mul]
    rw [Finset.sum_mul]
  have hthird' :
      (∑ a, ∑ b, ∑ c, ∑ d,
        (∑ e, ∑ f, R a e d f * R b e c f) * U a b * U c d) = -E := by
    rw [← hthird]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_mul]
    rw [Finset.sum_mul]
  have hsecond' :
      (∑ a, ∑ b, ∑ c, ∑ d,
        (∑ e, ∑ f, R a e b f * R c e d f) * U a b * U c d) = T := by
    unfold T
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_mul]
    rw [Finset.sum_mul]
  have hfourth' :
      (∑ a, ∑ b, ∑ c, ∑ d,
        (∑ e, ∑ f, R a e c f * R b e d f) * U a b * U c d) = E := by
    unfold E
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_mul]
    rw [Finset.sum_mul]
  have hE :
      E = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
        R a e f c * R b e f d * U a b * U c d := by
    unfold E
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hRm.antisymm34 a e c f, hRm.antisymm34 b e d f]
    ring
  have hC (e f : ι) :
      (∑ a, ∑ b, R a e b f * U a b) = (1 / 2 : ℝ) * C e f := by
    have hzero :
        (∑ a, ∑ b,
          (R a e b f + R e b a f + R b a e f) * U a b) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro b _
      rw [hRm.bianchi a e b f]
      ring
    have hsecond :
        (∑ a, ∑ b, R e b a f * U a b) =
          ∑ a, ∑ b, R a e b f * U a b := by
      calc
        (∑ a, ∑ b, R e b a f * U a b) =
            ∑ a, ∑ b, R e a b f * U b a := by
          simpa only using sum_two_swap (fun a b => R e b a f * U a b)
        _ = ∑ a, ∑ b, R a e b f * U a b := by
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hU b a, hRm.antisymm12 e a b f]
          ring
    have hlast :
        (∑ a, ∑ b, R b a e f * U a b) = -C e f := by
      unfold C
      calc
        (∑ a, ∑ b, R b a e f * U a b) =
            ∑ a, ∑ b, -(R a b e f * U a b) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hRm.antisymm12 b a e f]
          ring
        _ = -∑ a, ∑ b, R a b e f * U a b := by
          simp only [Finset.sum_neg_distrib]
    simp only [add_mul, Finset.sum_add_distrib] at hzero
    rw [hsecond, hlast] at hzero
    linear_combination (norm := ring_nf) (1 / 2 : ℝ) * hzero
  have hT : T = (1 / 4 : ℝ) * ∑ e, ∑ f, (C e f) ^ 2 := by
    unfold T
    calc
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f,
          R a e b f * R c e d f * U a b * U c d) =
          ∑ e, ∑ f,
            (∑ a, ∑ b, R a e b f * U a b) *
              (∑ c, ∑ d, R c e d f * U c d) := by
        rw [sumSix_lastTwo_first]
        refine Finset.sum_congr rfl fun e _ => ?_
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        ring
      _ = (1 / 4 : ℝ) * ∑ e, ∑ f, (C e f) ^ 2 := by
        simp_rw [hC]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        ring
  have hSquare :
      (∑ a, ∑ b, (∑ c, ∑ d, R a b d c * U c d) ^ 2) =
        ∑ e, ∑ f, (C e f) ^ 2 := by
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun f _ => ?_
    unfold C
    have hinner :
      (∑ c, ∑ d, R e f d c * U c d) = -∑ c, ∑ d, R c d e f * U c d := by
      rw [← sumTwo_neg (fun c d => R c d e f * U c d)]
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hRm.antisymm34 e f d c, hRm.pair e f c d]
      ring
    rw [hinner]
    ring
  have hReaction :
      (∑ a, ∑ b, ∑ c, ∑ d,
        curvatureReactionComponent R a b d c * U a b * U c d) =
        4 * T + 4 * E := by
    calc
      (∑ a, ∑ b, ∑ c, ∑ d,
          curvatureReactionComponent R a b d c * U a b * U c d) =
          ∑ a, ∑ b, ∑ c, ∑ d,
            ((-2 : ℝ) *
                ((∑ e, ∑ f, R a e b f * R d e c f) * U a b * U c d) +
              2 * ((∑ e, ∑ f, R a e b f * R c e d f) * U a b * U c d) -
              2 * ((∑ e, ∑ f, R a e d f * R b e c f) * U a b * U c d) +
              2 * ((∑ e, ∑ f, R a e c f * R b e d f) * U a b * U c d)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        unfold curvatureReactionComponent
        ring
      _ = -2 * (∑ a, ∑ b, ∑ c, ∑ d,
            (∑ e, ∑ f, R a e b f * R d e c f) * U a b * U c d) +
          2 * (∑ a, ∑ b, ∑ c, ∑ d,
            (∑ e, ∑ f, R a e b f * R c e d f) * U a b * U c d) -
          2 * (∑ a, ∑ b, ∑ c, ∑ d,
            (∑ e, ∑ f, R a e d f * R b e c f) * U a b * U c d) +
          2 * (∑ a, ∑ b, ∑ c, ∑ d,
            (∑ e, ∑ f, R a e c f * R b e d f) * U a b * U c d) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp only [← Finset.mul_sum]
      _ = 4 * T + 4 * E := by
        rw [hfirst', hsecond', hthird', hfourth']
        ring
  rw [hReaction, hE, hT, hSquare]
  ring

omit [DecidableEq ι] in
theorem sum_five_swap_first_two
    (F : ι → ι → ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F b a c d e := by
  rw [Finset.sum_comm]

omit [DecidableEq ι] in
theorem sum_five_swap_second_third
    (F : ι → ι → ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a c b d e := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

omit [DecidableEq ι] in
private theorem sumFive_swap34
    (F : ι → ι → ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b d c e := by
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]

omit [DecidableEq ι] in
theorem sum_five_neg
    (F : ι → ι → ι → ι → ι → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, -F a b c d e) =
      -(∑ a, ∑ b, ∑ c, ∑ d, ∑ e, F a b c d e) := by
  simp only [Finset.sum_neg_distrib]

omit [DecidableEq ι] in
private theorem triangular_curvature_contraction
    (R : ι → ι → ι → ι → ℝ)
    (S : ι → ι → ℝ) (W : ι → ℝ)
    (hRm : Rm04Symm R) :
    (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
      R a b d c *
        ((1 / 2 : ℝ) * (S e a * W b - S e b * W a)) *
        ((1 / 2 : ℝ) * (S e c * W d - S e d * W c))) =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
        R a d e b * S c d * S c e * W a * W b := by
  classical
  let T := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    R a d e b * S c d * S c e * W a * W b
  let T1 := ∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
    R a b d c * S e a * W b * S e c * W d
  let T2 := ∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
    R a b d c * S e a * W b * S e d * W c
  let T3 := ∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
    R a b d c * S e b * W a * S e c * W d
  let T4 := ∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
    R a b d c * S e b * W a * S e d * W c
  have hT1 : T1 = T := by
    unfold T1 T
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.sum5_swap_fourth_last, sumFive_swap34, sum_five_swap_second_third,
      sumFive_swap34, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.sum5_swap_fourth_last, sum_five_swap_first_two, sum_five_swap_second_third]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hRm.pair e b a d]
    ring
  have hT2 : T2 = -T := by
    unfold T2 T
    rw [sum_five_swap_second_third, sumFive_swap34, sum_five_swap_first_two, sum_five_swap_second_third]
    rw [← sum_five_neg (fun a b c d e =>
      R a d e b * S c d * S c e * W a * W b)]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hRm.antisymm12 d a e b]
    ring
  have hT3 : T3 = -T := by
    unfold T3 T
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.sum5_swap_fourth_last, sumFive_swap34, sum_five_swap_first_two, sum_five_swap_second_third]
    rw [← sum_five_neg (fun a b c d e =>
      R a d e b * S c d * S c e * W a * W b)]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hRm.antisymm34 a d b e]
    ring
  have hT4 : T4 = T := by
    unfold T4 T
    rw [sumFive_swap34, sum_five_swap_first_two, sum_five_swap_second_third]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  have hExpand :
      (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
        R a b d c *
          ((1 / 2 : ℝ) * (S e a * W b - S e b * W a)) *
          ((1 / 2 : ℝ) * (S e c * W d - S e d * W c))) =
        (1 / 4 : ℝ) * (T1 - T2 - T3 + T4) := by
    unfold T1 T2 T3 T4
    calc
      (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
          R a b d c *
            ((1 / 2 : ℝ) * (S e a * W b - S e b * W a)) *
            ((1 / 2 : ℝ) * (S e c * W d - S e d * W c))) =
          ∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
            (1 / 4 : ℝ) *
              (R a b d c * S e a * W b * S e c * W d -
                R a b d c * S e a * W b * S e d * W c -
                R a b d c * S e b * W a * S e c * W d +
                R a b d c * S e b * W a * S e d * W c) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        ring
      _ = (1 / 4 : ℝ) *
          ((∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
              R a b d c * S e a * W b * S e c * W d) -
            (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
              R a b d c * S e a * W b * S e d * W c) -
            (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
              R a b d c * S e b * W a * S e c * W d) +
            (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
              R a b d c * S e b * W a * S e d * W c)) := by
        simp only [mul_add, mul_sub, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hExpand, hT1, hT2, hT3, hT4]
  ring

theorem hamiltonTestJet_curvature_contraction_eq
    (R : ι → ι → ι → ι → ℝ) (Ric : ι → ι → ℝ) (W : ι → ℝ) (tau : ℝ)
    (hRm : Rm04Symm R) (hRic : ∀ a b, Ric a b = Ric b a)
    (hTrace : ∀ a b, ∑ c, R c a b c = Ric a b) :
    (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
      R a b d c *
        ((1 / 2 : ℝ) *
          ((Ric e a + (1 / (2 * tau)) * (if e = a then 1 else 0)) * W b -
            (Ric e b + (1 / (2 * tau)) * (if e = b then 1 else 0)) * W a)) *
        ((1 / 2 : ℝ) *
          ((Ric e c + (1 / (2 * tau)) * (if e = c then 1 else 0)) * W d -
            (Ric e d + (1 / (2 * tau)) * (if e = d then 1 else 0)) * W c))) =
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
        R a d e b * Ric c d * Ric c e * W a * W b) +
      (1 / tau) *
        (∑ a, ∑ b, ∑ c, ∑ d,
          R a c d b * Ric c d * W a * W b) +
      (1 / (4 * tau ^ 2)) *
        ∑ a, ∑ b, Ric a b * W a * W b := by
  classical
  let q : ℝ := 1 / (2 * tau)
  let S : ι → ι → ℝ := fun a b =>
    Ric a b + q * if a = b then 1 else 0
  let RR := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    R a d e b * Ric c d * Ric c e * W a * W b
  let C := ∑ a, ∑ b, ∑ c, ∑ d,
    R a c d b * Ric c d * W a * W b
  let T := ∑ a, ∑ b, Ric a b * W a * W b
  let Q1 := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    R a d e b * Ric c d * (if c = e then (1 : ℝ) else 0) * W a * W b
  let Q2 := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    R a d e b * (if c = d then (1 : ℝ) else 0) * Ric c e * W a * W b
  let Q0 := ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
    R a d e b * (if c = d then (1 : ℝ) else 0) *
      (if c = e then (1 : ℝ) else 0) * W a * W b
  have hDU (e a b : ι) :
      ((1 / 2 : ℝ) *
          ((Ric e a + (1 / (2 * tau)) * (if e = a then 1 else 0)) * W b -
            (Ric e b + (1 / (2 * tau)) * (if e = b then 1 else 0)) * W a)) =
        (1 / 2 : ℝ) * (S e a * W b - S e b * W a) := by
    unfold S q
    ring
  have hQ1 : Q1 = C := by
    unfold Q1 C
    calc
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
          R a d e b * Ric c d * (if c = e then (1 : ℝ) else 0) * W a * W b) =
          ∑ a, ∑ b, ∑ c, ∑ d, R a d c b * Ric c d * W a * W b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        let G : ι → ℝ := fun e =>
          R a d e b * Ric c d * (if c = e then (1 : ℝ) else 0) * W a * W b
        change (∑ e, G e) = R a d c b * Ric c d * W a * W b
        calc
          (∑ e, G e) = G c := by
            refine Finset.sum_eq_single c ?_ ?_
            · intro e _ he
              unfold G
              simp [he.symm]
            · simp
          _ = _ := by simp [G]
      _ = ∑ a, ∑ b, ∑ c, ∑ d,
          R a c d b * Ric c d * W a * W b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hRic d c]
  have hQ2 : Q2 = C := by
    unfold Q2 C
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    let G : ι → ℝ := fun d => ∑ e,
      R a d e b * (if c = d then (1 : ℝ) else 0) * Ric c e * W a * W b
    change (∑ d, G d) = ∑ d, R a c d b * Ric c d * W a * W b
    calc
      (∑ d, G d) = G c := by
        refine Finset.sum_eq_single c ?_ ?_
        · intro d _ hd
          unfold G
          simp [hd.symm]
        · simp
      _ = ∑ d, R a c d b * Ric c d * W a * W b := by simp [G]
  have hQ0 : Q0 = T := by
    unfold Q0 T
    calc
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
          R a d e b * (if c = d then (1 : ℝ) else 0) *
            (if c = e then (1 : ℝ) else 0) * W a * W b) =
          ∑ a, ∑ b, ∑ c, R a c c b * W a * W b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun c _ => ?_
        let G : ι → ℝ := fun d => ∑ e,
          R a d e b * (if c = d then (1 : ℝ) else 0) *
            (if c = e then (1 : ℝ) else 0) * W a * W b
        change (∑ d, G d) = R a c c b * W a * W b
        calc
          (∑ d, G d) = G c := by
            refine Finset.sum_eq_single c ?_ ?_
            · intro d _ hd
              unfold G
              simp [hd.symm]
            · simp
          _ = R a c c b * W a * W b := by
            unfold G
            simp
      _ = ∑ a, ∑ b, Ric a b * W a * W b := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        rw [show (∑ c, R a c c b) = Ric a b by
          calc
            (∑ c, R a c c b) = ∑ c, R c b a c := by
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [hRm.pair c b a c]
            _ = Ric b a := hTrace b a
            _ = Ric a b := hRic b a]
  have hTri :
      (∑ e, ∑ a, ∑ b, ∑ c, ∑ d,
        R a b d c *
          ((1 / 2 : ℝ) *
            ((Ric e a + (1 / (2 * tau)) * (if e = a then 1 else 0)) * W b -
              (Ric e b + (1 / (2 * tau)) * (if e = b then 1 else 0)) * W a)) *
          ((1 / 2 : ℝ) *
            ((Ric e c + (1 / (2 * tau)) * (if e = c then 1 else 0)) * W d -
              (Ric e d + (1 / (2 * tau)) * (if e = d then 1 else 0)) * W c))) =
        ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
          R a d e b * S c d * S c e * W a * W b := by
    simp_rw [hDU]
    exact triangular_curvature_contraction R S W hRm
  have hExpand :
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
        R a d e b * S c d * S c e * W a * W b) =
        RR + q * Q1 + q * Q2 + q ^ 2 * Q0 := by
    unfold S
    calc
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
          R a d e b *
            (Ric c d + q * if c = d then 1 else 0) *
            (Ric c e + q * if c = e then 1 else 0) * W a * W b) =
          ∑ a, ∑ b, ∑ c, ∑ d, ∑ e,
            (R a d e b * Ric c d * Ric c e * W a * W b +
              q * (R a d e b * Ric c d *
                (if c = e then (1 : ℝ) else 0) * W a * W b) +
              q * (R a d e b * (if c = d then (1 : ℝ) else 0) *
                Ric c e * W a * W b) +
              q ^ 2 * (R a d e b * (if c = d then (1 : ℝ) else 0) *
                (if c = e then (1 : ℝ) else 0) * W a * W b)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun d _ => ?_
        refine Finset.sum_congr rfl fun e _ => ?_
        ring
      _ = RR + q * Q1 + q * Q2 + q ^ 2 * Q0 := by
        unfold RR Q1 Q2 Q0
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hTri, hExpand, hQ1, hQ2, hQ0]
  unfold RR C T q
  by_cases htau : tau = 0
  · subst tau
    simp
  · field_simp [htau]
    ring

end DifferentialGeometry.Geometry.Curvature
