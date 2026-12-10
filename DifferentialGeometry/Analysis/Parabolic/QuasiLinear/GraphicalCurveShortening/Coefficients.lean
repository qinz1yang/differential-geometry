module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import DifferentialGeometry.Analysis.Calculus.TimeJet.PartialDerivatives
public import DifferentialGeometry.Analysis.Calculus.VectorNorm
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.IntervalReaction

@[expose] public section

section

open Filter
open scoped Topology InnerProductSpace ContDiff

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem second_derivative_norm_sq_parabolic_eq {f b : ℝ → ℝ → E} {a : ℝ → ℝ → ℝ}
    {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (U ×ˢ V))
    (heq : ∀ x ∈ U, ∀ t ∈ V, deriv (fun s => f x s) t =
      a x t • deriv (deriv (fun y => f y t)) x + b x t)
    {x t : ℝ} (hx : x ∈ U) (ht : t ∈ V)
    (ha : ContDiffAt ℝ 2 (fun y => a y t) x)
    (hb : ContDiffAt ℝ 2 (fun y => b y t) x) :
    let q := fun y s => deriv (deriv (fun z => f z s)) y;
    let r := deriv (fun y => q y t) x;
    deriv (fun s => ‖q x s‖ ^ 2) t - a x t * deriv (deriv (fun y => ‖q y t‖ ^ 2)) x =
      -2 * a x t * ‖r‖ ^ 2 + 4 * deriv (fun y => a y t) x * ⟪q x t, r⟫_ℝ +
        2 * deriv (deriv (fun y => a y t)) x * ‖q x t‖ ^ 2 +
          2 * ⟪q x t, deriv (deriv (fun y => b y t)) x⟫_ℝ := by
  let q := fun y s => deriv (deriv (fun z => f z s)) y
  have hfat (y : ℝ) (hy : y ∈ U) : ContDiffAt ℝ ∞ (Function.uncurry f) (y, t) :=
    (hf (y, t) ⟨hy, ht⟩).contDiffAt ((hU.prod hV).mem_nhds ⟨hy, ht⟩)
  have hqat (y : ℝ) (hy : y ∈ U) : ContDiffAt ℝ ∞ (Function.uncurry q) (y, t) :=
    contDiffAt_deriv_fst
      (contDiffAt_deriv_fst (m := ∞) (hfat y hy) (by simp)) (by simp)
  have hqs (y : ℝ) (hy : y ∈ U) : ContDiffAt ℝ ∞ (fun z => q z t) y :=
    (hqat y hy).comp y (contDiffAt_id.prodMk contDiffAt_const)
  have hqe : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z => q z t) y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hqs y hy).differentiableAt (by simp)
  have hqxx : DifferentiableAt ℝ (deriv (fun y => q y t)) x :=
    ((hqs x hx).derivWithin (m := ∞) (by simp)).differentiableAt (by simp)
  have hqt : DifferentiableAt ℝ (fun s => q x s) t :=
    ((hqat x hx).comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hq2 : ContDiffAt ℝ 2 (fun y => q y t) x :=
    (hqs x hx).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hprod := iteratedDerivWithin_smul (n := 2) (Set.mem_univ x) uniqueDiffOn_univ
    ha.contDiffWithinAt hq2.contDiffWithinAt
  have hadd := iteratedDerivWithin_fun_add (n := 2) (Set.mem_univ x) uniqueDiffOn_univ
    (ha.smul hq2).contDiffWithinAt hb.contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at hprod hadd
  norm_num [Finset.sum_range_succ, iteratedDeriv_succ, iteratedDeriv_zero] at hprod hadd
  have hpeq : (fun y => deriv (fun s => f y s) t) =ᶠ[𝓝 x]
      (fun y => a y t • q y t + b y t) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact heq y hy t ht
  have hcomm : deriv (fun s => q x s) t =
      deriv (deriv (fun y => a y t • q y t + b y t)) x :=
    (deriv_deriv_deriv_time_comm hU hV hf hx ht).trans hpeq.deriv.deriv_eq
  change deriv (fun s => ‖q x s‖ ^ 2) t - a x t *
    deriv (deriv (fun y => ‖q y t‖ ^ 2)) x = _
  rw [DifferentialGeometry.Analysis.Calculus.deriv_norm_sq_sub_second_deriv_eq hqe hqxx hqt, hcomm]
  change deriv (deriv (fun y => a y t • q y t + b y t)) x =
    deriv (deriv (fun y => a y t • q y t)) x + deriv (deriv (fun y => b y t)) x at hadd
  change deriv (deriv (fun y => a y t • q y t)) x = _ at hprod
  rw [hadd, hprod]
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, two_smul]
  ring

end DifferentialGeometry.Analysis.Parabolic
end

section

noncomputable section

open scoped ContDiff InnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear.GraphicalCurveShortening

private theorem abs_inv_one_add_sq_sub_le_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |(1 + a ^ 2)⁻¹ - (1 + b ^ 2)⁻¹| ≤
      (a + b) * |a - b| / ((1 + a ^ 2) * (1 + b ^ 2)) := by
  have hden : 0 < (1 + a ^ 2) * (1 + b ^ 2) := by positivity
  rw [inv_sub_inv (by positivity) (by positivity), abs_div, abs_of_pos hden]
  have hnum : |1 + b ^ 2 - (1 + a ^ 2)| = (a + b) * |a - b| := by
    rw [show 1 + b ^ 2 - (1 + a ^ 2) = (a + b) * (b - a) by ring,
      abs_mul, abs_of_nonneg (add_nonneg ha hb), abs_sub_comm]
  rw [hnum]

theorem abs_inv_one_add_sq_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |(1 + a ^ 2)⁻¹ - (1 + b ^ 2)⁻¹| ≤ (a + b) * |a - b| := by
  refine (abs_inv_one_add_sq_sub_le_div ha hb).trans ?_
  exact div_le_self (mul_nonneg (add_nonneg ha hb) (abs_nonneg (a - b)))
    (by nlinarith only [sq_nonneg a, sq_nonneg b,
      mul_nonneg (sq_nonneg a) (sq_nonneg b)])

theorem norm_inv_one_add_norm_sq_sub_le {E : Type*} [NormedAddCommGroup E]
    (x y : E) :
    |(1 + ‖x‖ ^ 2)⁻¹ - (1 + ‖y‖ ^ 2)⁻¹| ≤ ‖x - y‖ := by
  have hden : 0 < (1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) := by positivity
  refine (abs_inv_one_add_sq_sub_le_div (norm_nonneg x) (norm_nonneg y)).trans ?_
  rw [div_le_iff₀ hden]
  have hsum : ‖x‖ + ‖y‖ ≤ (1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) := by
    nlinarith only [sq_nonneg (‖x‖ - 1 / 2), sq_nonneg (‖y‖ - 1 / 2),
      mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖y‖)]
  have hdist : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
  calc
    (‖x‖ + ‖y‖) * |‖x‖ - ‖y‖| ≤
        ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) * ‖x - y‖ :=
      mul_le_mul hsum hdist (abs_nonneg _) (by positivity)
    _ = ‖x - y‖ * ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) := by ring

theorem contDiff_inv_one_add_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    ContDiff ℝ ∞ (fun x : E => (1 + ‖x‖ ^ 2)⁻¹) :=
  (contDiff_const.add (contDiff_id.norm_sq ℝ)).inv (fun x => by positivity)

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear.GraphicalCurveShortening
end
end

section

open Filter
open scoped Topology InnerProductSpace ContDiff

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E]

noncomputable def graphDiffusionCoefficient (p : E) : ℝ := (1 + ‖p‖ ^ 2)⁻¹

theorem graphDiffusionCoefficient_pos (p : E) : 0 < graphDiffusionCoefficient p := by
  unfold graphDiffusionCoefficient
  positivity

theorem graphDiffusionCoefficient_le_one (p : E) : graphDiffusionCoefficient p ≤ 1 := by
  unfold graphDiffusionCoefficient
  exact (inv_le_one₀ (by positivity)).2 (by nlinarith [sq_nonneg ‖p‖])

variable [InnerProductSpace ℝ E]

private theorem graph_reaction_square_bound (p q r : E) {a : ℝ} (ha : 0 ≤ a) :
    -2 * a * ‖r‖ ^ 2 - 8 * a ^ 2 * ⟪p, q⟫_ℝ * ⟪q, r⟫_ℝ -
      4 * a ^ 2 * ‖q‖ ^ 2 * ⟪p, r⟫_ℝ +
      16 * a ^ 3 * ⟪p, q⟫_ℝ ^ 2 * ‖q‖ ^ 2 - 4 * a ^ 2 * ‖q‖ ^ 4 ≤
        -a * ‖r‖ ^ 2 + a ^ 2 * (52 * a * ‖p‖ ^ 2 - 4) * ‖q‖ ^ 4 := by
  have hsquare := mul_nonneg ha (real_inner_self_nonneg (x :=
    r + (4 * a * ⟪p, q⟫_ℝ) • q + (2 * a * ‖q‖ ^ 2) • p))
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hsquare
  have hcs := real_inner_mul_inner_self_le p q
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
  have hscaled := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 48 * a ^ 3 * ‖q‖ ^ 2)
  simp only [real_inner_comm] at hsquare hscaled ⊢
  linear_combination hscaled + hsquare

theorem graph_second_derivative_reaction_le (p q r : E) (hp : ‖p‖ ≤ 1 / 4) :
    let a := graphDiffusionCoefficient p;
    -2 * a * ‖r‖ ^ 2 - 8 * a ^ 2 * ⟪p, q⟫_ℝ * ⟪q, r⟫_ℝ -
      4 * a ^ 2 * ‖q‖ ^ 2 * ⟪p, r⟫_ℝ +
      16 * a ^ 3 * ⟪p, q⟫_ℝ ^ 2 * ‖q‖ ^ 2 - 4 * a ^ 2 * ‖q‖ ^ 4 ≤
        -(1 / 2 : ℝ) * ‖q‖ ^ 4 := by
  let a := graphDiffusionCoefficient p
  have ha : 0 < a := graphDiffusionCoefficient_pos p
  have ha1 : a ≤ 1 := graphDiffusionCoefficient_le_one p
  have hp2 : ‖p‖ ^ 2 ≤ 1 / 16 := by nlinarith [norm_nonneg p]
  have halower : (16 / 17 : ℝ) ≤ a := by
    dsimp [a, graphDiffusionCoefficient]
    rw [← one_div]
    apply (le_div_iff₀ (by positivity : 0 < 1 + ‖p‖ ^ 2)).2
    nlinarith only [hp2]
  have hneg : 52 * a * ‖p‖ ^ 2 - 4 ≤ -(3 / 4 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right ha1 (sq_nonneg ‖p‖)
    nlinarith only [hmul, hp2]
  have hcoef : a ^ 2 * (52 * a * ‖p‖ ^ 2 - 4) ≤ -(1 / 2 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hneg (sq_nonneg a)
    have hasq : (16 / 17 : ℝ) ^ 2 ≤ a ^ 2 := by nlinarith only [halower, sq_nonneg (a - 16 / 17)]
    nlinarith only [hmul, hasq]
  have hbound := graph_reaction_square_bound p q r ha.le
  have hscaled := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ ‖q‖ ^ 4)
  have hgrad : 0 ≤ a * ‖r‖ ^ 2 := by positivity
  exact hbound.trans (by nlinarith only [hscaled, hgrad])

theorem hasDerivAt_graphDiffusionCoefficient {p : ℝ → E} {q : E} {x : ℝ}
    (hp : HasDerivAt p q x) :
    HasDerivAt (fun y => graphDiffusionCoefficient (p y))
      (-2 * graphDiffusionCoefficient (p x) ^ 2 * ⟪p x, q⟫_ℝ) x := by
  have h := (hp.norm_sq.const_add 1).inv (by positivity : 1 + ‖p x‖ ^ 2 ≠ 0)
  convert h using 1 <;> first | rfl | (simp only [graphDiffusionCoefficient, div_eq_mul_inv, ← inv_pow]; ring)

theorem hasDerivAt_deriv_graphDiffusionCoefficient {p : ℝ → E} {x : ℝ}
    (hp : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ p y)
    (hp' : DifferentiableAt ℝ (deriv p) x) :
    HasDerivAt (deriv (fun y => graphDiffusionCoefficient (p y)))
      (8 * graphDiffusionCoefficient (p x) ^ 3 * ⟪p x, deriv p x⟫_ℝ ^ 2 -
        2 * graphDiffusionCoefficient (p x) ^ 2 *
          (‖deriv p x‖ ^ 2 + ⟪p x, deriv (deriv p) x⟫_ℝ)) x := by
  have heq : deriv (fun y => graphDiffusionCoefficient (p y)) =ᶠ[𝓝 x]
      fun y => -2 * graphDiffusionCoefficient (p y) ^ 2 * ⟪p y, deriv p y⟫_ℝ := by
    filter_upwards [hp] with y hy
    exact (hasDerivAt_graphDiffusionCoefficient hy.hasDerivAt).deriv
  have ha := hasDerivAt_graphDiffusionCoefficient hp.self_of_nhds.hasDerivAt
  have hi := hp.self_of_nhds.hasDerivAt.inner ℝ hp'.hasDerivAt
  have hd := (((ha.pow 2).const_mul (-2)).mul hi).congr_of_eventuallyEq heq
  rw [real_inner_self_eq_norm_sq] at hd
  simp only [Pi.pow_apply] at hd
  convert hd using 1
  ring

theorem graph_second_derivative_norm_sq_parabolic_eq {f : ℝ → ℝ → E} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (U ×ˢ V))
    (heq : ∀ x ∈ U, ∀ t ∈ V, deriv (fun s => f x s) t =
      graphDiffusionCoefficient (deriv (fun y => f y t) x) •
        deriv (deriv (fun y => f y t)) x)
    {x t : ℝ} (hx : x ∈ U) (ht : t ∈ V) :
    let p := fun y s => deriv (fun z => f z s) y;
    let q := fun y s => deriv (fun z => p z s) y;
    let r := deriv (fun y => q y t) x;
    let a := graphDiffusionCoefficient (p x t);
    deriv (fun s => ‖q x s‖ ^ 2) t - a * deriv (deriv (fun y => ‖q y t‖ ^ 2)) x =
      -2 * a * ‖r‖ ^ 2 - 8 * a ^ 2 * ⟪p x t, q x t⟫_ℝ * ⟪q x t, r⟫_ℝ -
        4 * a ^ 2 * ‖q x t‖ ^ 2 * ⟪p x t, r⟫_ℝ +
        16 * a ^ 3 * ⟪p x t, q x t⟫_ℝ ^ 2 * ‖q x t‖ ^ 2 -
          4 * a ^ 2 * ‖q x t‖ ^ 4 := by
  let p := fun y s => deriv (fun z => f z s) y
  let q := fun y s => deriv (fun z => p z s) y
  let a := fun y => graphDiffusionCoefficient (p y t)
  have hfat (y : ℝ) (hy : y ∈ U) : ContDiffAt ℝ ∞ (Function.uncurry f) (y, t) :=
    (hf (y, t) ⟨hy, ht⟩).contDiffAt ((hU.prod hV).mem_nhds ⟨hy, ht⟩)
  have hpat (y : ℝ) (hy : y ∈ U) : ContDiffAt ℝ ∞ (Function.uncurry p) (y, t) :=
    contDiffAt_deriv_fst (hfat y hy) (by simp)
  have hqat (y : ℝ) (hy : y ∈ U) : ContDiffAt ℝ ∞ (Function.uncurry q) (y, t) :=
    contDiffAt_deriv_fst (hpat y hy) (by simp)
  have hps (y : ℝ) (hy : y ∈ U) : ContDiffAt ℝ ∞ (fun z => p z t) y :=
    (hpat y hy).comp y (contDiffAt_id.prodMk contDiffAt_const)
  have hqs (y : ℝ) (hy : y ∈ U) : ContDiffAt ℝ ∞ (fun z => q z t) y :=
    (hqat y hy).comp y (contDiffAt_id.prodMk contDiffAt_const)
  have hpe : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z => p z t) y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hps y hy).differentiableAt (by simp)
  have hacd : ContDiffAt ℝ ∞ a x :=
    (contDiffAt_const.add ((hps x hx).norm_sq ℝ)).inv (by positivity : 1 + ‖p x t‖ ^ 2 ≠ 0)
  have hnorm := second_derivative_norm_sq_parabolic_eq (b := fun _ _ => (0 : E))
    (a := fun y s => graphDiffusionCoefficient (p y s)) hU hV hf
    (fun y hy s hs => by simpa only [add_zero] using heq y hy s hs) hx ht
    (hacd.of_le (by exact WithTop.coe_le_coe.mpr le_top)) contDiffAt_const
  have ha' := (hasDerivAt_graphDiffusionCoefficient hpe.self_of_nhds.hasDerivAt).deriv
  have ha'' := (hasDerivAt_deriv_graphDiffusionCoefficient hpe
    ((hqs x hx).differentiableAt (by simp))).deriv
  change deriv (fun s => ‖q x s‖ ^ 2) t - a x *
    deriv (deriv (fun y => ‖q y t‖ ^ 2)) x = _
  rw [hnorm]
  change deriv a x = -2 * a x ^ 2 * ⟪p x t, q x t⟫_ℝ at ha'
  change deriv (deriv a) x = 8 * a x ^ 3 * ⟪p x t, q x t⟫_ℝ ^ 2 -
    2 * a x ^ 2 * (‖q x t‖ ^ 2 + ⟪p x t, deriv (fun y => q y t) x⟫_ℝ) at ha''
  rw [ha', ha'']
  simp only [deriv_const', deriv_const, inner_zero_right, add_zero, mul_zero]
  dsimp [a, p, q]
  ring

theorem graph_second_derivative_norm_sq_parabolic_le {f : ℝ → ℝ → E} {U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (U ×ˢ V))
    (heq : ∀ x ∈ U, ∀ t ∈ V, deriv (fun s => f x s) t =
      graphDiffusionCoefficient (deriv (fun y => f y t) x) •
        deriv (deriv (fun y => f y t)) x)
    {x t : ℝ} (hx : x ∈ U) (ht : t ∈ V)
    (hp : ‖deriv (fun y => f y t) x‖ ≤ 1 / 4) :
    let q := fun y s => deriv (deriv (fun z => f z s)) y;
    deriv (fun s => ‖q x s‖ ^ 2) t -
      graphDiffusionCoefficient (deriv (fun y => f y t) x) *
        deriv (deriv (fun y => ‖q y t‖ ^ 2)) x ≤ -(1 / 2 : ℝ) * (‖q x t‖ ^ 2) ^ 2 := by
  dsimp only
  rw [graph_second_derivative_norm_sq_parabolic_eq hU hV hf heq hx ht]
  simpa only [← pow_mul] using
    graph_second_derivative_reaction_le (deriv (fun y => f y t) x)
      (deriv (deriv (fun y => f y t)) x)
      (deriv (deriv (deriv (fun y => f y t))) x) hp

theorem graph_second_derivative_interior_bound_on_closed_time_interval {f : ℝ → ℝ → E} {R T : ℝ}
    (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Set.Ioo (-R) R ×ˢ Set.Ioo 0 T))
    (hcont : ContinuousOn
      (fun p : ℝ × ℝ => ‖deriv (deriv (fun y => f y p.2)) p.1‖ ^ 2)
      (Set.Icc (-R) R ×ˢ Set.Icc 0 T))
    (heq : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      deriv (fun s => f x s) t = graphDiffusionCoefficient (deriv (fun y => f y t) x) •
        deriv (deriv (fun y => f y t)) x)
    (hp : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      ‖deriv (fun y => f y t) x‖ ≤ 1 / 4) :
    ∀ t ∈ Set.Ioc 0 T, ∀ x ∈ Set.Icc (-R / 2) (R / 2),
      ‖deriv (deriv (fun y => f y t)) x‖ ^ 2 ≤ 32 / (9 * t) + 128 / R ^ 2 := by
  let u := fun x t => ‖deriv (deriv (fun y => f y t)) x‖ ^ 2
  let a := fun x t => graphDiffusionCoefficient (deriv (fun y => f y t) x)
  have huat (x : ℝ) (hx : x ∈ Set.Ioo (-R) R) (t : ℝ) (ht : t ∈ Set.Ioo 0 T) :
      ContDiffAt ℝ ∞ (Function.uncurry u) (x, t) := by
    have hfat := (hf (x, t) ⟨hx, ht⟩).contDiffAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx, ht⟩)
    exact (contDiffAt_deriv_fst (m := ∞)
      (contDiffAt_deriv_fst (m := ∞) hfat (by simp)) (by simp)).norm_sq ℝ
  have hux (x : ℝ) (hx : x ∈ Set.Ioo (-R) R) (t : ℝ) (ht : t ∈ Set.Ioo 0 T) :
      ContDiffAt ℝ ∞ (fun y => u y t) x :=
    (huat x hx t ht).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hbound := quadratic_reaction_interior_upper_bound_on_closed_time_interval (u := u) (a := a)
    hR (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : 0 ≤ (1 : ℝ)) hcont
    (fun t ht x hx => ((hux x hx t ht).differentiableAt (by simp)).differentiableWithinAt)
    (fun t ht x hx => (((hux x hx t ht).derivWithin (m := ∞) (by simp)).differentiableAt
      (by simp)).differentiableWithinAt)
    (fun x hx t ht => ((huat x hx t ht).comp t
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
    (fun x _ t _ => ⟨(graphDiffusionCoefficient_pos _).le, graphDiffusionCoefficient_le_one _⟩)
    (fun x hx t ht => graph_second_derivative_norm_sq_parabolic_le
      isOpen_Ioo isOpen_Ioo hf heq hx ht (hp x hx t ht))
  intro t ht x hx
  convert hbound t ht x hx using 1
  field_simp
  ring

theorem graph_second_derivative_interior_bound {f : ℝ → ℝ → E} {R T : ℝ}
    (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Set.Ioo (-R) R ×ˢ Set.Ioo 0 T))
    (hcont : ContinuousOn
      (fun p : ℝ × ℝ => ‖deriv (deriv (fun y => f y p.2)) p.1‖ ^ 2)
      (Set.Icc (-R) R ×ˢ Set.Ico 0 T))
    (heq : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      deriv (fun s => f x s) t = graphDiffusionCoefficient (deriv (fun y => f y t) x) •
        deriv (deriv (fun y => f y t)) x)
    (hp : ∀ x ∈ Set.Ioo (-R) R, ∀ t ∈ Set.Ioo 0 T,
      ‖deriv (fun y => f y t) x‖ ≤ 1 / 4) :
    ∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Icc (-R / 2) (R / 2),
      ‖deriv (deriv (fun y => f y t)) x‖ ^ 2 ≤ 32 / (9 * t) + 128 / R ^ 2 := by
  intro t ht x hx
  have htime : Set.Ioo 0 t ⊆ Set.Ioo 0 T :=
    fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  have hbound := graph_second_derivative_interior_bound_on_closed_time_interval
    hR (hf.mono (fun p hp => ⟨hp.1, htime hp.2⟩))
    (hcont.mono (fun p hp => ⟨hp.1, hp.2.1, hp.2.2.trans_lt ht.2⟩))
    (fun y hy s hs => heq y hy s (htime hs))
    (fun y hy s hs => hp y hy s (htime hs))
  exact hbound t ⟨ht.1, le_rfl⟩ x hx

end DifferentialGeometry.Analysis.Parabolic
end


open scoped ContDiff

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E]

theorem graphDiffusionCoefficient_lower_bound {p : E} {R : ℝ} (hp : ‖p‖ ≤ R) :
    (1 + R ^ 2)⁻¹ ≤ graphDiffusionCoefficient p := by
  unfold graphDiffusionCoefficient
  apply (inv_le_inv₀ (by positivity) (by positivity)).2
  have hR : 0 ≤ R := (norm_nonneg p).trans hp
  nlinarith only [hp, norm_nonneg p, hR]

theorem graphDiffusionCoefficient_lipschitz :
    LipschitzWith 1 (graphDiffusionCoefficient (E := E)) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs,
    graphDiffusionCoefficient] using
    DifferentialGeometry.Analysis.Parabolic.QuasiLinear.GraphicalCurveShortening.norm_inv_one_add_norm_sq_sub_le p q

theorem graphDiffusionCoefficient_smul_sub_bound {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (p q : E) (r s : F) :
    ‖graphDiffusionCoefficient p • r - graphDiffusionCoefficient q • s‖ ≤
      ‖r - s‖ + ‖p - q‖ * ‖s‖ := by
  have heq : graphDiffusionCoefficient p • r - graphDiffusionCoefficient q • s =
      graphDiffusionCoefficient p • (r - s) +
        (graphDiffusionCoefficient p - graphDiffusionCoefficient q) • s := by
    simp only [smul_sub, sub_smul]
    abel
  rw [heq]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (graphDiffusionCoefficient_pos p)]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_right (graphDiffusionCoefficient_le_one p)
      (norm_nonneg (r - s))).trans_eq (one_mul _)
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg s)
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs, graphDiffusionCoefficient] using
      (graphDiffusionCoefficient_lipschitz (E := E)).dist_le_mul p q

theorem graphDiffusionCoefficient_sub_one_bound (p : E) :
    |graphDiffusionCoefficient p - 1| ≤ ‖p‖ ^ 2 := by
  have hpos : 0 < 1 + ‖p‖ ^ 2 := by positivity
  have heq : graphDiffusionCoefficient p - 1 = -(‖p‖ ^ 2 / (1 + ‖p‖ ^ 2)) := by
    dsimp [graphDiffusionCoefficient]
    field_simp
    ring
  rw [heq, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ hpos]
  nlinarith only [sq_nonneg (‖p‖ ^ 2)]

theorem graphDiffusionCoefficient_remainder_sub_bound {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (p q : E) (r s : F) :
    ‖(graphDiffusionCoefficient p - 1) • r - (graphDiffusionCoefficient q - 1) • s‖ ≤
      ‖p‖ ^ 2 * ‖r - s‖ + ‖p - q‖ * ‖s‖ := by
  have heq : (graphDiffusionCoefficient p - 1) • r -
      (graphDiffusionCoefficient q - 1) • s =
      (graphDiffusionCoefficient p - 1) • (r - s) +
        (graphDiffusionCoefficient p - graphDiffusionCoefficient q) • s := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [heq]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (graphDiffusionCoefficient_sub_one_bound p)
      (norm_nonneg (r - s))
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg s)
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs, graphDiffusionCoefficient] using
      (graphDiffusionCoefficient_lipschitz (E := E)).dist_le_mul p q

theorem contDiff_graphDiffusionCoefficient [InnerProductSpace ℝ E] :
    ContDiff ℝ ∞ (graphDiffusionCoefficient (E := E)) := by
  change ContDiff ℝ ∞ (fun x : E => (1 + ‖x‖ ^ 2)⁻¹)
  exact DifferentialGeometry.Analysis.Parabolic.QuasiLinear.GraphicalCurveShortening.contDiff_inv_one_add_norm_sq (E := E)

end DifferentialGeometry.Analysis.Parabolic

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E]

theorem graphDiffusionCoefficient_local_lipschitz {p q : E} :
    |graphDiffusionCoefficient p - graphDiffusionCoefficient q| ≤
      (‖p‖ + ‖q‖) * ‖p - q‖ := by
  have h := DifferentialGeometry.Analysis.Parabolic.QuasiLinear.GraphicalCurveShortening.abs_inv_one_add_sq_sub_le
    (norm_nonneg p) (norm_nonneg q)
  rw [show graphDiffusionCoefficient p = (1 + ‖p‖ ^ 2)⁻¹ by rfl,
    show graphDiffusionCoefficient q = (1 + ‖q‖ ^ 2)⁻¹ by rfl]
  exact h.trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le p q)
    (add_nonneg (norm_nonneg p) (norm_nonneg q)))

theorem graphDiffusionCoefficient_remainder_small_slope_bound {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p q : E} {R : ℝ}
    (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) (r s : F) :
    ‖(graphDiffusionCoefficient p - 1) • r - (graphDiffusionCoefficient q - 1) • s‖ ≤
      R ^ 2 * ‖r - s‖ + (2 * R) * ‖p - q‖ * ‖s‖ := by
  have hR : 0 ≤ R := (norm_nonneg p).trans hp
  have heq : (graphDiffusionCoefficient p - 1) • r -
      (graphDiffusionCoefficient q - 1) • s =
      (graphDiffusionCoefficient p - 1) • (r - s) +
        (graphDiffusionCoefficient p - graphDiffusionCoefficient q) • s := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [heq]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg (r - s))
    apply (graphDiffusionCoefficient_sub_one_bound p).trans
    nlinarith only [hp, norm_nonneg p, hR]
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg s)
    apply graphDiffusionCoefficient_local_lipschitz.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg (p - q))
    linarith

end DifferentialGeometry.Analysis.Parabolic

open scoped InnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem graphDiffusionCoefficient_deriv_sub_bound (p q v w : E) :
    |(-2 * graphDiffusionCoefficient p ^ 2 * ⟪p, v⟫_ℝ) -
      (-2 * graphDiffusionCoefficient q ^ 2 * ⟪q, w⟫_ℝ)| ≤
      2 * ‖p‖ * ‖v - w‖ +
        (2 + 4 * (‖p‖ + ‖q‖) * ‖q‖) * ‖p - q‖ * ‖w‖ := by
  let a := graphDiffusionCoefficient p
  let b := graphDiffusionCoefficient q
  have ha : 0 ≤ a := (graphDiffusionCoefficient_pos p).le
  have hb : 0 ≤ b := (graphDiffusionCoefficient_pos q).le
  have ha1 : a ≤ 1 := graphDiffusionCoefficient_le_one p
  have hb1 : b ≤ 1 := graphDiffusionCoefficient_le_one q
  have hinner_vw : |⟪p, v - w⟫_ℝ| ≤ ‖p‖ * ‖v - w‖ := by
    simpa only [Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) p (v - w))
  have hinner_pq : |⟪p - q, w⟫_ℝ| ≤ ‖p - q‖ * ‖w‖ := by
    simpa only [Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) (p - q) w)
  have hinner_qw : |⟪q, w⟫_ℝ| ≤ ‖q‖ * ‖w‖ := by
    simpa only [Real.norm_eq_abs] using (norm_inner_le_norm (𝕜 := ℝ) q w)
  have hab : |a - b| ≤ (‖p‖ + ‖q‖) * ‖p - q‖ := by
    simpa only [a, b] using graphDiffusionCoefficient_local_lipschitz (p := p) (q := q)
  have habsq : |a ^ 2 - b ^ 2| ≤
      2 * (‖p‖ + ‖q‖) * ‖p - q‖ := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul,
      abs_of_nonneg (add_nonneg ha hb)]
    calc
      |a - b| * (a + b) ≤
          ((‖p‖ + ‖q‖) * ‖p - q‖) * 2 := by
            exact mul_le_mul hab (by linarith) (add_nonneg ha hb) (by positivity)
      _ = 2 * (‖p‖ + ‖q‖) * ‖p - q‖ := by ring
  have hsplit :
      (-2 * a ^ 2 * ⟪p, v⟫_ℝ) - (-2 * b ^ 2 * ⟪q, w⟫_ℝ) =
        (-2 * a ^ 2 * ⟪p, v - w⟫_ℝ) +
          (-2 * a ^ 2 * ⟪p - q, w⟫_ℝ) +
          (-2 * (a ^ 2 - b ^ 2) * ⟪q, w⟫_ℝ) := by
    rw [inner_sub_right, inner_sub_left]
    ring
  have hAsq : a ^ 2 ≤ 1 := by nlinarith
  have hA : 2 * a ^ 2 * |⟪p, v - w⟫_ℝ| ≤ 2 * ‖p‖ * ‖v - w‖ := by
    calc
      _ ≤ 2 * a ^ 2 * (‖p‖ * ‖v - w‖) :=
        mul_le_mul_of_nonneg_left hinner_vw (by positivity)
      _ ≤ 2 * 1 * (‖p‖ * ‖v - w‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAsq (by norm_num))
          (by positivity)
      _ = _ := by ring
  have hB : 2 * a ^ 2 * |⟪p - q, w⟫_ℝ| ≤ 2 * ‖p - q‖ * ‖w‖ := by
    calc
      _ ≤ 2 * a ^ 2 * (‖p - q‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left hinner_pq (by positivity)
      _ ≤ 2 * 1 * (‖p - q‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAsq (by norm_num))
          (by positivity)
      _ = _ := by ring
  have hC : 2 * |a ^ 2 - b ^ 2| * |⟪q, w⟫_ℝ| ≤
      4 * (‖p‖ + ‖q‖) * ‖q‖ * ‖p - q‖ * ‖w‖ := by
    calc
      _ ≤ 2 * |a ^ 2 - b ^ 2| * (‖q‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left hinner_qw (by positivity)
      _ ≤ 2 * (2 * (‖p‖ + ‖q‖) * ‖p - q‖) * (‖q‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habsq (by norm_num))
          (by positivity)
      _ = _ := by ring
  rw [show graphDiffusionCoefficient p = a by rfl,
      show graphDiffusionCoefficient q = b by rfl, hsplit]
  calc
    _ ≤ |(-2 * a ^ 2 * ⟪p, v - w⟫_ℝ)| +
        |(-2 * a ^ 2 * ⟪p - q, w⟫_ℝ)| +
        |(-2 * (a ^ 2 - b ^ 2) * ⟪q, w⟫_ℝ)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = 2 * a ^ 2 * |⟪p, v - w⟫_ℝ| +
        2 * a ^ 2 * |⟪p - q, w⟫_ℝ| +
        2 * |a ^ 2 - b ^ 2| * |⟪q, w⟫_ℝ| := by
          simp only [abs_mul, abs_of_nonneg (sq_nonneg a)]
          norm_num
    _ ≤ _ := by nlinarith only [hA, hB, hC]

theorem graphDiffusionCoefficient_deriv_sub_bound_of_norm_le {p q : E} {R : ℝ}
    (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) (v w : E) :
    |(-2 * graphDiffusionCoefficient p ^ 2 * ⟪p, v⟫_ℝ) -
      (-2 * graphDiffusionCoefficient q ^ 2 * ⟪q, w⟫_ℝ)| ≤
      2 * ‖p‖ * ‖v - w‖ + (2 + 8 * R ^ 2) * ‖p - q‖ * ‖w‖ := by
  have hR : 0 ≤ R := (norm_nonneg p).trans hp
  refine (graphDiffusionCoefficient_deriv_sub_bound p q v w).trans ?_
  have h : (‖p‖ + ‖q‖) * ‖q‖ ≤ 2 * R ^ 2 := by
    have hsum : ‖p‖ + ‖q‖ ≤ 2 * R := by linarith
    have hmul := mul_le_mul hsum hq (norm_nonneg q) (by positivity : 0 ≤ 2 * R)
    nlinarith only [hmul]
  have hcoef : 2 + 4 * (‖p‖ + ‖q‖) * ‖q‖ ≤ 2 + 8 * R ^ 2 := by nlinarith only [h]
  have hnonneg : 0 ≤ ‖p - q‖ * ‖w‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_right hcoef hnonneg]

end DifferentialGeometry.Analysis.Parabolic

namespace DifferentialGeometry.Analysis.Parabolic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasDerivAt_graphDiffusionCoefficient_remainder
    {p : ℝ → E} {q : ℝ → F} {x : ℝ} {p' : E} {q' : F}
    (hp : HasDerivAt p p' x) (hq : HasDerivAt q q' x) :
    HasDerivAt (fun y => (graphDiffusionCoefficient (p y) - 1) • q y)
      ((graphDiffusionCoefficient (p x) - 1) • q' +
        (-2 * graphDiffusionCoefficient (p x) ^ 2 * ⟪p x, p'⟫_ℝ) • q x) x :=
  ((hasDerivAt_graphDiffusionCoefficient hp).sub_const 1).smul hq

theorem graphDiffusionCoefficient_derivative_bound (p p' : E) :
    |(-2 * graphDiffusionCoefficient p ^ 2 * ⟪p, p'⟫_ℝ)| ≤
      2 * ‖p‖ * ‖p'‖ := by
  have ha0 : 0 ≤ graphDiffusionCoefficient p := (graphDiffusionCoefficient_pos p).le
  have ha1 : graphDiffusionCoefficient p ≤ 1 := graphDiffusionCoefficient_le_one p
  have hasq : graphDiffusionCoefficient p ^ 2 ≤ 1 := by nlinarith
  calc
    |(-2 * graphDiffusionCoefficient p ^ 2 * ⟪p, p'⟫_ℝ)| =
        2 * graphDiffusionCoefficient p ^ 2 * |⟪p, p'⟫_ℝ| := by
      simp only [abs_mul, abs_pow, sq_abs]
      norm_num
    _ ≤ 2 * 1 * (‖p‖ * ‖p'‖) := by
      gcongr
      exact abs_real_inner_le_norm p p'
    _ = 2 * ‖p‖ * ‖p'‖ := by ring

theorem graphDiffusionCoefficient_remainder_derivative_bound (p p' : E) (q q' : F) :
    ‖(graphDiffusionCoefficient p - 1) • q' +
        (-2 * graphDiffusionCoefficient p ^ 2 * ⟪p, p'⟫_ℝ) • q‖ ≤
      ‖p‖ ^ 2 * ‖q'‖ + 2 * ‖p‖ * ‖p'‖ * ‖q‖ := by
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (graphDiffusionCoefficient_sub_one_bound p) (norm_nonneg q'))
    (mul_le_mul_of_nonneg_right (graphDiffusionCoefficient_derivative_bound p p') (norm_nonneg q))

theorem norm_deriv_graphDiffusionCoefficient_remainder_le
    {p : ℝ → E} {q : ℝ → F} {x : ℝ}
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) :
    ‖deriv (fun y => (graphDiffusionCoefficient (p y) - 1) • q y) x‖ ≤
      ‖p x‖ ^ 2 * ‖deriv q x‖ + 2 * ‖p x‖ * ‖deriv p x‖ * ‖q x‖ := by
  rw [(hasDerivAt_graphDiffusionCoefficient_remainder hp.hasDerivAt hq.hasDerivAt).deriv]
  exact graphDiffusionCoefficient_remainder_derivative_bound _ _ _ _

end DifferentialGeometry.Analysis.Parabolic

namespace DifferentialGeometry.Analysis.Parabolic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem graphDiffusionCoefficient_derivative_smul_sub_bound (p q u v : E) (r s : F) :
    ‖(-2 * graphDiffusionCoefficient p ^ 2 * ⟪p, u⟫_ℝ) • r -
        (-2 * graphDiffusionCoefficient q ^ 2 * ⟪q, v⟫_ℝ) • s‖ ≤
      2 * ‖p‖ * ‖u‖ * ‖r - s‖ +
        (2 * ‖p‖ * ‖u - v‖ +
          (2 + 4 * (‖p‖ + ‖q‖) * ‖q‖) * ‖p - q‖ * ‖v‖) * ‖s‖ := by
  let bp := -2 * graphDiffusionCoefficient p ^ 2 * ⟪p, u⟫_ℝ
  let bq := -2 * graphDiffusionCoefficient q ^ 2 * ⟪q, v⟫_ℝ
  change ‖bp • r - bq • s‖ ≤ _
  have heq : bp • r - bq • s = bp • (r - s) + (bp - bq) • s := by
    simp only [smul_sub, sub_smul]
    abel
  rw [heq]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (graphDiffusionCoefficient_derivative_bound p u)
      (norm_nonneg (r - s)))
    (mul_le_mul_of_nonneg_right (graphDiffusionCoefficient_deriv_sub_bound p q u v)
      (norm_nonneg s))

theorem graphDiffusionCoefficient_remainder_derivative_sub_bound
    {p q : E} {R : ℝ} (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R)
    (u v : E) (r s r' s' : F) :
    ‖((graphDiffusionCoefficient p - 1) • r' +
        (-2 * graphDiffusionCoefficient p ^ 2 * ⟪p, u⟫_ℝ) • r) -
      ((graphDiffusionCoefficient q - 1) • s' +
        (-2 * graphDiffusionCoefficient q ^ 2 * ⟪q, v⟫_ℝ) • s)‖ ≤
      R ^ 2 * ‖r' - s'‖ + (2 * R) * ‖p - q‖ * ‖s'‖ +
        2 * ‖p‖ * ‖u‖ * ‖r - s‖ +
        (2 * ‖p‖ * ‖u - v‖ +
          (2 + 4 * (‖p‖ + ‖q‖) * ‖q‖) * ‖p - q‖ * ‖v‖) * ‖s‖ := by
  rw [show ((graphDiffusionCoefficient p - 1) • r' +
      (-2 * graphDiffusionCoefficient p ^ 2 * ⟪p, u⟫_ℝ) • r) -
      ((graphDiffusionCoefficient q - 1) • s' +
        (-2 * graphDiffusionCoefficient q ^ 2 * ⟪q, v⟫_ℝ) • s) =
      ((graphDiffusionCoefficient p - 1) • r' -
        (graphDiffusionCoefficient q - 1) • s') +
      ((-2 * graphDiffusionCoefficient p ^ 2 * ⟪p, u⟫_ℝ) • r -
        (-2 * graphDiffusionCoefficient q ^ 2 * ⟪q, v⟫_ℝ) • s) by abel]
  have h := add_le_add
    (graphDiffusionCoefficient_remainder_small_slope_bound hp hq r' s')
    (graphDiffusionCoefficient_derivative_smul_sub_bound p q u v r s)
  exact (norm_add_le _ _).trans (by simpa only [add_assoc] using h)

theorem norm_deriv_graphDiffusionCoefficient_remainder_sub_le
    {p q : ℝ → E} {r s : ℝ → F} {x R : ℝ}
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x)
    (hr : DifferentiableAt ℝ r x) (hs : DifferentiableAt ℝ s x)
    (hpR : ‖p x‖ ≤ R) (hqR : ‖q x‖ ≤ R) :
    ‖deriv (fun y => (graphDiffusionCoefficient (p y) - 1) • r y) x -
        deriv (fun y => (graphDiffusionCoefficient (q y) - 1) • s y) x‖ ≤
      R ^ 2 * ‖deriv r x - deriv s x‖ + (2 * R) * ‖p x - q x‖ * ‖deriv s x‖ +
        2 * ‖p x‖ * ‖deriv p x‖ * ‖r x - s x‖ +
        (2 * ‖p x‖ * ‖deriv p x - deriv q x‖ +
          (2 + 4 * (‖p x‖ + ‖q x‖) * ‖q x‖) * ‖p x - q x‖ * ‖deriv q x‖) * ‖s x‖ := by
  rw [(hasDerivAt_graphDiffusionCoefficient_remainder hp.hasDerivAt hr.hasDerivAt).deriv,
    (hasDerivAt_graphDiffusionCoefficient_remainder hq.hasDerivAt hs.hasDerivAt).deriv]
  exact graphDiffusionCoefficient_remainder_derivative_sub_bound hpR hqR _ _ _ _ _ _

end DifferentialGeometry.Analysis.Parabolic

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem deriv_graphDiffusionCoefficient_sub_bound {p q : ℝ → E} {R x : ℝ}
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x)
    (hpR : ‖p x‖ ≤ R) (hqR : ‖q x‖ ≤ R) :
    |deriv (fun y => graphDiffusionCoefficient (p y) - graphDiffusionCoefficient (q y)) x| ≤
      (2 * R) * ‖deriv p x - deriv q x‖ +
        (2 + 8 * R ^ 2) * ‖p x - q x‖ * ‖deriv q x‖ := by
  have hd := ((hasDerivAt_graphDiffusionCoefficient hp.hasDerivAt).sub
    (hasDerivAt_graphDiffusionCoefficient hq.hasDerivAt)).deriv
  change deriv (fun y => graphDiffusionCoefficient (p y) - graphDiffusionCoefficient (q y)) x = _ at hd
  rw [hd]
  refine (graphDiffusionCoefficient_deriv_sub_bound_of_norm_le hpR hqR _ _).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpR (by norm_num)) (norm_nonneg _)) le_rfl

end DifferentialGeometry.Analysis.Parabolic

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem graphDiffusionCoefficient_remainder_second_deriv_bound
    {f : ℝ → E} {x : ℝ}
    (hdf : DifferentiableAt ℝ (deriv f) x)
    (hddf : DifferentiableAt ℝ (deriv (deriv f)) x) :
    ‖deriv (fun y => (graphDiffusionCoefficient (deriv f y) - 1) •
      deriv (deriv f) y) x‖ ≤
      2 * ‖deriv f x‖ * ‖deriv (deriv f) x‖ ^ 2 +
        ‖deriv f x‖ ^ 2 * ‖deriv (deriv (deriv f)) x‖ := by
  simpa only [pow_two, mul_assoc, add_comm] using
    norm_deriv_graphDiffusionCoefficient_remainder_le hdf hddf

end DifferentialGeometry.Analysis.Parabolic
