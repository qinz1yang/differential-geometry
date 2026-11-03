module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

open scoped BigOperators

theorem sq_sum_smul_le_sum_sq_mul_sum_sq
    {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {ι : Type*} (L : X →ₗ[ℝ] ℝ)
    (t : Finset ι) (c : ι → ℝ) (a : ι → X) :
    (L (∑ i ∈ t, c i • a i)) ^ 2 ≤
      (∑ i ∈ t, c i ^ 2) * ∑ i ∈ t, (L (a i)) ^ 2 := by
  classical
  have hL : L (∑ i ∈ t, c i • a i) = ∑ i ∈ t, c i * L (a i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [map_smul, smul_eq_mul])
  rw [hL]
  exact Finset.sum_mul_sq_le_sq_mul_sq t c (fun i => L (a i))

theorem sq_apply_le_mul_sum_sq_of_expand
    {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {κ σ : Type*} [Fintype κ] [Fintype σ]
    (F : X → ℝ) (L : κ → X →ₗ[ℝ] ℝ)
    (hF : ∀ S : X, F S = ∑ k, (L k S) ^ 2)
    (R : X →ₗ[ℝ] X) {d : σ → X} {cT : σ → ℝ} {T : X}
    (hT : T = ∑ p, cT p • d p) :
    F (R T) ≤ (∑ p, cT p ^ 2) * ∑ p, F (R (d p)) := by
  classical
  have hRT : R T = ∑ p, cT p • R (d p) := by
    rw [hT, map_sum]
    exact Finset.sum_congr rfl (fun p _ => by rw [map_smul])
  have hterm : ∀ k, (L k (R T)) ^ 2 ≤
      (∑ p, cT p ^ 2) * ∑ p, (L k (R (d p))) ^ 2 := by
    intro k
    rw [hRT]
    exact sq_sum_smul_le_sum_sq_mul_sum_sq (L k) Finset.univ cT (fun p => R (d p))
  calc
    F (R T) = ∑ k, (L k (R T)) ^ 2 := hF (R T)
    _ ≤ ∑ k, (∑ p, cT p ^ 2) * ∑ p, (L k (R (d p))) ^ 2 :=
      Finset.sum_le_sum (fun k _ => hterm k)
    _ = (∑ p, cT p ^ 2) * ∑ k, ∑ p, (L k (R (d p))) ^ 2 := by
      rw [Finset.mul_sum]
    _ = (∑ p, cT p ^ 2) * ∑ p, ∑ k, (L k (R (d p))) ^ 2 := by
      rw [Finset.sum_comm]
    _ = (∑ p, cT p ^ 2) * ∑ p, F (R (d p)) := by
      congr 1
      exact Finset.sum_congr rfl (fun p _ => (hF (R (d p))).symm)

theorem sum_sum_sq_apply_le_mul_sum_sq_of_expand
    {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {ι κ σ : Type*} [Fintype ι] [Fintype κ] [Fintype σ]
    (F : X → ℝ) (L : κ → X →ₗ[ℝ] ℝ)
    (hF : ∀ S : X, F S = ∑ k, (L k S) ^ 2)
    (R : ι → ι → X →ₗ[ℝ] X) {d : σ → X} {cT : σ → ℝ} {T : X}
    (hT : T = ∑ p, cT p • d p) (hParseval : (∑ p, cT p ^ 2) = F T) :
    ∑ i, ∑ j, F (R i j T) ≤
      (∑ i, ∑ j, ∑ p, F (R i j (d p))) * F T := by
  classical
  have hpair : ∀ i j, F (R i j T) ≤
      (∑ p, cT p ^ 2) * ∑ p, F (R i j (d p)) :=
    fun i j => sq_apply_le_mul_sum_sq_of_expand F L hF (R i j) hT
  calc
    ∑ i, ∑ j, F (R i j T)
        ≤ ∑ i, ∑ j, (∑ p, cT p ^ 2) * ∑ p, F (R i j (d p)) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpair i j))
    _ = (∑ p, cT p ^ 2) * ∑ i, ∑ j, ∑ p, F (R i j (d p)) := by
      simp only [Finset.mul_sum]
    _ = (∑ i, ∑ j, ∑ p, F (R i j (d p))) * F T := by
      rw [hParseval]
      ring

theorem sum_sum_sq_apply_le_mul_sum_sum_sq_of_expand
    {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {ι κ σ₁ σ₂ : Type*} [Fintype ι] [Fintype κ] [Fintype σ₁] [Fintype σ₂]
    (F : X → ℝ) (L : κ → X →ₗ[ℝ] ℝ)
    (hF : ∀ S : X, F S = ∑ k, (L k S) ^ 2)
    (R : ι → ι → X →ₗ[ℝ] X) {d : σ₁ → σ₂ → X} {cT : σ₁ → σ₂ → ℝ} {T : X}
    (hT : T = ∑ a, ∑ b, cT a b • d a b)
    (hParseval : (∑ a, ∑ b, cT a b ^ 2) = F T) :
    ∑ i, ∑ j, F (R i j T) ≤
      (∑ i, ∑ j, ∑ a, ∑ b, F (R i j (d a b))) * F T := by
  let d' : σ₁ × σ₂ → X := fun p => d p.1 p.2
  let cT' : σ₁ × σ₂ → ℝ := fun p => cT p.1 p.2
  have hT' : T = ∑ p : σ₁ × σ₂, cT' p • d' p := by
    rw [hT, ← Fintype.sum_prod_type' (f := fun a b => cT a b • d a b)]
  have hParse' : (∑ p : σ₁ × σ₂, cT' p ^ 2) = F T := by
    rw [← hParseval]
    exact Fintype.sum_prod_type' (f := fun a b => cT a b ^ 2)
  have h := sum_sum_sq_apply_le_mul_sum_sq_of_expand F L hF R hT' hParse'
  simpa only [Fintype.sum_prod_type, d', cT'] using h

theorem norm_sum_smul_sq_le_sum_sq_mul_sum_norm_sq
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {ι : Type*} [Fintype ι] (c : ι → ℝ) (a : ι → U) :
    ‖∑ i, c i • a i‖ ^ 2 ≤ (∑ i, c i ^ 2) * ∑ i, ‖a i‖ ^ 2 := by
  have h1 : ‖∑ i, c i • a i‖ ≤ ∑ i, |c i| * ‖a i‖ := by
    calc
      ‖∑ i, c i • a i‖ ≤ ∑ i, ‖c i • a i‖ := norm_sum_le Finset.univ (fun i => c i • a i)
      _ = ∑ i, |c i| * ‖a i‖ := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [norm_smul, Real.norm_eq_abs]
  have h2 : 0 ≤ ∑ i, |c i| * ‖a i‖ :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |c i|) (fun i => ‖a i‖)
  have h4 : (∑ i, |c i| ^ 2) = ∑ i, c i ^ 2 := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [sq_abs]
  rw [h4] at h3
  have h6 : ‖∑ i, c i • a i‖ ^ 2 ≤ (∑ i, |c i| * ‖a i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact h6.trans h3

end DifferentialGeometry.Analysis

namespace ContinuousLinearMap

open scoped BigOperators

theorem sum_smul_apply_apply_of_expand
    {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (B : V →L[ℝ] V →L[ℝ] W →L[ℝ] U) {ι : Type*} [Fintype ι] (e : ι → V) (c d : ι → ℝ)
    {v w : V} (hv : v = ∑ i, c i • e i) (hw : w = ∑ i, d i • e i) :
    B v w = ∑ i, ∑ j, (c i * d j) • B (e i) (e j) := by
  have h1 : B v = ∑ i, c i • B (e i) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [map_smul])
  have h2 : B v w = ∑ i, c i • (B (e i) w) := by
    rw [h1, sum_apply]
    exact Finset.sum_congr rfl (fun i _ => by rw [smul_apply])
  have h3 : ∀ i, B (e i) w = ∑ j, d j • B (e i) (e j) := by
    intro i
    conv_lhs => rw [hw]
    rw [map_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [map_smul])
  rw [h2]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [h3 i, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [smul_smul])

theorem norm_sq_apply_apply_le_sum
    {V W U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (B : V →L[ℝ] V →L[ℝ] W →L[ℝ] U) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (v w : V) (T : W) :
    ‖B v w T‖ ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 * ∑ i, ∑ j, ‖B (b i) (b j) T‖ ^ 2 := by
  have hv : v = ∑ i, inner ℝ (b i) v • b i := (b.sum_repr' v).symm
  have hw : w = ∑ i, inner ℝ (b i) w • b i := (b.sum_repr' w).symm
  have hexp : B v w = ∑ i, ∑ j, (inner ℝ (b i) v * inner ℝ (b j) w) • B (b i) (b j) :=
    sum_smul_apply_apply_of_expand B b (fun i => inner ℝ (b i) v)
      (fun i => inner ℝ (b i) w) hv hw
  have hexpT : B v w T =
      ∑ p : ι × ι, (inner ℝ (b p.1) v * inner ℝ (b p.2) w) • B (b p.1) (b p.2) T := by
    rw [hexp, Fintype.sum_prod_type]
    simp [sum_apply, smul_apply]
  rw [hexpT]
  refine (DifferentialGeometry.Analysis.norm_sum_smul_sq_le_sum_sq_mul_sum_norm_sq
    (fun p : ι × ι => inner ℝ (b p.1) v * inner ℝ (b p.2) w)
    (fun p : ι × ι => B (b p.1) (b p.2) T)).trans ?_
  have hcoef : (∑ p : ι × ι, (inner ℝ (b p.1) v * inner ℝ (b p.2) w) ^ 2) =
      ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [mul_pow]
    rw [← Finset.sum_mul_sum, b.sum_sq_inner_right, b.sum_sq_inner_right]
  rw [hcoef]
  have hrhs : (∑ p : ι × ι, ‖B (b p.1) (b p.2) T‖ ^ 2) =
      ∑ i, ∑ j, ‖B (b i) (b j) T‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
  rw [hrhs]

end ContinuousLinearMap
