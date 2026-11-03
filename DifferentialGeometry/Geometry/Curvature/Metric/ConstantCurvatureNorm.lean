module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

private theorem sum_sq_constant_curvature_coefficients
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] (κ : ℝ) :
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      (κ * ((if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0) -
        (if i = k then 1 else 0) * (if j = l then 1 else 0))) ^ 2) =
      2 * (Fintype.card Idx : ℝ) * ((Fintype.card Idx : ℝ) - 1) * κ ^ 2 := by
  have hterm (i j k l : Idx) :
      (κ * ((if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0) -
        (if i = k then 1 else 0) * (if j = l then 1 else 0))) ^ 2 =
      (if j = k then if i = l then κ ^ 2 else 0 else 0) +
        (if i = k then if j = l then κ ^ 2 else 0 else 0) -
        (if i = j then if j = k then if k = l then 2 * κ ^ 2 else 0 else 0 else 0) := by
    by_cases hij : i = j
    · subst j
      by_cases hik : i = k <;> by_cases hil : i = l <;> simp_all
      ring
    · by_cases hik : i = k
      · subst k
        by_cases hjl : j = l <;> simp_all [eq_comm]
      · by_cases hjk : j = k
        · subst k
          by_cases hil : i = l <;> simp_all
        · simp [hij, hik, hjk]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp [Finset.sum_ite_irrel]
  ring

theorem normSq_eq_of_constant_curvature
    {V Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (κ : ℝ) (B : V → V → ℝ) (R : V → V → V → V → ℝ)
    (hR : ∀ x y z w, R x y z w =
      κ * (B x w * B y z - B x z * B y w))
    (b : Idx → V)
    (hB : ∀ i j : Idx, B (b i) (b j) = if i = j then 1 else 0) :
    ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      (R (b i) (b j) (b k) (b l)) ^ 2 =
        2 * (Fintype.card Idx : ℝ) * ((Fintype.card Idx : ℝ) - 1) * κ ^ 2 := by
  classical
  calc
    (∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
      (R (b i) (b j) (b k) (b l)) ^ 2) =
        ∑ i : Idx, ∑ j : Idx, ∑ k : Idx, ∑ l : Idx,
          (κ * ((if i = l then (1 : ℝ) else 0) * (if j = k then 1 else 0) -
            (if i = k then 1 else 0) * (if j = l then 1 else 0))) ^ 2 := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))))
      rw [hR, hB i l, hB j k, hB i k, hB j l]
    _ = 2 * (Fintype.card Idx : ℝ) * ((Fintype.card Idx : ℝ) - 1) * κ ^ 2 :=
      sum_sq_constant_curvature_coefficients (Idx := Idx) κ

end Curvature
end Geometry
end DifferentialGeometry
