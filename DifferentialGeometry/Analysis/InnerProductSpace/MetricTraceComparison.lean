module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Basis.Defs

@[expose] public section

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry.Analysis.InnerProductSpace

theorem abs_metricTrace_le_of_inner_le {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι] (g h : V → V → ℝ) (basis : Module.Basis ι ℝ V) {C N : ℝ}
    (hh_nonneg : ∀ v : V, 0 ≤ h v v)
    (hC : ∀ v : V, h v v ≤ C * g v v)
    (hON : ∀ i j : ι, g (basis i) (basis j) = if i = j then 1 else 0)
    (T : (Fin 2 → V) → ℝ)
    (hT : ∀ v : Fin 2 → V,
      |T v| ≤ Real.sqrt N * ∏ a : Fin 2, Real.sqrt (h (v a) (v a))) :
    |∑ i : ι, T (fun _ => basis i)| ≤ (Fintype.card ι : ℝ) * C * Real.sqrt N := by
  have hdiag (i : ι) : |T (fun _ => basis i)| ≤ C * Real.sqrt N := by
    have hbound := hT (fun _ => basis i)
    have hprod : (∏ a : Fin 2, Real.sqrt (h (basis i) (basis i))) =
        h (basis i) (basis i) := by
      simp [Real.sq_sqrt (hh_nonneg (basis i))]
    have hlen : h (basis i) (basis i) ≤ C := by
      have h := hC (basis i)
      simpa [hON i i] using h
    calc
      |T (fun _ => basis i)| ≤ Real.sqrt N * h (basis i) (basis i) := by
        simpa [hprod] using hbound
      _ ≤ Real.sqrt N * C := mul_le_mul_of_nonneg_left hlen (Real.sqrt_nonneg N)
      _ = C * Real.sqrt N := by ring
  calc
    |∑ i : ι, T (fun _ => basis i)| ≤ ∑ i : ι, |T (fun _ => basis i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, C * Real.sqrt N := Finset.sum_le_sum fun i _ => hdiag i
    _ = (Fintype.card ι : ℝ) * C * Real.sqrt N := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end DifferentialGeometry.Analysis.InnerProductSpace
