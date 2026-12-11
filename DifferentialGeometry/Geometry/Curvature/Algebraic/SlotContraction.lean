module

public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Geometry.Metric.QuadraticBounds.FiniteArrayNorm

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.TensorField.Coordinates
open scoped Manifold ContDiff BigOperators

theorem compNormSqMulti_le_card {Idx : Type*} [Fintype Idx] {r : ℕ}
    (f : (Fin r → Idx) → Real) (B : Real) (hB : ∀ m : Fin r → Idx, |f m| ≤ B) :
    compNormSqMulti f ≤ (Fintype.card (Fin r → Idx) : Real) * B ^ 2 := by
  have hsq : ∀ m : Fin r → Idx, (f m) ^ 2 ≤ B ^ 2 := by
    intro m
    obtain ⟨hl, hr⟩ := abs_le.mp (hB m)
    exact sq_le_sq' hl hr
  calc compNormSqMulti f = ∑ _m : Fin r → Idx, (f _m) ^ 2 := rfl
    _ ≤ ∑ _m : Fin r → Idx, B ^ 2 := Finset.sum_le_sum fun m _ => hsq m
    _ = (Fintype.card (Fin r → Idx) : Real) * B ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem correction_sum_swap_reindex {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {x₀ : M}
    (α : TensorField.Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 6 x₀)
    (S : Fin 6 → TangentSpace I x₀) (D : Fin 6 → TangentSpace I x₀) :
    (∑ q : Fin 6,
        α (Function.update (fun r : Fin 6 => S (Equiv.swap (0 : Fin 6) 1 r)) q
          (D (Equiv.swap (0 : Fin 6) 1 q)))) =
      ∑ q : Fin 6,
        α (Function.update S q (D q) ∘ Equiv.swap (0 : Fin 6) 1) := by
  classical
  set σ : Equiv.Perm (Fin 6) := Equiv.swap (0 : Fin 6) 1 with hσ
  rw [← Equiv.sum_comp σ
        (fun q : Fin 6 =>
          α (Function.update (fun r : Fin 6 => S (σ r)) q (D (σ q))))]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hσσ : σ (σ q) = q := by rw [hσ]; exact Equiv.swap_apply_self _ _ q
  rw [hσσ]
  congr 1
  have hinj : Function.Injective σ := σ.injective
  have hupd :
      Function.update S (σ (σ q)) (D q) ∘ σ =
        Function.update (S ∘ σ) (σ q) (D q) :=
    Function.update_comp_eq_of_injective S hinj (σ q) (D q)
  rw [hσσ] at hupd
  exact hupd.symm

theorem reaction_contract_le {k : ℕ} {Idx : Type*} [Fintype Idx]
    (level resid : (Fin (4 + k) → Idx) → Real) (ric : Idx → Idx → Real)
    (w : ℕ → Real)
    (hlevel : compNormSqMulti level ≤ w k)
    (hRic : ∀ p q : Idx, |ric p q| ≤ (Fintype.card Idx : Real) * Real.sqrt (w 0))
    (Cres : Real) (hCres : 0 ≤ Cres)
    (hresid : ∀ m : Fin (4 + k) → Idx, |resid m| ≤
        Cres * ∑ j ∈ Finset.range (k + 1), Real.sqrt (w j) * Real.sqrt (w (k - j))) :
    |2 * ∑ m : Fin (4 + k) → Idx,
      level m * (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismActionArray ric level m + resid m)|
      ≤ ∑ j ∈ Finset.range (k + 1),
          (2 * Real.sqrt ((Fintype.card (Fin (4 + k) → Idx) : Real)) *
            (((4 + k : ℕ) : Real) * (Fintype.card Idx : Real) ^ 2 + Cres)) *
          (Real.sqrt (w j) * Real.sqrt (w (k - j)) * Real.sqrt (w k)) := by
  classical
  set card : Real := (Fintype.card Idx : Real) with hcard
  set Ncard : Real := (Fintype.card (Fin (4 + k) → Idx) : Real) with hNcard
  set Ssum : Real := ∑ j ∈ Finset.range (k + 1), Real.sqrt (w j) * Real.sqrt (w (k - j)) with hSsum
  have hcard0 : 0 ≤ card := by positivity
  have hNcard0 : 0 ≤ Ncard := by positivity
  have hSsum0 : 0 ≤ Ssum :=
    Finset.sum_nonneg fun j _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  set Br : Real := ((4 + k : ℕ) : Real) * card ^ 2 * Real.sqrt (w 0) * Real.sqrt (w k) with hBr
  set Bres : Real := Cres * Ssum with hBres
  have hBr0 : 0 ≤ Br := by rw [hBr]; positivity
  have hBres0 : 0 ≤ Bres := by rw [hBres]; positivity
  have hcomb : ∀ m : Fin (4 + k) → Idx,
      |DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismActionArray ric level m + resid m| ≤ Br + Bres := by
    intro m
    refine le_trans (abs_add_le _ _) (add_le_add ?_ (hresid m))
    refine le_trans (DifferentialGeometry.Geometry.Metric.QuadraticBounds.abs_covariantEndomorphismActionArray_le ric level (card * Real.sqrt (w 0))
      (mul_nonneg hcard0 (Real.sqrt_nonneg _)) hRic m) ?_
    have hsq : Real.sqrt (compNormSqMulti level) ≤ Real.sqrt (w k) := Real.sqrt_le_sqrt hlevel
    calc ((4 + k : ℕ) : Real) * card * (card * Real.sqrt (w 0)) *
            Real.sqrt (compNormSqMulti level)
        ≤ ((4 + k : ℕ) : Real) * card * (card * Real.sqrt (w 0)) * Real.sqrt (w k) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = Br := by rw [hBr]; ring
  have hcombnorm :
      compNormSqMulti (fun m : Fin (4 + k) → Idx =>
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismActionArray ric level m + resid m)
        ≤ Ncard * (Br + Bres) ^ 2 :=
    compNormSqMulti_le_card _ (Br + Bres) hcomb
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ level
    (fun m : Fin (4 + k) → Idx => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismActionArray ric level m + resid m)
  have hAbs : |∑ m : Fin (4 + k) → Idx,
      level m * (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismActionArray ric level m + resid m)|
      ≤ Real.sqrt (compNormSqMulti level) *
          Real.sqrt (compNormSqMulti
            (fun m : Fin (4 + k) → Idx =>
              DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismActionArray ric level m + resid m)) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (compNormSqMulti_nonneg _)]
    exact Real.sqrt_le_sqrt hcs
  have hsqcomb : Real.sqrt (compNormSqMulti
        (fun m : Fin (4 + k) → Idx => DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismActionArray ric level m + resid m))
      ≤ Real.sqrt Ncard * (Br + Bres) := by
    refine le_trans (Real.sqrt_le_sqrt hcombnorm) ?_
    rw [Real.sqrt_mul hNcard0, Real.sqrt_sq (by positivity)]
  have hsqlevel : Real.sqrt (compNormSqMulti level) ≤ Real.sqrt (w k) := Real.sqrt_le_sqrt hlevel
  have hmain : |2 * ∑ m : Fin (4 + k) → Idx,
      level m * (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismActionArray ric level m + resid m)|
      ≤ 2 * (Real.sqrt (w k) * (Real.sqrt Ncard * (Br + Bres))) := by
    rw [abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine le_trans hAbs ?_
    exact mul_le_mul hsqlevel hsqcomb (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine le_trans hmain ?_
  have hj0 : Real.sqrt (w 0) * Real.sqrt (w k) ≤ Ssum := by
    have hmem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
    have := Finset.single_le_sum
      (f := fun j => Real.sqrt (w j) * Real.sqrt (w (k - j)))
      (fun j _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hmem
    simpa using this
  have hRHS : ∑ j ∈ Finset.range (k + 1),
        (2 * Real.sqrt Ncard * (((4 + k : ℕ) : Real) * card ^ 2 + Cres)) *
          (Real.sqrt (w j) * Real.sqrt (w (k - j)) * Real.sqrt (w k))
      = (2 * Real.sqrt Ncard * (((4 + k : ℕ) : Real) * card ^ 2 + Cres)) * Real.sqrt (w k) *
        Ssum := by
    rw [hSsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hRHS]
  have hBrBres : Br + Bres ≤ (((4 + k : ℕ) : Real) * card ^ 2 + Cres) * Ssum := by
    rw [hBr, hBres, add_mul]
    refine add_le_add ?_ (le_of_eq (by ring))
    calc ((4 + k : ℕ) : Real) * card ^ 2 * Real.sqrt (w 0) * Real.sqrt (w k)
        = (((4 + k : ℕ) : Real) * card ^ 2) * (Real.sqrt (w 0) * Real.sqrt (w k)) := by ring
      _ ≤ (((4 + k : ℕ) : Real) * card ^ 2) * Ssum :=
          mul_le_mul_of_nonneg_left hj0 (by positivity)
  calc 2 * (Real.sqrt (w k) * (Real.sqrt Ncard * (Br + Bres)))
      = 2 * Real.sqrt Ncard * Real.sqrt (w k) * (Br + Bres) := by ring
    _ ≤ 2 * Real.sqrt Ncard * Real.sqrt (w k) *
          ((((4 + k : ℕ) : Real) * card ^ 2 + Cres) * Ssum) :=
        mul_le_mul_of_nonneg_left hBrBres (by positivity)
    _ = (2 * Real.sqrt Ncard * (((4 + k : ℕ) : Real) * card ^ 2 + Cres)) * Real.sqrt (w k) *
      Ssum := by
        ring

end DifferentialGeometry.Geometry.Curvature
