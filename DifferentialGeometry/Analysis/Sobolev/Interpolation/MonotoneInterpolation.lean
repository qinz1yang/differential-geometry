module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped NNReal

namespace DifferentialGeometry.Analysis

theorem integral_comp_monotone_sub_sq_le_of_grid_knots
    {F : Type*} [NormedAddCommGroup F]
    {ψ g : ℝ → ℝ} (hψ : Monotone ψ) (hψc : Continuous ψ)
    (hg : Monotone g) (hgc : Continuous g)
    {N : ℕ} (hN : 0 < N)
    (hknots : ∀ i ≤ N, g (i / (N : ℝ)) = ψ (i / (N : ℝ)))
    {K : ℝ≥0} {Γ : ℝ → F} (hΓ : LipschitzWith K Γ) :
    (N : ℝ) * (∫ t in Icc (0 : ℝ) 1, ‖Γ (g t) - Γ (ψ t)‖ ^ 2) ≤
      (K : ℝ) ^ 2 * ∑ i ∈ Finset.range N,
        (ψ ((i + 1 : ℕ) / (N : ℝ)) - ψ (i / (N : ℝ))) ^ 2 := by
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  let a := fun i : ℕ => i / (N : ℝ)
  let Δ := fun i : ℕ => ψ (a (i + 1)) - ψ (a i)
  let e := fun t => ‖Γ (g t) - Γ (ψ t)‖ ^ 2
  have he : Continuous e := ((hΓ.continuous.comp hgc).sub
    (hΓ.continuous.comp hψc)).norm.pow 2
  have hai (i : ℕ) : a i ≤ a (i + 1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hNp.le
  have hpart (i : ℕ) (hi : i < N) :
      (∫ t in a i..a (i + 1), e t) ≤ (N : ℝ)⁻¹ * (K : ℝ) ^ 2 * (Δ i) ^ 2 := by
    have hpoint (t : ℝ) (ht : t ∈ Icc (a i) (a (i + 1))) :
        e t ≤ (K : ℝ) ^ 2 * (Δ i) ^ 2 := by
      have hglo := hg ht.1
      have hghi := hg ht.2
      rw [hknots i hi.le] at hglo
      rw [hknots (i + 1) (by omega)] at hghi
      have hψlo := hψ ht.1
      have hψhi := hψ ht.2
      have hdiff : dist (g t) (ψ t) ≤ Δ i := by
        rw [Real.dist_eq, abs_le]
        constructor <;> dsimp only [Δ] <;> linarith
      have hn : ‖Γ (g t) - Γ (ψ t)‖ ≤ (K : ℝ) * Δ i := by
        rw [← dist_eq_norm]
        exact (hΓ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hdiff K.coe_nonneg)
      have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg K.coe_nonneg
        (sub_nonneg.mpr (hψ (hai i))))).mpr hn
      simpa only [mul_pow] using h
    have h := intervalIntegral.integral_mono_on (hai i) (he.intervalIntegrable _ _)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (K : ℝ) ^ 2 * (Δ i) ^ 2)
        volume _ _) hpoint
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    apply h.trans_eq
    dsimp only [a]
    push_cast
    field_simp
    ring
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (μ := volume) (a := a) (n := N) (fun _ _ => he.intervalIntegrable _ _)
  have h01 : (∫ t in Icc (0 : ℝ) 1, e t) =
      ∑ i ∈ Finset.range N, ∫ t in a i..a (i + 1), e t := by
    rw [hsum]
    simp only [a, Nat.cast_zero, zero_div, div_self hNp.ne']
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  change (N : ℝ) * (∫ t in Icc (0 : ℝ) 1, e t) ≤ _
  rw [h01]
  apply (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i hi => hpart i (Finset.mem_range.mp hi)) hNp.le).trans_eq
  rw [← Finset.mul_sum]
  dsimp only [Δ, a]
  field_simp


private theorem intervalIntegrable_norm_deriv_sq_of_lipschitz
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℝ → F} {K : ℝ≥0} (hf : LipschitzWith K f) (a b : ℝ) :
    IntervalIntegrable (fun t => ‖deriv f t‖ ^ 2) volume a b := by
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  let : IsFiniteMeasure (volume.restrict (uIcc a b)) :=
    isFiniteMeasure_restrict.mpr isCompact_uIcc.measure_lt_top.ne
  have hLp : MemLp (deriv f) 2 (volume.restrict (uIcc a b)) := by
    apply MemLp.of_bound (aestronglyMeasurable_deriv f _) (K : ℝ)
    exact Filter.Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hf
  exact (intervalIntegrable_iff').mpr hLp.norm.integrable_sq

theorem integral_deriv_comp_piecewise_affine_sq_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {ψ g : ℝ → ℝ} (hψ : Monotone ψ) {N : ℕ} (hN : 0 < N)
    (hcell : ∀ i < N, ∀ t ∈ Icc (i / (N : ℝ)) ((i + 1 : ℕ) / (N : ℝ)),
      g t = ψ (i / (N : ℝ)) +
        (ψ ((i + 1 : ℕ) / (N : ℝ)) - ψ (i / (N : ℝ))) * ((N : ℝ) * t - i))
    {Kg KΓ : ℝ≥0} (hg : LipschitzWith Kg g) {Γ : ℝ → F} (hΓ : LipschitzWith KΓ Γ) :
    (N : ℝ)⁻¹ * (∫ t in Icc (0 : ℝ) 1, ‖deriv (Γ ∘ g) t‖ ^ 2) ≤
      (KΓ : ℝ) ^ 2 * ∑ i ∈ Finset.range N,
        (ψ ((i + 1 : ℕ) / (N : ℝ)) - ψ (i / (N : ℝ))) ^ 2 := by
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  let a := fun i : ℕ => i / (N : ℝ)
  let Δ := fun i : ℕ => ψ (a (i + 1)) - ψ (a i)
  let b : ℝ → F := Γ ∘ g
  have hb : LipschitzWith (KΓ * Kg) b := hΓ.comp hg
  have hai (i : ℕ) : a i ≤ a (i + 1) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hNp.le
  have hinc (i : ℕ) : 0 ≤ Δ i := by
    dsimp only [Δ]
    exact sub_nonneg.mpr (hψ (hai i))
  have hint (i : ℕ) : IntervalIntegrable (fun t => ‖deriv b t‖ ^ 2) volume (a i) (a (i + 1)) :=
    intervalIntegrable_norm_deriv_sq_of_lipschitz hb _ _
  have hpart (i : ℕ) (hi : i < N) :
      (∫ t in a i..a (i + 1), ‖deriv b t‖ ^ 2) ≤ (KΓ : ℝ) ^ 2 * N * (Δ i) ^ 2 := by
    let L : ℝ≥0 := ⟨(KΓ : ℝ) * (N : ℝ) * Δ i, by
      have hd : 0 ≤ Δ i := hinc i
      positivity⟩
    have hlocal : LipschitzOnWith L b (Icc (a i) (a (i + 1))) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      apply (hΓ.dist_le_mul (g x) (g y)).trans
      rw [hcell i hi x hx, hcell i hi y hy]
      have heq : ψ (a i) + Δ i * ((N : ℝ) * x - i) -
          (ψ (a i) + Δ i * ((N : ℝ) * y - i)) = Δ i * (N : ℝ) * (x - y) := by ring
      rw [Real.dist_eq, heq, abs_mul, abs_mul, abs_of_nonneg (hinc i), abs_of_pos hNp]
      change (KΓ : ℝ) * (Δ i * (N : ℝ) * |x - y|) ≤
        ((KΓ : ℝ) * (N : ℝ) * Δ i) * dist x y
      rw [Real.dist_eq]
      ring_nf
      exact le_rfl
    have hpoint (t : ℝ) (ht : t ∈ Ioo (a i) (a (i + 1))) : ‖deriv b t‖ ^ 2 ≤ (L : ℝ) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) L.coe_nonneg).mpr
        (norm_deriv_le_of_lipschitzOn (Icc_mem_nhds ht.1 ht.2) hlocal)
    have h := intervalIntegral.integral_mono_on_of_le_Ioo (hai i) (hint i)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (L : ℝ) ^ 2) volume _ _) hpoint
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    have heq : (a (i + 1) - a i) * (L : ℝ) ^ 2 = (KΓ : ℝ) ^ 2 * N * (Δ i) ^ 2 := by
      change (a (i + 1) - a i) * ((KΓ : ℝ) * (N : ℝ) * Δ i) ^ 2 = _
      dsimp only [a]
      push_cast
      field_simp
      ring
    exact h.trans_eq heq
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := a) (n := N) (fun i hi => hint i)
  have h01 : (∫ t in Icc (0 : ℝ) 1, ‖deriv b t‖ ^ 2) =
      ∑ i ∈ Finset.range N, ∫ t in a i..a (i + 1), ‖deriv b t‖ ^ 2 := by
    rw [hsum]
    simp only [a, Nat.cast_zero, zero_div, div_self hNp.ne']
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  change (N : ℝ)⁻¹ * (∫ t in Icc (0 : ℝ) 1, ‖deriv b t‖ ^ 2) ≤ _
  rw [h01]
  apply (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i hi => hpart i (Finset.mem_range.mp hi))
      (inv_nonneg.mpr hNp.le)).trans_eq
  rw [← Finset.mul_sum]
  change (N : ℝ)⁻¹ *
    (((KΓ : ℝ) ^ 2 * (N : ℝ)) * ∑ i ∈ Finset.range N, Δ i ^ 2) = _
  dsimp only [Δ, a]
  field_simp

end DifferentialGeometry.Analysis

end
