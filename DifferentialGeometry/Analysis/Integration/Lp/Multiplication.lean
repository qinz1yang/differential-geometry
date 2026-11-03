module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Analysis.Normed.Operator.Mul

@[expose] public section

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace MeasureTheory

theorem exists_lp_sum_mul_norm_sq_le
    {P ι κ : Type*} [MeasurableSpace P] [Fintype ι] [Fintype κ] {μ : Measure P}
    (a : ι → κ → P → ℝ) (ha : ∀ i j, MemLp (a i j) ∞ μ)
    (C : ι → κ → ℝ)
    (hbound : ∀ i j, ∀ᵐ p ∂μ, ‖a i j p‖ ≤ C i j)
    (V : P → ℝ) (hV : MemLp V 2 μ) :
    ∃ E : κ → Lp ℝ 2 μ,
      (∀ j, E j =ᵐ[μ] fun p => ∑ i, a i j p * V p) ∧
      ∑ j, ‖E j‖ ^ 2 ≤ (∑ j, (∑ i, C i j) ^ 2) * ‖hV.toLp V‖ ^ 2 := by
  have hmem (j) : MemLp (fun p => ∑ i, a i j p * V p) 2 μ :=
    memLp_finsetSum Finset.univ fun i _ => (ha i j).mul (r := 2) hV
  let E : κ → Lp ℝ 2 μ := fun j => (hmem j).toLp (fun p => ∑ i, a i j p * V p)
  have hE (j) : E j =ᵐ[μ] fun p => ∑ i, a i j p * V p := (hmem j).coeFn_toLp
  have hn (j) : ‖E j‖ ≤ (∑ i, C i j) * ‖hV.toLp V‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hE j, hV.coeFn_toLp, ae_all_iff.mpr (fun i => hbound i j)] with p hp hVp hCp
    rw [hp, hVp, Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    exact (norm_mul (a i j p) (V p)).le.trans
      (mul_le_mul_of_nonneg_right (hCp i) (norm_nonneg _))
  refine ⟨E, hE, ?_⟩
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  calc
    ‖E j‖ ^ 2 ≤ ((∑ i, C i j) * ‖hV.toLp V‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hn j) 2
    _ = (∑ i, C i j) ^ 2 * ‖hV.toLp V‖ ^ 2 := mul_pow _ _ _

end MeasureTheory

namespace MeasureTheory

theorem norm_varying_coefficient_sum_le
    {P ι : Type*} [MeasurableSpace P] [Fintype ι] {μ : Measure P}
    (a : ι → P → ℝ) (ha : ∀ i, MemLp (a i) ∞ μ)
    (C : ι → ℝ)
    (hbound : ∀ i, ∀ᵐ p ∂μ, ‖a i p‖ ≤ C i)
    (V : ι → Lp ℝ 2 μ) (F : Lp ℝ 2 μ)
    (hF : F =ᵐ[μ] fun p => ∑ i, a i p * V i p) :
    ‖F‖ ≤ ∑ i, C i * ‖V i‖ := by
  classical
  have hmem (i : ι) : MemLp (fun p => a i p * V i p) 2 μ :=
    (ha i).fun_mul (Lp.memLp (V i))
  let E : ι → Lp ℝ 2 μ := fun i => (hmem i).toLp (fun p => a i p * V i p)
  have hE (i : ι) : E i =ᵐ[μ] fun p => a i p * V i p := (hmem i).coeFn_toLp
  have hEnorm (i : ι) : ‖E i‖ ≤ C i * ‖V i‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hE i, hbound i] with p hp hbp
    rw [hp, norm_mul]
    exact mul_le_mul_of_nonneg_right hbp (norm_nonneg _)
  have hFE : F = ∑ i, E i := by
    apply Lp.ext
    have hsum : (∑ i, E i : Lp ℝ 2 μ) =ᵐ[μ] fun p => ∑ i, E i p := by
      filter_upwards [Lp.coeFn_finsetSum (Finset.univ : Finset ι) E] with p hp
      simpa only [Finset.sum_apply] using hp
    filter_upwards [hF, hsum, ae_all_iff.mpr hE] with p hFp hs hEp
    calc
      F p = ∑ i, a i p * V i p := hFp
      _ = ∑ i, E i p := Finset.sum_congr rfl (fun i _ => (hEp i).symm)
      _ = (∑ i, E i) p := hs.symm
  rw [hFE]
  calc
    ‖∑ i, E i‖ ≤ ∑ i, ‖E i‖ := norm_sum_le _ _
    _ ≤ ∑ i, C i * ‖V i‖ := Finset.sum_le_sum (fun i _ => hEnorm i)

theorem norm_double_varying_coefficient_sum_le
    {P ι κ : Type*} [MeasurableSpace P] [Fintype ι] [Fintype κ] {μ : Measure P}
    (a : ι → κ → P → ℝ) (ha : ∀ i j, MemLp (a i j) ∞ μ)
    (C : ι → κ → ℝ)
    (hbound : ∀ i j, ∀ᵐ p ∂μ, ‖a i j p‖ ≤ C i j)
    (V : ι → Lp ℝ 2 μ) (F : Lp ℝ 2 μ)
    (hF : F =ᵐ[μ] fun p => ∑ i, ∑ j, a i j p * V i p) :
    ‖F‖ ≤ ∑ i, ∑ j, C i j * ‖V i‖ := by
  classical
  have hmem (i : ι) (j : κ) : MemLp (fun p => a i j p * V i p) 2 μ :=
    (ha i j).fun_mul (Lp.memLp (V i))
  let E : ι → κ → Lp ℝ 2 μ := fun i j =>
    (hmem i j).toLp (fun p => a i j p * V i p)
  have hE (i : ι) (j : κ) : E i j =ᵐ[μ] fun p => a i j p * V i p :=
    (hmem i j).coeFn_toLp
  have hEnorm (i : ι) (j : κ) : ‖E i j‖ ≤ C i j * ‖V i‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hE i j, hbound i j] with p hp hbp
    rw [hp, norm_mul]
    exact mul_le_mul_of_nonneg_right hbp (norm_nonneg _)
  have hsum : (∑ i, ∑ j, E i j : Lp ℝ 2 μ) =ᵐ[μ]
      fun p => ∑ i, ∑ j, E i j p := by
    filter_upwards [Lp.coeFn_finsetSum (Finset.univ : Finset ι)
      (fun i => ∑ j, E i j),
      ae_all_iff.mpr (fun i => Lp.coeFn_finsetSum (Finset.univ : Finset κ) (E i))]
      with p hp hpi
    rw [hp, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact (hpi i).trans (Finset.sum_apply p _ _)
  have hFE : F = ∑ i, ∑ j, E i j := by
    apply Lp.ext
    filter_upwards [hF, hsum, ae_all_iff.mpr (fun i => ae_all_iff.mpr (hE i))]
      with p hFp hs hEp
    calc
      F p = ∑ i, ∑ j, a i j p * V i p := hFp
      _ = ∑ i, ∑ j, E i j p := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact (hEp i j).symm
      _ = (∑ i, ∑ j, E i j) p := hs.symm
  rw [hFE]
  calc
    ‖∑ i, ∑ j, E i j‖ ≤ ∑ i, ‖∑ j, E i j‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖E i j‖ := by
      exact Finset.sum_le_sum (fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, C i j * ‖V i‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact hEnorm i j

end MeasureTheory

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

noncomputable def continuousMapMulLp (φ : C(X, ℝ)) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ((ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2) (ContinuousMap.toLp ∞ μ ℝ φ)

theorem continuousMapMulLp_apply_coeFn (φ : C(X, ℝ)) (f : Lp ℝ 2 μ) :
    (continuousMapMulLp μ φ f : X → ℝ) =ᵐ[μ] fun x => φ x * f x := by
  change (((ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2)
      (ContinuousMap.toLp ∞ μ ℝ φ) f : X → ℝ) =ᵐ[μ] fun x => φ x * f x
  rw [ContinuousLinearMap.holderL_apply_apply]
  have h := ContinuousLinearMap.coeFn_holder (B := ContinuousLinearMap.mul ℝ ℝ)
    (r := 2) (ContinuousMap.toLp ∞ μ ℝ φ) f
  have hφ := ContinuousMap.coeFn_toLp (E := ℝ) (p := ∞) (μ := μ) (𝕜 := ℝ) φ
  filter_upwards [h, hφ] with x hx hφx
  rw [hx, hφx]
  rfl

theorem norm_continuousMapMulLp_apply_le_of_bound (φ : C(X, ℝ)) {C : ℝ}
    (hφ : ∀ x, |φ x| ≤ C) (f : Lp ℝ 2 μ) :
    ‖continuousMapMulLp μ φ f‖ ≤ C * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [continuousMapMulLp_apply_coeFn μ φ f] with x hx
  rw [hx, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hφ x) (norm_nonneg _)

theorem norm_continuousMapMulLp_apply_le (φ : C(X, ℝ)) (f : Lp ℝ 2 μ) :
    ‖continuousMapMulLp μ φ f‖ ≤ ‖φ‖ * ‖f‖ := by
  apply norm_continuousMapMulLp_apply_le_of_bound
  intro x
  exact ContinuousMap.norm_coe_le_norm φ x

theorem norm_continuousMapMulLp_le_of_bound (φ : C(X, ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (hφ : ∀ x, |φ x| ≤ C) :
    ‖continuousMapMulLp μ φ‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC
    (fun f => norm_continuousMapMulLp_apply_le_of_bound μ φ hφ f)

theorem norm_continuousMapMulLp_le (φ : C(X, ℝ)) :
    ‖continuousMapMulLp μ φ‖ ≤ ‖φ‖ := by
  apply norm_continuousMapMulLp_le_of_bound
  · exact norm_nonneg φ
  · intro x
    exact ContinuousMap.norm_coe_le_norm φ x

theorem continuousMapMulLp_injective (φ : C(X, ℝ))
    (hφ : ∀ᵐ x ∂μ, φ x ≠ 0) :
    Function.Injective (continuousMapMulLp μ φ) := by
  intro f g hfg
  apply Lp.ext
  filter_upwards [hφ, continuousMapMulLp_apply_coeFn μ φ f,
    continuousMapMulLp_apply_coeFn μ φ g] with x hx hfx hgx
  have h := congrArg (fun e : Lp ℝ 2 μ => e x) hfg
  rw [hfx, hgx] at h
  exact mul_left_cancel₀ hx h

theorem continuousMapMulLp_mul (φ ψ : C(X, ℝ)) :
    (continuousMapMulLp μ φ).comp (continuousMapMulLp μ ψ) =
      continuousMapMulLp μ (φ * ψ) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [continuousMapMulLp_apply_coeFn μ φ (continuousMapMulLp μ ψ f),
    continuousMapMulLp_apply_coeFn μ ψ f,
    continuousMapMulLp_apply_coeFn μ (φ * ψ) f] with x hφ hψ hmul
  rw [ContinuousLinearMap.comp_apply, hφ, hψ, hmul]
  rw [ContinuousMap.mul_apply]
  ring

theorem continuousMapMulLp_one :
    continuousMapMulLp μ (1 : C(X, ℝ)) =
      ContinuousLinearMap.id ℝ (Lp ℝ 2 μ) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [continuousMapMulLp_apply_coeFn μ (1 : C(X, ℝ)) f] with x hx
  rw [hx, ContinuousLinearMap.id_apply]
  simp

theorem dist_continuousMapMulLp_le (φ ψ : C(X, ℝ)) :
    dist (continuousMapMulLp μ φ) (continuousMapMulLp μ ψ) ≤ dist φ ψ := by
  rw [dist_eq_norm, dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  rw [sub_apply]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hsub := Lp.coeFn_sub
    (continuousMapMulLp μ φ f) (continuousMapMulLp μ ψ f)
  have hφ := continuousMapMulLp_apply_coeFn μ φ f
  have hψ := continuousMapMulLp_apply_coeFn μ ψ f
  filter_upwards [hsub, hφ, hψ] with x hsubx hφx hψx
  rw [hsubx, Pi.sub_apply, hφx, hψx]
  calc
    ‖φ x * f x - ψ x * f x‖ = ‖φ x - ψ x‖ * ‖f x‖ := by
      rw [← sub_mul, norm_mul]
    _ ≤ ‖φ - ψ‖ * ‖f x‖ := by
      gcongr
      exact ContinuousMap.norm_coe_le_norm (φ - ψ) x

end MeasureTheory
