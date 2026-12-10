module

public import DifferentialGeometry.Analysis.Integration.L2.Tensor.InverseMetricSlotCoefficient
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.JetBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets

public section


open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Spectral

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev

open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] in
theorem app_jet_sq_le
    (g : SmoothRiemannianMetric I M) (b c j : ℕ)
    (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g 0 b) (B : ℕ → ℝ)
    (hB : ∀ i, i ≤ j → 0 ≤ B i)
    (hΦ : ∀ i, i ≤ j → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g b (c + i) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g b c i Φ).toSection x) ≤ B i) :
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 c j
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g b c Φ W)‖ ^ 2 ≤
      diagonalGridGrowthFactor (E := E) j *
        ∑ i ∈ Finset.range (j + 1), B i *
          ∑ l ∈ Finset.range (j + 1 - i),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W‖ ^ 2 := by
  classical
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  set F : M → ℝ := fun x => diagonalGridGrowthFactor (E := E) j *
    ∑ i ∈ Finset.range (j + 1), B i *
      ∑ l ∈ Finset.range (j + 1 - i),
        riemannianFiberNormSq (I := I) (M := M) g 0 (b + l) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W).toSection x) with hF_def
  have hF_int : MeasureTheory.Integrable F μ := by
    rw [hF_def]
    exact (MeasureTheory.integrable_finsetSum (Finset.range (j + 1)) (fun i _ =>
      (MeasureTheory.integrable_finsetSum (Finset.range (j + 1 - i)) (fun l _ =>
        Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g 0 (b + l)
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W))).const_mul (B i))).const_mul _
  have hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 (c + j) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 c j
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g b c Φ W)).toSection x) ≤ F x := by
    intro x
    refine le_trans
      (DifferentialGeometry.Analysis.Spectral.operatorFieldApplication_iteratedCovGrad_diagonalProductGrid_le
        (I := I) (M := M) g b c Φ W j x) ?_
    rw [hF_def]
    refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) j)
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact mul_le_mul (hΦ i hij x) le_rfl
      (Finset.sum_nonneg (fun l _ =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (b + l) x _))
      (hB i hij)
  have hnorm := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g 0 (c + j)
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 c j
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g b c Φ W)) F hF_int hpt
  refine le_trans hnorm (le_of_eq ?_)
  rw [hF_def, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum (Finset.range (j + 1)) (fun i _ =>
      (MeasureTheory.integrable_finsetSum (Finset.range (j + 1 - i)) (fun l _ =>
        Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g 0 (b + l)
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W))).const_mul (B i))]
  apply congrArg (fun z : ℝ => diagonalGridGrowthFactor (E := E) j * z)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum (Finset.range (j + 1 - i)) (fun l _ =>
      Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g 0 (b + l)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W))]
  apply congrArg (fun z : ℝ => B i * z)
  exact Finset.sum_congr rfl (fun l _ => by
    rw [SmoothCcTensor.norm_def,
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g 0 (b + l)])

omit [I.Boundaryless] in
theorem app_jet_sq_head
    (g : SmoothRiemannianMetric I M) (b c j : ℕ)
    (Φ : SmoothCcTensor g b c) (W : SmoothCcTensor g 0 b) (B : ℝ) (D : ℕ → ℝ)
    (hΦ : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g b c x (Φ.toSection x) ≤ B)
    (hW : ∀ i, 1 ≤ i → ∀ x : M,
      ∑ l ∈ Finset.range (j + 1 - i),
          riemannianFiberNormSq (I := I) (M := M) g 0 (b + l) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W).toSection x) ≤ D i) :
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 c j
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g b c Φ W)‖ ^ 2 ≤
      diagonalGridGrowthFactor (E := E) j *
        (B * ∑ l ∈ Finset.range (j + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W‖ ^ 2 +
          ∑ i ∈ Finset.Icc 1 j, D i *
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g b c i Φ‖ ^ 2) := by
  classical
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  have hWint : ∀ l : ℕ, MeasureTheory.Integrable (fun x : M =>
      riemannianFiberNormSq (I := I) (M := M) g 0 (b + l) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W).toSection x)) μ := fun l =>
    Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g 0 (b + l)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W)
  have hCint : ∀ i : ℕ, MeasureTheory.Integrable (fun x : M =>
      riemannianFiberNormSq (I := I) (M := M) g b (c + i) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g b c i Φ).toSection x)) μ := fun i =>
    Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g b (c + i)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g b c i Φ)
  set F : M → ℝ := fun x => diagonalGridGrowthFactor (E := E) j *
    (B * ∑ l ∈ Finset.range (j + 1),
        riemannianFiberNormSq (I := I) (M := M) g 0 (b + l) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W).toSection x) +
      ∑ i ∈ Finset.Icc 1 j, D i *
        riemannianFiberNormSq (I := I) (M := M) g b (c + i) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g b c i Φ).toSection x)) with hF_def
  have hF_int : MeasureTheory.Integrable F μ := by
    rw [hF_def]
    exact (((MeasureTheory.integrable_finsetSum (Finset.range (j + 1))
        (fun l _ => hWint l)).const_mul B).add
      (MeasureTheory.integrable_finsetSum (Finset.Icc 1 j)
        (fun i _ => (hCint i).const_mul (D i)))).const_mul _
  have hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 (c + j) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 c j
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g b c Φ W)).toSection x) ≤ F x := by
    intro x
    refine le_trans
      (DifferentialGeometry.Analysis.Spectral.operatorFieldApplication_iteratedCovGrad_diagonalProductGrid_le
        (I := I) (M := M) g b c Φ W j x) ?_
    rw [hF_def]
    refine mul_le_mul_of_nonneg_left ?_ (operatorFieldApplicationGdiag_nonneg (E := E) j)
    have hsplit : Finset.range (j + 1) = insert 0 (Finset.Icc 1 j) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnotmem : (0 : ℕ) ∉ Finset.Icc 1 j := by simp
    conv_lhs => rw [hsplit]
    rw [Finset.sum_insert hnotmem]
    refine add_le_add ?_ (Finset.sum_le_sum (fun i hi => ?_))
    · simp only [DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero, Nat.add_zero, Nat.sub_zero]
      exact mul_le_mul_of_nonneg_right (hΦ x)
        (Finset.sum_nonneg (fun l _ =>
          riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 (b + l) x _))
    · rw [Finset.mem_Icc] at hi
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hW i hi.1 x)
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g b (c + i) x _)
  have hnorm := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g 0 (c + j)
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 c j
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g b c Φ W)) F hF_int hpt
  refine le_trans hnorm (le_of_eq ?_)
  rw [hF_def, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add
      ((MeasureTheory.integrable_finsetSum (Finset.range (j + 1))
        (fun l _ => hWint l)).const_mul B)
      (MeasureTheory.integrable_finsetSum (Finset.Icc 1 j)
        (fun i _ => (hCint i).const_mul (D i)))]
  apply congrArg (fun z : ℝ => diagonalGridGrowthFactor (E := E) j * z)
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum (Finset.range (j + 1))
        (fun l _ => hWint l)]
    apply congrArg (fun z : ℝ => B * z)
    exact Finset.sum_congr rfl (fun l _ => by
      rw [SmoothCcTensor.norm_def,
        Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
          (I := I) (M := M) g 0 (b + l)])
  · rw [MeasureTheory.integral_finsetSum (Finset.Icc 1 j)
      (fun i _ => (hCint i).const_mul (D i))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [MeasureTheory.integral_const_mul]
    apply congrArg (fun z : ℝ => D i * z)
    rw [SmoothCcTensor.norm_def,
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g b (c + i)]

omit [I.Boundaryless] in
theorem exists_forall_iteratedCovGrad_operatorFieldApply_le_of_fiberNormSq_bounds
    (g : SmoothRiemannianMetric I M) (b c : ℕ) {α : Type*}
    (Φ : α → SmoothCcTensor g b c) (K : Set α) (B : ℕ → ℝ)
    (hB_nn : ∀ i, 0 ≤ B i)
    (hB : ∀ i t, t ∈ K → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g b (c + i) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g b c i (Φ t)).toSection x) ≤ B i) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ t, t ∈ K → ∀ (W : SmoothCcTensor g 0 b) (j : ℕ),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 c j
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g b c (Φ t) W)‖ ≤
          C j * ∑ l ∈ Finset.range (j + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W‖ := by
  classical
  let C : ℕ → ℝ := fun j =>
    diagonalGridGrowthFactor (E := E) j * (∑ i ∈ Finset.range (j + 1), B i) + 1
  refine ⟨C, fun j => ?_, ?_⟩
  · exact add_nonneg
      (mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) j)
        (Finset.sum_nonneg fun i _ => hB_nn i)) zero_le_one
  · intro t ht W j
    have hsq := app_jet_sq_le (I := I) (M := M) g b c j (Φ t) W B
      (fun i _ => hB_nn i) (fun i _ x => hB i t ht x)
    set J : ℝ := ∑ l ∈ Finset.range (j + 1),
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W‖ with hJ_def
    set A : ℝ := diagonalGridGrowthFactor (E := E) j *
      (∑ i ∈ Finset.range (j + 1), B i) with hA_def
    have hJ_nn : 0 ≤ J := by
      rw [hJ_def]
      exact Finset.sum_nonneg fun l _ => norm_nonneg _
    have hA_nn : 0 ≤ A := by
      rw [hA_def]
      exact mul_nonneg (operatorFieldApplicationGdiag_nonneg (E := E) j)
        (Finset.sum_nonneg fun i _ => hB_nn i)
    have hinner : ∀ i ∈ Finset.range (j + 1),
        (∑ l ∈ Finset.range (j + 1 - i),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W‖ ^ 2) ≤ J ^ 2 := by
      intro i hi
      let Jsmall : ℝ := ∑ l ∈ Finset.range (j + 1 - i),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W‖
      have hJsmall_nn : 0 ≤ Jsmall := by
        exact Finset.sum_nonneg fun l _ => norm_nonneg _
      have hsmall : Jsmall ≤ J := by
        rw [hJ_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.sub_le (j + 1) i))
          (fun l _ _ => norm_nonneg _)
      have hsquares : (∑ l ∈ Finset.range (j + 1 - i),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W‖ ^ 2) ≤ Jsmall ^ 2 := by
        exact Finset.sum_sq_le_sq_sum_of_nonneg
          (fun l _ => norm_nonneg
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W))
      exact hsquares.trans (by nlinarith)
    have hgrid :
        (∑ i ∈ Finset.range (j + 1), B i *
          ∑ l ∈ Finset.range (j + 1 - i),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W‖ ^ 2) ≤
          (∑ i ∈ Finset.range (j + 1), B i) * J ^ 2 := by
      calc
        (∑ i ∈ Finset.range (j + 1), B i *
            ∑ l ∈ Finset.range (j + 1 - i),
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W‖ ^ 2) ≤
            ∑ i ∈ Finset.range (j + 1), B i * J ^ 2 := by
              exact Finset.sum_le_sum fun i hi =>
                mul_le_mul_of_nonneg_left (hinner i hi) (hB_nn i)
        _ = (∑ i ∈ Finset.range (j + 1), B i) * J ^ 2 := by
          rw [Finset.sum_mul]
    have hsqA :
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 c j
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g b c (Φ t) W)‖ ^ 2 ≤
          A * J ^ 2 := by
      refine hsq.trans ?_
      rw [hA_def]
      simpa only [mul_assoc] using
        (mul_le_mul_of_nonneg_left hgrid
          (operatorFieldApplicationGdiag_nonneg (E := E) j))
    have hA_le : A ≤ (A + 1) ^ 2 := by
      nlinarith [sq_nonneg A]
    have htarget :
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 c j
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g b c (Φ t) W)‖ ^ 2 ≤
          ((A + 1) * J) ^ 2 := by
      calc
        _ ≤ A * J ^ 2 := hsqA
        _ ≤ (A + 1) ^ 2 * J ^ 2 :=
          mul_le_mul_of_nonneg_right hA_le (sq_nonneg J)
        _ = ((A + 1) * J) ^ 2 := by ring
    change ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 c j
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g b c (Φ t) W)‖ ≤ (A + 1) * J
    exact le_of_sq_le_sq htarget (mul_nonneg (add_nonneg hA_nn zero_le_one) hJ_nn)

theorem exists_forall_iteratedCovGrad_operatorFieldApply_le
    (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Φ : ℝ → SmoothCcTensor g b c) {S K : Set ℝ}
    (hK : IsCompact K) (hKS : K ⊆ S)
    (hjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel b c ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel b c ℝ E)
        (E := fun z : M => TensorRSSpace b c I z) p.1
        ((Φ p.2).toSection p.1))
      ((Set.univ : Set M) ×ˢ S)) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ t, t ∈ K → ∀ (W : SmoothCcTensor g 0 b) (j : ℕ),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 c j
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g b c (Φ t) W)‖ ≤
          C j * ∑ l ∈ Finset.range (j + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 b l W‖ := by
  obtain ⟨B, hB_nn, hB⟩ :=
    joint_jet_bdd (I := I) (M := M) g b c Φ hK hKS hjoint
  exact exists_forall_iteratedCovGrad_operatorFieldApply_le_of_fiberNormSq_bounds
    (I := I) (M := M) g b c Φ K B hB_nn hB

end Sobolev
end Analysis
end DifferentialGeometry

end
