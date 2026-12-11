module

public import DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Semigroup.Basic

@[expose] public section


noncomputable section

open Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.TensorHsInterpolationLimit




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial
open DifferentialGeometry.Analysis.Spectral

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [CompleteSpace E] in
theorem tensorEigenIdx_one_add_lambda_lt_finite
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (Λ : ℝ) :
    {i : TensorEigenIdx (I := I) (M := M) g r s |
      1 + TensorEigenIdx.lambda (I := I) (M := M) i < Λ}.Finite := by
  classical
  by_cases hΛ : 0 < Λ
  · set B : Set (Tensor.Spectrum.TensorNonzeroResolventEigenvalue (I := I) (M := M) g r s) :=
      {μ | 1 + Scalar.Spectrum.laplacianEigenvalueOf μ.val < Λ} with hB_def
    have hBfin : B.Finite := by
      apply Set.Finite.of_finite_image
        (f := fun μ : Tensor.Spectrum.TensorNonzeroResolventEigenvalue (I := I) (M := M) g r s =>
          μ.val)
      · refine Set.Finite.subset
          (Tensor.Spectrum.tensorResolvent_eigenvalues_finite_above (I := I) (M := M) g r s
            (DifferentialGeometry.Analysis.Spectral.tensorResolventL2_isCompactOperator
              (I := I) (M := M) g r s)
            (show (0 : ℝ) < 1 / Λ by positivity)) ?_
        rintro x ⟨μ, hμB, rfl⟩
        have hev : Module.End.HasEigenvalue
            ((Tensor.Spectrum.tensorResolventL2 (I := I) (M := M) g r s).toLinearMap) μ.val :=
          μ.hasEigenvalue
        obtain ⟨u, hu_mem, hu_ne⟩ := μ.hasEigenvalue.exists_hasEigenvector
        have hu_in : u ∈ Tensor.Spectrum.tensorResolventEigenspace (I := I) (M := M) g r s μ.val :=
          hu_mem
        have hμ_unit : μ.val ∈ Set.Ioc (0 : ℝ) 1 :=
          Tensor.Spectrum.tensorResolvent_eigenvalue_mem_unit_interval
            (I := I) (M := M) g r s hu_in hu_ne
        have hμ_pos : 0 < μ.val := hμ_unit.1
        have hlt : 1 + Scalar.Spectrum.laplacianEigenvalueOf μ.val < Λ := hμB
        have hinv : (μ.val)⁻¹ < Λ := by
          have heq : (μ.val)⁻¹ = 1 + Scalar.Spectrum.laplacianEigenvalueOf μ.val := by
            rw [Scalar.Spectrum.laplacianEigenvalueOf]
            field_simp; ring
          rw [heq]; exact hlt
        have hμ_gt : 1 / Λ < μ.val := by
          rw [div_lt_iff₀ hΛ]
          rw [inv_lt_iff_one_lt_mul₀ hμ_pos] at hinv
          linarith [hinv]
        exact ⟨hev, by rw [abs_of_pos hμ_pos]; exact le_of_lt hμ_gt⟩
      · intro μ₁ _ μ₂ _ h
        exact Tensor.Spectrum.TensorNonzeroResolventEigenvalue.ext μ₁ μ₂ h
    have hset_eq :
        {i : TensorEigenIdx (I := I) (M := M) g r s |
          1 + TensorEigenIdx.lambda (I := I) (M := M) i < Λ}
          = ⋃ μ ∈ B, Sigma.mk μ '' Set.univ := by
      ext ⟨μ, k⟩
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Set.mem_univ,
        true_and]
      constructor
      · intro h
        exact ⟨μ, by rw [hB_def]; exact h, k, rfl⟩
      · rintro ⟨μ', hμ'B, k', heq⟩
        obtain ⟨rfl, _⟩ := Sigma.mk.injEq .. ▸ heq
        rw [hB_def] at hμ'B; exact hμ'B
    rw [hset_eq]
    exact hBfin.biUnion (fun μ _ => Set.finite_univ.image _)
  · have hempty :
        {i : TensorEigenIdx (I := I) (M := M) g r s |
          1 + TensorEigenIdx.lambda (I := I) (M := M) i < Λ} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro i hi
      have hlam := Parabolic.TensorHeatEquation.tensor_lambda_nonneg (I := I) (M := M) i
      have hΛle := not_lt.1 hΛ
      simp only [Set.mem_ofPred_eq] at hi
      linarith
    rw [hempty]; exact Set.finite_empty

def eigenFinset (g : SmoothRiemannianMetric I M) (r s n : ℕ) :
    Finset (TensorEigenIdx (I := I) (M := M) g r s) :=
  (tensorEigenIdx_one_add_lambda_lt_finite
    (I := I) (M := M) g r s ((n : ℝ) + 1)).toFinset




end DifferentialGeometry.Analysis.Spectral.Intrinsic.TensorHsInterpolationLimit
