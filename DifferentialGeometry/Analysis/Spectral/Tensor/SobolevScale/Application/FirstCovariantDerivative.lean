module

public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Principal.OperatorFieldApplicationSecondOrderEstimates
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCompactSupportDense

@[expose] public section

section


open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Application



open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

noncomputable def firstCovariantDerivativeApplicationLinearMap
    (g : SmoothRiemannianMetric I M) (s c : ℕ)
    (Φ : SmoothCcTensor g (s + 1) c) :
    SmoothCcTensor g 0 s →ₗ[ℝ] SmoothCcTensor g 0 c where
  toFun := fun U =>
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 1) c Φ
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s 1 U)
  map_add' := fun U V => by
    rw [iteratedCovGrad_add]
    exact DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.operatorFieldApplication_add_right (I := I) (M := M) g (s + 1) c Φ
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s 1 U) (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s 1 V)
  map_smul' := fun a U => by
    rw [iteratedCovGrad_smul]
    exact DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.operatorFieldApplication_smul_right (I := I) (M := M) g (s + 1) c a Φ
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s 1 U)

noncomputable def firstCovariantDerivativeApplication
    (g : SmoothRiemannianMetric I M) (s c : ℕ)
    (Φ : SmoothCcTensor g (s + 1) c) :
    TensorHs (I := I) (M := M) g 0 s (3 : ℝ) →L[ℝ]
      TensorHs (I := I) (M := M) g 0 c (2 : ℝ) :=
  ((ccToHsLin (I := I) (M := M) g c (2 : ℝ)).comp
      (firstCovariantDerivativeApplicationLinearMap (I := I) (M := M) g s c Φ)).extendOfNorm
    (ccToHsLin (I := I) (M := M) g s (3 : ℝ))

omit [BoundarylessManifold I M] in
theorem firstCovariantDerivativeApplication_norm
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (s c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g (s + 1) c) (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 1) c j Φ‖ ^ 2) ≤ A ^ 2 →
        ‖firstCovariantDerivativeApplication (I := I) (M := M) g s c Φ‖ ≤ C * A := by
  obtain ⟨C, hC, happ⟩ :=
    operatorFieldApplication_h2_h3_h2 (I := I) (M := M) hDim g s c
  refine ⟨C, hC, ?_⟩
  intro Φ A hA hΦ
  have hdense : DenseRange
      (ccToHsLin (I := I) (M := M) g s (3 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g s (by positivity)
  unfold firstCovariantDerivativeApplication
  apply LinearMap.opNorm_extendOfNorm_le hdense (mul_nonneg hC hA)
  intro U
  change
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g c (2 : ℝ)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 1) c Φ
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s 1 U))‖ ≤
      (C * A) *
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (3 : ℝ) U‖
  simpa only [mul_assoc] using happ Φ U A hA hΦ

omit [BoundarylessManifold I M] in
theorem firstCovariantDerivativeApplication_ccTensorToHs
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (s c : ℕ)
    (Φ : SmoothCcTensor g (s + 1) c) (U : SmoothCcTensor g 0 s) :
    firstCovariantDerivativeApplication (I := I) (M := M) g s c Φ
        (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (3 : ℝ) U) =
      TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g c (2 : ℝ)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 1) c Φ
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s 1 U)) := by
  let S : ℝ := ∑ j ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 1) c j Φ‖ ^ 2
  let A : ℝ := Real.sqrt S
  have hsum : 0 ≤ S := by
    simp only [S]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = S := by simp only [A, Real.sq_sqrt hsum]
  have hΦ : S ≤ A ^ 2 := le_of_eq hA2.symm
  obtain ⟨C, _, happ⟩ :=
    operatorFieldApplication_h2_h3_h2 (I := I) (M := M) hDim g s c
  have hdense : DenseRange
      (ccToHsLin (I := I) (M := M) g s (3 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g s (by positivity)
  change
    (((ccToHsLin (I := I) (M := M) g c (2 : ℝ)).comp
        (firstCovariantDerivativeApplicationLinearMap (I := I) (M := M) g s c Φ)).extendOfNorm
      (ccToHsLin (I := I) (M := M) g s (3 : ℝ)))
        ((ccToHsLin (I := I) (M := M) g s (3 : ℝ)) U) =
      ((ccToHsLin (I := I) (M := M) g c (2 : ℝ)).comp
        (firstCovariantDerivativeApplicationLinearMap (I := I) (M := M) g s c Φ)) U
  apply LinearMap.extendOfNorm_eq hdense
  refine ⟨C * A, ?_⟩
  intro V
  change
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g c (2 : ℝ)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 1) c Φ
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s 1 V))‖ ≤
      (C * A) *
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (3 : ℝ) V‖
  simpa only [mul_assoc] using happ Φ V A hA hΦ



end DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Application

end
