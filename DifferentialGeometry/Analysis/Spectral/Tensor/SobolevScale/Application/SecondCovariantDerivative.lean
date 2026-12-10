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

noncomputable def secondCovariantDerivativeApplicationLinearMap
    (g : SmoothRiemannianMetric I M) (s c : ℕ)
    (Φ : SmoothCcTensor g (s + 2) c) :
    SmoothCcTensor g 0 s →ₗ[ℝ] SmoothCcTensor g 0 c where
  toFun := fun U =>
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 2) c Φ
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s 2 U)
  map_add' := fun U V => by
    rw [iteratedCovGrad_add]
    exact DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.operatorFieldApplication_add_right (I := I) (M := M) g (s + 2) c Φ
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s 2 U) (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s 2 V)
  map_smul' := fun a U => by
    rw [iteratedCovGrad_smul]
    exact DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.operatorFieldApplication_smul_right (I := I) (M := M) g (s + 2) c a Φ
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s 2 U)

noncomputable def secondCovariantDerivativeApplication
    (g : SmoothRiemannianMetric I M) (s c : ℕ)
    (Φ : SmoothCcTensor g (s + 2) c) :
    TensorHs (I := I) (M := M) g 0 s (4 : ℝ) →L[ℝ]
      TensorHs (I := I) (M := M) g 0 c (2 : ℝ) :=
  ((ccToHsLin (I := I) (M := M) g c (2 : ℝ)).comp
      (secondCovariantDerivativeApplicationLinearMap (I := I) (M := M) g s c Φ)).extendOfNorm
    (ccToHsLin (I := I) (M := M) g s (4 : ℝ))

omit [BoundarylessManifold I M] in
theorem secondCovariantDerivativeApplication_norm
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (s c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g (s + 2) c) (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 2) c j Φ‖ ^ 2) ≤ A ^ 2 →
        ‖secondCovariantDerivativeApplication (I := I) (M := M) g s c Φ‖ ≤ C * A := by
  obtain ⟨C, hC, happ⟩ :=
    operatorFieldApplication_h2_h4_h2 (I := I) (M := M) hDim g s c
  refine ⟨C, hC, ?_⟩
  intro Φ A hA hΦ
  have hdense : DenseRange
      (ccToHsLin (I := I) (M := M) g s (4 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g s (by positivity)
  unfold secondCovariantDerivativeApplication
  apply LinearMap.opNorm_extendOfNorm_le hdense (mul_nonneg hC hA)
  intro U
  change
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g c (2 : ℝ)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 2) c Φ
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s 2 U))‖ ≤
      (C * A) *
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (4 : ℝ) U‖
  simpa only [mul_assoc] using happ Φ U A hA hΦ

omit [BoundarylessManifold I M] in
theorem secondCovariantDerivativeApplication_ccTensorToHs
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (s c : ℕ)
    (Φ : SmoothCcTensor g (s + 2) c) (U : SmoothCcTensor g 0 s) :
    secondCovariantDerivativeApplication (I := I) (M := M) g s c Φ
        (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (4 : ℝ) U) =
      TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g c (2 : ℝ)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 2) c Φ
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s 2 U)) := by
  let A : ℝ := Real.sqrt
    (∑ j ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 2) c j Φ‖ ^ 2)
  have hsum : 0 ≤
      ∑ j ∈ Finset.range 3,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 2) c j Φ‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hΦ :
      (∑ j ∈ Finset.range 3,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 2) c j Φ‖ ^ 2) ≤ A ^ 2 := by
    rw [show A ^ 2 =
      ∑ j ∈ Finset.range 3,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 2) c j Φ‖ ^ 2 by
      simp only [A, Real.sq_sqrt hsum]]
  obtain ⟨C, _, happ⟩ :=
    operatorFieldApplication_h2_h4_h2 (I := I) (M := M) hDim g s c
  have hdense : DenseRange
      (ccToHsLin (I := I) (M := M) g s (4 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g s (by positivity)
  change
    (((ccToHsLin (I := I) (M := M) g c (2 : ℝ)).comp
        (secondCovariantDerivativeApplicationLinearMap (I := I) (M := M) g s c Φ)).extendOfNorm
      (ccToHsLin (I := I) (M := M) g s (4 : ℝ)))
        ((ccToHsLin (I := I) (M := M) g s (4 : ℝ)) U) =
      ((ccToHsLin (I := I) (M := M) g c (2 : ℝ)).comp
        (secondCovariantDerivativeApplicationLinearMap (I := I) (M := M) g s c Φ)) U
  apply LinearMap.extendOfNorm_eq hdense
  refine ⟨C * A, ?_⟩
  intro V
  change
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g c (2 : ℝ)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 2) c Φ
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 s 2 V))‖ ≤
      (C * A) *
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (4 : ℝ) V‖
  simpa only [mul_assoc] using happ Φ V A hA hΦ



end DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Application

end
