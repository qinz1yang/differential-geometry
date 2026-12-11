module

public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.Application
public import DifferentialGeometry.Analysis.Sobolev.Multiplication

@[expose] public section

section
noncomputable section


namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open scoped ContDiff _root_.Manifold _root_.Topology BigOperators

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

end DifferentialGeometry.Analysis.Spectral
end
end

section
noncomputable section

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open scoped ContDiff _root_.Manifold _root_.Topology

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

def scalarCcMultiplication (g : SmoothRiemannianMetric I M) (n : ℕ) :
    SmoothCcTensor g 0 0 →ₗ[ℝ]
      (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 (n : ℝ) →L[ℝ]
        Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 (n : ℝ)) where
  toFun := appHs (I := I) (M := M) g 0 0 n
  map_add' S T := by
    apply ContinuousLinearMap.ext
    intro u
    exact appHs_add (I := I) (M := M) g 0 0 n S T u
  map_smul' a S := by
    apply ContinuousLinearMap.ext
    intro u
    exact appHs_smul (I := I) (M := M) g 0 0 n a S u

private theorem scalarCcMultiplication_bound (g : SmoothRiemannianMetric I M) (n : ℕ)
    (hn : Module.finrank ℝ E / 2 + 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SmoothCcTensor g 0 0,
      ‖scalarCcMultiplication (I := I) (M := M) g n S‖ ≤
        C * ‖ccToHsLin (I := I) (M := M) g 0 (n : ℝ) S‖ := by
  obtain ⟨C, hC, hprod⟩ := exists_norm_pointwiseMul_le_mul_norm (I := I) (M := M) g n hn
  refine ⟨C, hC, fun S => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg _))
  intro u
  refine (ccToHsLin_dense (I := I) (M := M) g 0 (by positivity : (0 : ℝ) ≤ n)).induction_on u
    (isClosed_le (Continuous.norm (scalarCcMultiplication (I := I) (M := M) g n S).continuous)
      (continuous_const.mul continuous_norm)) ?_
  intro T
  change ‖appHs (I := I) (M := M) g 0 0 n S (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 (n : ℝ) T)‖ ≤ _
  rw [appHs_apply_ccTensorToHs,
    ← DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply]
  exact hprod S T

theorem exists_scalarHsMul (g : SmoothRiemannianMetric I M) (n : ℕ)
    (hn : Module.finrank ℝ E / 2 + 1 ≤ n) :
    ∃ m : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 (n : ℝ) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 (n : ℝ) →L[ℝ]
        Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 (n : ℝ),
      ∀ S : SmoothCcTensor g 0 0,
        m (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 (n : ℝ) S) =
          appHs (I := I) (M := M) g 0 0 n S := by
  refine ⟨(scalarCcMultiplication (I := I) (M := M) g n).extendOfNorm
    (ccToHsLin (I := I) (M := M) g 0 (n : ℝ)), fun S => ?_⟩
  obtain ⟨C, _, hC⟩ := scalarCcMultiplication_bound (I := I) (M := M) g n hn
  exact LinearMap.extendOfNorm_eq
    (ccToHsLin_dense (I := I) (M := M) g 0 (by positivity : (0 : ℝ) ≤ n)) ⟨C, hC⟩ S

def scalarHsMul (g : SmoothRiemannianMetric I M) (n : ℕ)
    (hn : Module.finrank ℝ E / 2 + 1 ≤ n) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 (n : ℝ) →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 (n : ℝ) →L[ℝ]
        Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 (n : ℝ) :=
  (exists_scalarHsMul (I := I) (M := M) g n hn).choose

theorem scalarHsMul_apply_ccTensorToHs_left (g : SmoothRiemannianMetric I M) (n : ℕ)
    (hn : Module.finrank ℝ E / 2 + 1 ≤ n) (S : SmoothCcTensor g 0 0) :
    scalarHsMul (I := I) (M := M) g n hn
      (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 (n : ℝ) S) =
        appHs (I := I) (M := M) g 0 0 n S :=
  (exists_scalarHsMul (I := I) (M := M) g n hn).choose_spec S

theorem scalarHsMul_apply_ccTensorToHs (g : SmoothRiemannianMetric I M) (n : ℕ)
    (hn : Module.finrank ℝ E / 2 + 1 ≤ n) (S T : SmoothCcTensor g 0 0) :
    scalarHsMul (I := I) (M := M) g n hn
      (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 (n : ℝ) S)
      (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 (n : ℝ) T) =
        TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 (n : ℝ)
          (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 0 0 S T) := by
  rw [scalarHsMul_apply_ccTensorToHs_left, appHs_apply_ccTensorToHs,
    DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply]

end DifferentialGeometry.Analysis.Spectral
end
end
