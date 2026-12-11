module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.CovariantTensor.Lowering
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.PreHilbert
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

section

namespace DifferentialGeometry
namespace Analysis
namespace InnerProductSpace

theorem norm_sq_le_norm_mul_norm_of_inner_eq_neg
    {H₁ : Type*} [SeminormedAddCommGroup H₁]
    {H₂ : Type*} [SeminormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {u : H₁} {v w : H₂} (h : ‖u‖ ^ 2 = -inner ℝ w v) :
    ‖u‖ ^ 2 ≤ ‖w‖ * ‖v‖ := by
  calc
    ‖u‖ ^ 2 = -inner ℝ w v := h
    _ ≤ |inner ℝ w v| := neg_le_abs _
    _ ≤ ‖w‖ * ‖v‖ := abs_real_inner_le_norm w v

theorem norm_sq_le_norm_mul_of_inner_eq_neg
    {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u w : H} (h : ‖u‖ ^ 2 = -inner ℝ w u) :
    ‖u‖ ^ 2 ≤ ‖w‖ * ‖u‖ :=
  norm_sq_le_norm_mul_norm_of_inner_eq_neg h

theorem norm_le_norm_of_inner_eq_neg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u w : H} (h : ‖u‖ ^ 2 = -inner ℝ w u) (hu : u ≠ 0) :
    ‖u‖ ≤ ‖w‖ := by
  have hle := norm_sq_le_norm_mul_of_inner_eq_neg h
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  nlinarith

end InnerProductSpace
end Analysis
end DifferentialGeometry
end


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Analysis.Integration.L2.Pairing
open DifferentialGeometry.Geometry.Connection.CovariantGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
lemma tensorL2Norm_sq_toFun
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : Integration.L2.SmoothSections.SmoothCcTensor g r s) :
    tensorL2Norm (I := I) (M := M) g r s S.toFun ^ 2 =
      tensorL2Inner (I := I) (M := M) g r s S.toFun S.toFun := by
  rw [tensorL2Norm_def]
  exact Real.sq_sqrt (tensorL2Inner_nonneg (I := I) (M := M) g r s S.toFun)

omit [BoundarylessManifold I M] in
lemma tensorL2Inner_covGrad_self_eq_neg_rawConnLap_inner
    (g : SmoothRiemannianMetric I M) (T : Integration.L2.SmoothSections.SmoothCcTensor g 0 2) :
    tensorL2Inner (I := I) (M := M) g 0 (2 + 1)
        (covGrad (I := I) (M := M) g 0 2 T).toFun
        (covGrad (I := I) (M := M) g 0 2 T).toFun =
      - tensorL2Inner (I := I) (M := M) g 0 2
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T).toFun T.toFun :=
  tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawConnLap_covariantTensor
    (I := I) (M := M) g 2 T T

omit [BoundarylessManifold I M] in
theorem covGrad_l2NormSq_le_rawConnLap_mul_self
    (g : SmoothRiemannianMetric I M) (T : Integration.L2.SmoothSections.SmoothCcTensor g 0 2) :
    tensorL2Norm (I := I) (M := M) g 0 (2 + 1)
        (covGrad (I := I) (M := M) g 0 2 T).toFun ^ 2 ≤
      tensorL2Norm (I := I) (M := M) g 0 2
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T).toFun *
        tensorL2Norm (I := I) (M := M) g 0 2 T.toFun := by
  have hgreen :
      ‖(covGrad (I := I) (M := M) g 0 2 T)‖ ^ 2 =
        -inner ℝ (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T) T := by
    rw [Integration.L2.SmoothSections.SmoothCcTensor.norm_def, Integration.L2.SmoothSections.SmoothCcTensor.inner_def]
    rw [tensorL2Norm_sq_toFun (I := I) (M := M) g 0 (2 + 1)
      (covGrad (I := I) (M := M) g 0 2 T)]
    exact tensorL2Inner_covGrad_self_eq_neg_rawConnLap_inner (I := I) (M := M) g T
  have h :=
    @DifferentialGeometry.Analysis.InnerProductSpace.norm_sq_le_norm_mul_norm_of_inner_eq_neg
      (Integration.L2.SmoothSections.SmoothCcTensor g 0 (2 + 1))
      (DifferentialGeometry.Analysis.Integration.L2.SmoothSections.instSeminormedAddCommGroup)
      (Integration.L2.SmoothSections.SmoothCcTensor g 0 2)
      (DifferentialGeometry.Analysis.Integration.L2.SmoothSections.instSeminormedAddCommGroup)
      (DifferentialGeometry.Analysis.Integration.L2.SmoothSections.instInnerProductSpace)
      (covGrad (I := I) (M := M) g 0 2 T) T
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T) hgreen
  rw [Integration.L2.SmoothSections.SmoothCcTensor.norm_def, Integration.L2.SmoothSections.SmoothCcTensor.norm_def,
    Integration.L2.SmoothSections.SmoothCcTensor.norm_def] at h
  exact h

omit [BoundarylessManifold I M] in
theorem covGrad_l2Norm_le_geomMean
    (g : SmoothRiemannianMetric I M) (T : Integration.L2.SmoothSections.SmoothCcTensor g 0 2) :
    tensorL2Norm (I := I) (M := M) g 0 (2 + 1)
        (covGrad (I := I) (M := M) g 0 2 T).toFun ≤
      Real.sqrt
        (tensorL2Norm (I := I) (M := M) g 0 2
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T).toFun *
          tensorL2Norm (I := I) (M := M) g 0 2 T.toFun) := by
  have hsq := covGrad_l2NormSq_le_rawConnLap_mul_self (I := I) (M := M) g T
  have hnn : 0 ≤ tensorL2Norm (I := I) (M := M) g 0 (2 + 1)
      (covGrad (I := I) (M := M) g 0 2 T).toFun :=
    tensorL2Norm_nonneg (I := I) (M := M) g 0 (2 + 1) _
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hsq

end Elliptic
end Analysis
end DifferentialGeometry

end
