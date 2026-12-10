module

public import DifferentialGeometry.Geometry.Connection.MetricTrace.Naturality
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalTerm.CoefficientContractionBounds

public section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Geometry.Metric.Contraction
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem cometricDoubleTraceFib_eq_sum_curry (g₀ : SmoothRiemannianMetric I M) (b : ℕ)
    (x : M) (D : Tensor0SSpace (b + 2) I x) :
    (show Tensor0SSpace (b + 2) I x →L[ℝ] Tensor0SSpace b I x from
        (cometricDoubleTraceField (I := I) g₀ b).toSection x) D =
      ∑ k : Fin (Module.finrank ℝ E),
        tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) b x
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (b + 1) x D
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
              (CometricDoubleTrace.cometricLmodel (I := I) g₀ x
                (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k)))))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            ((Module.finBasis ℝ E) k)) := by
  classical
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  beta_reduce
  rw [show (show Tensor0SSpace (b + 2) I x →L[ℝ] Tensor0SSpace b I x from
        (cometricDoubleTraceField (I := I) g₀ b).toSection x) D =
      CometricDoubleTrace.cometricDoubleTraceFib (I := I) g₀ b x D from rfl]
  nth_rewrite 2 [← Tensor0SSpace.toModelL_apply (s := b) (x := x)]
  rw [map_sum (Tensor0SSpace.toModelL b x)]
  rw [cometricDoubleTraceFib_toModel, modelDoubleTrace_apply (E := E) b
    (CometricDoubleTrace.cometricLmodel (I := I) g₀ x)]
  simp only [sum_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Tensor0SSpace.toModelL_apply]
  rw [tensor0S_curry_toModel_apply (I := I) (M := M)
    (T := tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (b + 1) x D
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
        (CometricDoubleTrace.cometricLmodel (I := I) g₀ x
          (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)))))
    (v0 := ((Module.finBasis ℝ E) k)) (vs := m)]
  rw [tensor0S_curry_toModel_apply (I := I) (M := M) (T := D)
    (v0 := CometricDoubleTrace.cometricLmodel (I := I) g₀ x
      (DifferentialGeometry.Geometry.TensorField.Algebra.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
        ((Module.finBasis ℝ E).cDualBasis k)))
    (vs := Fin.cons ((Module.finBasis ℝ E) k) m)]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem toModel_slotExtend_two_apply (g₀ : SmoothRiemannianMetric I M) (b s : ℕ)
    (Φ : SmoothCcTensor g₀ b s) (x : M) (D : Tensor0SSpace (b + 2) I x) (a c : E)
    (m : Fin s → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace (b + 2) I x →L[ℝ] Tensor0SSpace (s + 2) I x from
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (b + 1) (s + 1)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ b s Φ)).toSection x) D)
        (Fin.cons a (Fin.cons c m)) =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x)
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) b x
            (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (b + 1) x D
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm a))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm c))) m := by
  rw [show (show Tensor0SSpace (b + 2) I x →L[ℝ] Tensor0SSpace (s + 2) I x from
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (b + 1) (s + 1)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ b s Φ)).toSection x) D =
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) (b + 1) (s + 1) x
        (show Tensor0SSpace (b + 1) I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ b s Φ).toSection x) D from rfl]
  rw [DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.slotExtendFib_apply_eval (I := I) (M := M) (b + 1) (s + 1) x
    (show Tensor0SSpace (b + 1) I x →L[ℝ] Tensor0SSpace (s + 1) I x from
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ b s Φ).toSection x) D a (Fin.cons c m)]
  rw [show (show Tensor0SSpace (b + 1) I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ b s Φ).toSection x)
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (b + 1) x D
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm a)) =
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtendPointwise (I := I) (M := M) b s x
        (show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x)
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (b + 1) x D
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm a)) from rfl]
  rw [DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.slotExtendFib_apply_eval (I := I) (M := M) b s x
    (show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x)
    (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) (b + 1) x D
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm a)) c m]

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem cometricDoubleTraceFib_comp_slotExtend_two_eq (g₀ : SmoothRiemannianMetric I M) (b s : ℕ)
    (Φ : SmoothCcTensor g₀ b s) (x : M) :
    (show Tensor0SSpace (s + 2) I x →L[ℝ] Tensor0SSpace s I x from
          (cometricDoubleTraceField (I := I) g₀ s).toSection x).comp
        (show Tensor0SSpace (b + 2) I x →L[ℝ] Tensor0SSpace (s + 2) I x from
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (b + 1) (s + 1)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ b s Φ)).toSection x) =
      (show Tensor0SSpace b I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x).comp
        (show Tensor0SSpace (b + 2) I x →L[ℝ] Tensor0SSpace b I x from
          (cometricDoubleTraceField (I := I) g₀ b).toSection x) := by
  simpa only [cometricDoubleTraceField_toSection] using
    DifferentialGeometry.Geometry.Connection.cometricDoubleTraceFib_comp_slotExtend_slotExtend
      (I := I) (M := M) g₀ b s Φ x


omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem cometricDoubleTrace_operatorFieldApplication_slotExtend_two_comm (g₀ : SmoothRiemannianMetric I M) (b s : ℕ)
    (Φ : SmoothCcTensor g₀ b s) (V : SmoothCcTensor g₀ 0 (b + 2)) :
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (s + 2) s (cometricDoubleTraceField (I := I) g₀ s)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (b + 2) (s + 2)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (b + 1) (s + 1)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ b s Φ)) V) =
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b s Φ
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (b + 2) b (cometricDoubleTraceField (I := I) g₀ b)
          V) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  simp only [DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApplication_toSection]
  rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
    cometricDoubleTraceFib_comp_slotExtend_two_eq (I := I) g₀ b s Φ x]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem cometricTrace_ccOperatorFieldComp (g₀ : SmoothRiemannianMetric I M) (r b s : ℕ)
    (Φ : SmoothCcTensor g₀ b s) (V : SmoothCcTensor g₀ r (b + 2)) :
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ r (s + 2) s
        (cometricDoubleTraceField (I := I) g₀ s)
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ r (b + 2) (s + 2)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (b + 1) (s + 1)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ b s Φ)) V) =
      DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ r b s Φ
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ r (b + 2) b
          (cometricDoubleTraceField (I := I) g₀ b) V) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  simp only [DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_toSection]
  rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
    cometricDoubleTraceFib_comp_slotExtend_two_eq (I := I) g₀ b s Φ x]

omit [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem rawTensorConnLap_operatorFieldApplication_comm_of_rank (g₀ : SmoothRiemannianMetric I M) (b s : ℕ)
    (Φ : SmoothCcTensor g₀ b s) (W : SmoothCcTensor g₀ 0 b) :
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b s Φ W) =
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b s Φ (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 b W)
      + DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (s + 2) s (cometricDoubleTraceField (I := I) g₀ s)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b (s + 2)
            (covGrad (I := I) (M := M) g₀ b (s + 1) (covGrad (I := I) (M := M) g₀ b s Φ)) W)
      + DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (s + 2) s (cometricDoubleTraceField (I := I) g₀ s)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (b + 1) (s + 2)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ b (s + 1) (covGrad (I := I) (M := M) g₀ b s Φ))
            (covGrad (I := I) (M := M) g₀ 0 b W))
      + DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (s + 2) s (cometricDoubleTraceField (I := I) g₀ s)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (b + 1) (s + 2)
            (covGrad (I := I) (M := M) g₀ (b + 1) (s + 1)
              (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ b s Φ))
            (covGrad (I := I) (M := M) g₀ 0 b W)) := by
  classical
  rw [rawTensorConnLapSmooth_eq_operatorFieldApplication_cometricDoubleTrace_of_rank (I := I) g₀ s
    (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b s Φ W)]
  have h1 : covGrad (I := I) (M := M) g₀ 0 s (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b s Φ W) =
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b (s + 1) (covGrad (I := I) (M := M) g₀ b s Φ) W +
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (b + 1) (s + 1)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ b s Φ)
          (covGrad (I := I) (M := M) g₀ 0 b W) :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Calculus.covGrad_operatorFieldApply_eq (I := I) (M := M) g₀ b s Φ W
  have hA : covGrad (I := I) (M := M) g₀ 0 (s + 1)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b (s + 1) (covGrad (I := I) (M := M) g₀ b s Φ) W) =
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b (s + 2)
          (covGrad (I := I) (M := M) g₀ b (s + 1) (covGrad (I := I) (M := M) g₀ b s Φ)) W +
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (b + 1) (s + 2)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ b (s + 1) (covGrad (I := I) (M := M) g₀ b s Φ))
          (covGrad (I := I) (M := M) g₀ 0 b W) :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Calculus.covGrad_operatorFieldApply_eq (I := I) (M := M) g₀ b (s + 1)
      (covGrad (I := I) (M := M) g₀ b s Φ) W
  have hB : covGrad (I := I) (M := M) g₀ 0 (s + 1)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (b + 1) (s + 1)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ b s Φ)
          (covGrad (I := I) (M := M) g₀ 0 b W)) =
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (b + 1) (s + 2)
          (covGrad (I := I) (M := M) g₀ (b + 1) (s + 1) (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ b s Φ))
          (covGrad (I := I) (M := M) g₀ 0 b W) +
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (b + 2) (s + 2)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (b + 1) (s + 1) (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ b s Φ))
          (covGrad (I := I) (M := M) g₀ 0 (b + 1) (covGrad (I := I) (M := M) g₀ 0 b W)) :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Calculus.covGrad_operatorFieldApply_eq (I := I) (M := M) g₀ (b + 1) (s + 1)
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ b s Φ)
      (covGrad (I := I) (M := M) g₀ 0 b W)
  have hexp : iteratedCovGrad (I := I) g₀ 0 s 2 (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b s Φ W) =
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b (s + 2)
          (covGrad (I := I) (M := M) g₀ b (s + 1) (covGrad (I := I) (M := M) g₀ b s Φ)) W +
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (b + 1) (s + 2)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ b (s + 1) (covGrad (I := I) (M := M) g₀ b s Φ))
          (covGrad (I := I) (M := M) g₀ 0 b W) +
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (b + 1) (s + 2)
          (covGrad (I := I) (M := M) g₀ (b + 1) (s + 1) (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ b s Φ))
          (covGrad (I := I) (M := M) g₀ 0 b W) +
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (b + 2) (s + 2)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (b + 1) (s + 1) (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ b s Φ))
          (covGrad (I := I) (M := M) g₀ 0 (b + 1) (covGrad (I := I) (M := M) g₀ 0 b W)) := by
    have hxeq : iteratedCovGrad (I := I) g₀ 0 s 2 (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b s Φ W)
      =
        covGrad (I := I) (M := M) g₀ 0 (s + 1)
          (covGrad (I := I) (M := M) g₀ 0 s (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ b s Φ W)) :=
            rfl
    rw [hxeq, h1, covGrad_add, hA, hB]
    abel
  rw [hexp]
  simp only [DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.operatorFieldApplication_add_right]
  rw [cometricDoubleTrace_operatorFieldApplication_slotExtend_two_comm (I := I) g₀ b s Φ
    (covGrad (I := I) (M := M) g₀ 0 (b + 1) (covGrad (I := I) (M := M) g₀ 0 b W))]
  rw [show DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (b + 2) b
    (cometricDoubleTraceField (I := I) g₀ b)
        (covGrad (I := I) (M := M) g₀ 0 (b + 1) (covGrad (I := I) (M := M) g₀ 0 b W)) =
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 b W from by
    rw [rawTensorConnLapSmooth_eq_operatorFieldApplication_cometricDoubleTrace_of_rank (I := I) g₀ b W]
    rfl]
  abel

omit [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem rawConnLap_iteratedCovGrad_two_comm (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (S : SmoothCcTensor g₀ 0 s) :
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 (s + 2) (iteratedCovGrad (I := I) g₀ 0 s 2 S) =
      iteratedCovGrad (I := I) g₀ 0 s 2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S)
      + covGrad (I := I) (M := M) g₀ 0 (s + 1) (pointwiseTensorCurv (I := I) (M := M) g₀ s S)
      + pointwiseTensorCurv (I := I) (M := M) g₀ (s + 1) (covGrad (I := I) (M := M) g₀ 0 s S) := by
  have hxeq : iteratedCovGrad (I := I) g₀ 0 s 2 S =
      covGrad (I := I) (M := M) g₀ 0 (s + 1) (covGrad (I := I) (M := M) g₀ 0 s S) := rfl
  rw [hxeq]
  rw [pointwiseTensorCurv_commutator_eq (I := I) (M := M) g₀ (s + 1)
    (covGrad (I := I) (M := M) g₀ 0 s S)]
  rw [pointwiseTensorCurv_commutator_eq (I := I) (M := M) g₀ s S]
  rw [covGrad_add]
  have hxeq2 : iteratedCovGrad (I := I) g₀ 0 s 2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S) =
      covGrad (I := I) (M := M) g₀ 0 (s + 1)
        (covGrad (I := I) (M := M) g₀ 0 s (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S)) := rfl
  rw [hxeq2]

omit [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem rawConnLap_operatorFieldApplication_iteratedCovGrad_two_comm (g₀ : SmoothRiemannianMetric I M) (s t : ℕ)
    (C : SmoothCcTensor g₀ (s + 2) t) (S : SmoothCcTensor g₀ 0 s) :
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 t
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (s + 2) t C (iteratedCovGrad (I := I) g₀ 0 s 2 S))
          =
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (s + 2) t C
          (iteratedCovGrad (I := I) g₀ 0 s 2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 s S))
      + DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (s + 2) t C
          (covGrad (I := I) (M := M) g₀ 0 (s + 1) (pointwiseTensorCurv (I := I) (M := M) g₀ s S))
      + DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (s + 2) t C
          (pointwiseTensorCurv (I := I) (M := M) g₀ (s + 1) (covGrad (I := I) (M := M) g₀ 0 s S))
      + DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (t + 2) t (cometricDoubleTraceField (I := I) g₀ t)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (s + 2) (t + 2)
            (covGrad (I := I) (M := M) g₀ (s + 2) (t + 1)
              (covGrad (I := I) (M := M) g₀ (s + 2) t C))
            (iteratedCovGrad (I := I) g₀ 0 s 2 S))
      + DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (t + 2) t (cometricDoubleTraceField (I := I) g₀ t)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (s + 2 + 1) (t + 2)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (s + 2) (t + 1)
              (covGrad (I := I) (M := M) g₀ (s + 2) t C))
            (covGrad (I := I) (M := M) g₀ 0 (s + 2) (iteratedCovGrad (I := I) g₀ 0 s 2 S)))
      + DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (t + 2) t (cometricDoubleTraceField (I := I) g₀ t)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ (s + 2 + 1) (t + 2)
            (covGrad (I := I) (M := M) g₀ (s + 2 + 1) (t + 1)
              (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g₀ (s + 2) t C))
            (covGrad (I := I) (M := M) g₀ 0 (s + 2) (iteratedCovGrad (I := I) g₀ 0 s 2 S))) := by
  rw [rawTensorConnLap_operatorFieldApplication_comm_of_rank (I := I) g₀ (s + 2) t C
    (iteratedCovGrad (I := I) g₀ 0 s 2 S)]
  rw [rawConnLap_iteratedCovGrad_two_comm (I := I) g₀ s S]
  rw [DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.operatorFieldApplication_add_right, DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.operatorFieldApplication_add_right]


theorem commutator_roughLaplacian_operatorFieldApply_norm_le
    (g : SmoothRiemannianMetric I M) (C : SmoothCcTensor g 4 2)
    (T0 : SmoothCcTensor g 0 2) (Kc : ℕ → ℝ) (dc : ℕ)
    (htame : ∀ i, ‖iteratedCovGrad (I := I) g 4 2 i C‖ ≤
      Kc i * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g ((i + dc : ℕ) : ℝ) T0‖))
    (S : SmoothCcTensor g 0 2)
    (hS : ∃ p, S = oneMinusConnLapSmoothIter (I := I) g 0 2 p T0) :
    ∃ CE : ℕ → ℝ, (∀ j, 0 ≤ CE j) ∧
      ∀ j, ‖iteratedCovGrad (I := I) g 0 2 j
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2
              (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
                (iteratedCovGrad (I := I) g 0 2 2 S)) -
            DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
              (iteratedCovGrad (I := I) g 0 2 2
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 S)))‖ ≤
        CE j * ‖smoothCcToTensorHs (I := I) (M := M) g ((j + 3 : ℕ) : ℝ) S‖ := by
  classical
  obtain ⟨p, rfl⟩ := hS
  let a : ℕ := 4 * Module.finrank ℝ E + 10
  have ha : 4 * Module.finrank ℝ E + 10 ≤ a := le_rfl
  let R0 : ℝ := ‖smoothCcToTensorHs (I := I) (M := M) g (((a : ℕ) : ℝ) + 2) T0‖
  have hball : ‖smoothCcToTensorHs (I := I) (M := M) g (((a : ℕ) : ℝ) + 2) T0‖ ≤ R0 :=
    le_rfl
  have hT0_norm_nn : ∀ σ : ℝ, 0 ≤ ‖smoothCcToTensorHs (I := I) (M := M) g σ T0‖ :=
    fun σ => norm_nonneg _
  have hKc_nn : ∀ i, 0 ≤ Kc i := by
    intro i
    have hden : 0 < 1 + ‖smoothCcToTensorHs (I := I) (M := M) g ((i + dc : ℕ) : ℝ) T0‖ := by
      linarith [hT0_norm_nn ((i + dc : ℕ) : ℝ)]
    have hprod : 0 ≤ Kc i * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g
        ((i + dc : ℕ) : ℝ) T0‖) := le_trans (norm_nonneg _) (htame i)
    by_contra hneg
    have hlt : Kc i < 0 := lt_of_not_ge hneg
    nlinarith [mul_neg_of_neg_of_pos hlt hden]
  let Cbr : ℕ → ℝ := fun m =>
    (exists_iteratedCovGrad_sum_le_smoothCcToTensorHs (I := I) (M := M) g m).choose
  have hCbr_nn : ∀ m, 0 ≤ Cbr m := fun m =>
    (exists_iteratedCovGrad_sum_le_smoothCcToTensorHs (I := I) (M := M) g m).choose_spec.1
  have hCbr : ∀ (m : ℕ) (Z : SmoothCcTensor g 0 2),
      ∑ j ∈ Finset.range (m + 1), ‖iteratedCovGrad (I := I) g 0 2 j Z‖ ≤
        Cbr m * ‖smoothCcToTensorHs (I := I) (M := M) g ((m : ℕ) : ℝ) Z‖ := fun m Z =>
    (exists_iteratedCovGrad_sum_le_smoothCcToTensorHs (I := I) (M := M) g m).choose_spec.2 Z
  let S : SmoothCcTensor g 0 2 := oneMinusConnLapSmoothIter (I := I) g 0 2 p T0
  have hSjet : ∀ m, ‖iteratedCovGrad (I := I) g 0 2 m S‖ ≤
      Cbr m * ‖smoothCcToTensorHs (I := I) (M := M) g ((m : ℕ) : ℝ) S‖ := by
    intro m
    refine le_trans ?_ (hCbr m S)
    exact Finset.single_le_sum (f := fun k => ‖iteratedCovGrad (I := I) g 0 2 k S‖)
      (fun k _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  let Wdata : SmoothCcTensor g 0 4 := iteratedCovGrad (I := I) g 0 2 2 S
  let Wdata3 : SmoothCcTensor g 0 5 := covGrad (I := I) (M := M) g 0 4 Wdata
  let W2 : SmoothCcTensor g 0 4 :=
    covGrad (I := I) (M := M) g 0 3 (pointwiseTensorCurv (I := I) (M := M) g 2 S)
  let W3 : SmoothCcTensor g 0 4 :=
    pointwiseTensorCurv (I := I) (M := M) g 3 (covGrad (I := I) (M := M) g 0 2 S)
  obtain ⟨Kptc2, hKptc2_nn, hKptc2⟩ :=
    exists_iteratedCovGrad_pointwiseTensorCurv_l2Norm_le (I := I) (M := M) g 2
  obtain ⟨Kptc3, hKptc3_nn, hKptc3⟩ :=
    exists_iteratedCovGrad_pointwiseTensorCurv_l2Norm_le (I := I) (M := M) g 3
  let Kw2 : ℕ → ℝ := fun l => Kptc2 (1 + l) * Cbr (l + 2)
  have hKw2_nn : ∀ l, 0 ≤ Kw2 l := fun l =>
    mul_nonneg (hKptc2_nn _) (hCbr_nn _)
  have hW2 : ∀ l, ‖iteratedCovGrad (I := I) g 0 4 l W2‖ ≤
      Kw2 l * ‖smoothCcToTensorHs (I := I) (M := M) g ((l + 2 : ℕ) : ℝ) S‖ := by
    intro l
    have hcomp : ‖iteratedCovGrad (I := I) g 0 4 l W2‖ =
        ‖iteratedCovGrad (I := I) g 0 3 (1 + l)
          (pointwiseTensorCurv (I := I) (M := M) g 2 S)‖ := by
      rw [show W2 = iteratedCovGrad (I := I) g 0 3 1
          (pointwiseTensorCurv (I := I) (M := M) g 2 S) from rfl]
      exact DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_comp_norm_rs (I := I) g (r := 0) 3 1 l
        (pointwiseTensorCurv (I := I) (M := M) g 2 S)
    rw [hcomp]
    refine le_trans (hKptc2 (1 + l) S) ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hKptc2_nn _)
    rw [show (1 + l + 2 : ℕ) = (l + 2) + 1 from by omega]
    exact hCbr (l + 2) S
  let Kw3 : ℕ → ℝ := fun l => Kptc3 l * Cbr (l + 2)
  have hKw3_nn : ∀ l, 0 ≤ Kw3 l := fun l =>
    mul_nonneg (hKptc3_nn _) (hCbr_nn _)
  have hW3 : ∀ l, ‖iteratedCovGrad (I := I) g 0 4 l W3‖ ≤
      Kw3 l * ‖smoothCcToTensorHs (I := I) (M := M) g ((l + 2 : ℕ) : ℝ) S‖ := by
    intro l
    refine le_trans (hKptc3 l (covGrad (I := I) (M := M) g 0 2 S)) ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hKptc3_nn _)
    have hstep : (∑ b ∈ Finset.range (l + 2),
          ‖iteratedCovGrad (I := I) g 0 3 b (covGrad (I := I) (M := M) g 0 2 S)‖) ≤
        ∑ k ∈ Finset.range (l + 2 + 1), ‖iteratedCovGrad (I := I) g 0 2 k S‖ := by
      have heq : (∑ b ∈ Finset.range (l + 2),
            ‖iteratedCovGrad (I := I) g 0 3 b (covGrad (I := I) (M := M) g 0 2 S)‖) =
          ∑ b ∈ Finset.range (l + 2), ‖iteratedCovGrad (I := I) g 0 2 (b + 1) S‖ := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        have hac : ‖iteratedCovGrad (I := I) g 0 3 b
            (covGrad (I := I) (M := M) g 0 2 S)‖ =
            ‖iteratedCovGrad (I := I) g 0 2 (1 + b) S‖ :=
          DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_comp_norm_rs (I := I) g (r := 0) 2 1 b S
        rw [hac, show (1 + b : ℕ) = (b + 1 : ℕ) from by omega]
      rw [heq]
      have hsr := Finset.sum_range_succ' (fun k => ‖iteratedCovGrad (I := I) g 0 2 k S‖) (l + 2)
      have h0 : 0 ≤ ‖iteratedCovGrad (I := I) g 0 2 0 S‖ := norm_nonneg _
      linarith [hsr, h0]
    refine le_trans hstep ?_
    exact hCbr (l + 2) S
  let Kwdata : ℕ → ℝ := fun l => Cbr (l + 2)
  have hKwdata_nn : ∀ l, 0 ≤ Kwdata l := fun l => hCbr_nn _
  have hWdata : ∀ l, ‖iteratedCovGrad (I := I) g 0 4 l Wdata‖ ≤
      Kwdata l * ‖smoothCcToTensorHs (I := I) (M := M) g ((l + 2 : ℕ) : ℝ) S‖ := by
    intro l
    have heq : ‖iteratedCovGrad (I := I) g 0 4 l Wdata‖ =
        ‖iteratedCovGrad (I := I) g 0 2 (2 + l) S‖ := by
      rw [show Wdata = iteratedCovGrad (I := I) g 0 2 2 S from rfl]
      exact DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_comp_norm_rs (I := I) g (r := 0) 2 2 l S
    rw [heq, show (2 + l : ℕ) = (l + 2 : ℕ) from by omega]
    exact hSjet (l + 2)
  let Kwdata3 : ℕ → ℝ := fun l => Cbr (l + 3)
  have hKwdata3_nn : ∀ l, 0 ≤ Kwdata3 l := fun l => hCbr_nn _
  have hWdata3 : ∀ l, ‖iteratedCovGrad (I := I) g 0 5 l Wdata3‖ ≤
      Kwdata3 l * ‖smoothCcToTensorHs (I := I) (M := M) g ((l + 3 : ℕ) : ℝ) S‖ := by
    intro l
    have heq : ‖iteratedCovGrad (I := I) g 0 5 l Wdata3‖ =
        ‖iteratedCovGrad (I := I) g 0 2 (3 + l) S‖ := by
      rw [show Wdata3 = iteratedCovGrad (I := I) g 0 2 3 S from rfl]
      exact DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_comp_norm_rs (I := I) g (r := 0) 2 3 l S
    rw [heq, show (3 + l : ℕ) = (l + 3 : ℕ) from by omega]
    exact hSjet (l + 3)
  let KcC : ℕ → ℝ := fun i => Kc i *
    (1 + ‖smoothCcToTensorHs (I := I) (M := M) g ((i + dc : ℕ) : ℝ) T0‖)
  have hKcC_nn : ∀ i, 0 ≤ KcC i := fun i =>
    mul_nonneg (hKc_nn i) (by linarith [hT0_norm_nn ((i + dc : ℕ) : ℝ)])
  have hC_tame : ∀ i, ‖iteratedCovGrad (I := I) g 4 2 i C‖ ≤
      KcC i * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g ((i + 2 : ℕ) : ℝ) T0‖) := by
    intro i
    have hle1 : (1 : ℝ) ≤ 1 + ‖smoothCcToTensorHs (I := I) (M := M) g
        ((i + 2 : ℕ) : ℝ) T0‖ := by linarith [hT0_norm_nn ((i + 2 : ℕ) : ℝ)]
    calc
      ‖iteratedCovGrad (I := I) g 4 2 i C‖ ≤ KcC i := htame i
      _ ≤ KcC i * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g
            ((i + 2 : ℕ) : ℝ) T0‖) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 (hKcC_nn i)
  let C4 : SmoothCcTensor g 4 4 :=
    covGrad (I := I) (M := M) g 4 3 (covGrad (I := I) (M := M) g 4 2 C)
  let KcC4 : ℕ → ℝ := fun i => Kc (i + 2) *
    (1 + ‖smoothCcToTensorHs (I := I) (M := M) g ((i + 2 + dc : ℕ) : ℝ) T0‖)
  have hKcC4_nn : ∀ i, 0 ≤ KcC4 i := fun i =>
    mul_nonneg (hKc_nn _) (by linarith [hT0_norm_nn ((i + 2 + dc : ℕ) : ℝ)])
  have hC4_tame : ∀ i, ‖iteratedCovGrad (I := I) g 4 4 i C4‖ ≤
      KcC4 i * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g ((i + 2 : ℕ) : ℝ) T0‖) := by
    intro i
    have hcomp : ‖iteratedCovGrad (I := I) g 4 4 i C4‖ =
        ‖iteratedCovGrad (I := I) g 4 2 (i + 2) C‖ := by
      rw [show C4 = iteratedCovGrad (I := I) g 4 2 2 C from rfl]
      rw [DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_comp_norm_rs (I := I) g (r := 4) 2 2 i C]
      rw [Nat.add_comm 2 i]
    rw [hcomp]
    have hle1 : (1 : ℝ) ≤ 1 + ‖smoothCcToTensorHs (I := I) (M := M) g
        ((i + 2 : ℕ) : ℝ) T0‖ := by linarith [hT0_norm_nn ((i + 2 : ℕ) : ℝ)]
    calc
      ‖iteratedCovGrad (I := I) g 4 2 (i + 2) C‖ ≤ KcC4 i := by
        simpa only [KcC4] using htame (i + 2)
      _ ≤ KcC4 i * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g
            ((i + 2 : ℕ) : ℝ) T0‖) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 (hKcC4_nn i)
  let C5 : SmoothCcTensor g 5 4 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 4 3 (covGrad (I := I) (M := M) g 4 2 C)
  let C6 : SmoothCcTensor g 5 4 :=
    covGrad (I := I) (M := M) g 5 3 (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 4 2 C)
  let KcC5 : ℕ → ℝ := fun i => Real.sqrt (Module.finrank ℝ E) *
    (Kc (i + 1) * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g ((i + 1 + dc : ℕ) : ℝ) T0‖))
  have hKcC5_nn : ∀ i, 0 ≤ KcC5 i := fun i =>
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (hKc_nn _)
      (by linarith [hT0_norm_nn ((i + 1 + dc : ℕ) : ℝ)]))
  have hC5_tame : ∀ i, ‖iteratedCovGrad (I := I) g 5 4 i C5‖ ≤
      KcC5 i * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g ((i + 2 : ℕ) : ℝ) T0‖) := by
    intro i
    have hle1 : (1 : ℝ) ≤ 1 + ‖smoothCcToTensorHs (I := I) (M := M) g
        ((i + 2 : ℕ) : ℝ) T0‖ := by linarith [hT0_norm_nn ((i + 2 : ℕ) : ℝ)]
    have hslot : ‖iteratedCovGrad (I := I) g 5 4 i C5‖ ≤
        Real.sqrt (Module.finrank ℝ E) *
          ‖iteratedCovGrad (I := I) g 4 3 i
            (show SmoothCcTensor g 4 3 from covGrad (I := I) (M := M) g 4 2 C)‖ := by
      rw [show C5 = DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 4 3
          (show SmoothCcTensor g 4 3 from covGrad (I := I) (M := M) g 4 2 C) from rfl]
      exact iteratedCovGrad_slotExtend_norm_le (I := I) (M := M) g 4 3 i
        (show SmoothCcTensor g 4 3 from covGrad (I := I) (M := M) g 4 2 C)
    have hcomp : ‖iteratedCovGrad (I := I) g 4 3 i
        (show SmoothCcTensor g 4 3 from covGrad (I := I) (M := M) g 4 2 C)‖ =
        ‖iteratedCovGrad (I := I) g 4 2 (i + 1) C‖ := by
      change ‖iteratedCovGrad (I := I) g 4 (2 + 1) i
          (iteratedCovGrad (I := I) g 4 2 1 C)‖ =
        ‖iteratedCovGrad (I := I) g 4 2 (i + 1) C‖
      rw [DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_comp_norm_rs (I := I) g (r := 4) 2 1 i C]
      rw [Nat.add_comm 1 i]
    rw [hcomp] at hslot
    calc
      ‖iteratedCovGrad (I := I) g 5 4 i C5‖ ≤
          Real.sqrt (Module.finrank ℝ E) * ‖iteratedCovGrad (I := I) g 4 2 (i + 1) C‖ := hslot
      _ ≤ Real.sqrt (Module.finrank ℝ E) *
          (Kc (i + 1) * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g
            ((i + 1 + dc : ℕ) : ℝ) T0‖)) := by
        exact mul_le_mul_of_nonneg_left (htame (i + 1)) (Real.sqrt_nonneg _)
      _ = KcC5 i := rfl
      _ ≤ KcC5 i * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g
            ((i + 2 : ℕ) : ℝ) T0‖) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 (hKcC5_nn i)
  have hC6_tame : ∀ i, ‖iteratedCovGrad (I := I) g 5 4 i C6‖ ≤
      KcC5 i * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g ((i + 2 : ℕ) : ℝ) T0‖) := by
    intro i
    have hle1 : (1 : ℝ) ≤ 1 + ‖smoothCcToTensorHs (I := I) (M := M) g
        ((i + 2 : ℕ) : ℝ) T0‖ := by linarith [hT0_norm_nn ((i + 2 : ℕ) : ℝ)]
    have hcomp : ‖iteratedCovGrad (I := I) g 5 4 i C6‖ =
        ‖iteratedCovGrad (I := I) g 5 3 (i + 1)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 4 2 C)‖ := by
      rw [show C6 = iteratedCovGrad (I := I) g 5 3 1
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 4 2 C) from rfl]
      rw [DifferentialGeometry.Analysis.Spectral.iteratedCovGrad_comp_norm_rs (I := I) g (r := 5) 3 1 i
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 4 2 C)]
      rw [Nat.add_comm 1 i]
    rw [hcomp]
    refine le_trans (iteratedCovGrad_slotExtend_norm_le (I := I) (M := M) g 4 2 (i + 1) C) ?_
    calc
      Real.sqrt (Module.finrank ℝ E) * ‖iteratedCovGrad (I := I) g 4 2 (i + 1) C‖ ≤
          Real.sqrt (Module.finrank ℝ E) *
            (Kc (i + 1) * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g
              ((i + 1 + dc : ℕ) : ℝ) T0‖)) := by
        exact mul_le_mul_of_nonneg_left (htame (i + 1)) (Real.sqrt_nonneg _)
      _ = KcC5 i := rfl
      _ ≤ KcC5 i * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g
            ((i + 2 : ℕ) : ℝ) T0‖) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 (hKcC5_nn i)
  let DT2 : SmoothCcTensor g 4 2 := DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g 2
  let KcDT : ℕ → ℝ := fun i => ‖iteratedCovGrad (I := I) g 4 2 i DT2‖
  have hKcDT_nn : ∀ i, 0 ≤ KcDT i := fun i => norm_nonneg _
  have hDT_tame : ∀ i, ‖iteratedCovGrad (I := I) g 4 2 i DT2‖ ≤
      KcDT i * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g ((i + 2 : ℕ) : ℝ) T0‖) := by
    intro i
    have hle1 : (1 : ℝ) ≤ 1 + ‖smoothCcToTensorHs (I := I) (M := M) g
        ((i + 2 : ℕ) : ℝ) T0‖ := by linarith [hT0_norm_nn ((i + 2 : ℕ) : ℝ)]
    calc
      ‖iteratedCovGrad (I := I) g 4 2 i DT2‖ = KcDT i := rfl
      _ ≤ KcDT i * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g
            ((i + 2 : ℕ) : ℝ) T0‖) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 (hKcDT_nn i)
  obtain ⟨CE2, hCE2_nn, hCE2⟩ :=
    coeffContract_Hs_bound (I := I) (M := M) g a ha (R₀ := R0) 4 2 2
      (by norm_num) (by norm_num) KcC hKcC_nn Kw2 hKw2_nn
  obtain ⟨CE3, hCE3_nn, hCE3⟩ :=
    coeffContract_Hs_bound (I := I) (M := M) g a ha (R₀ := R0) 4 2 2
      (by norm_num) (by norm_num) KcC hKcC_nn Kw3 hKw3_nn
  obtain ⟨Cm4, hCm4_nn, hCm4⟩ :=
    coeffContract_iteratedCovGrad_jet_bound (I := I) (M := M) g a ha (R₀ := R0) 4 4 2 2
      (by norm_num) (by norm_num) KcC4 hKcC4_nn Kwdata hKwdata_nn
  obtain ⟨Cm5, hCm5_nn, hCm5⟩ :=
    coeffContract_iteratedCovGrad_jet_bound (I := I) (M := M) g a ha (R₀ := R0) 5 4 2 3
      (by norm_num) (by norm_num) KcC5 hKcC5_nn Kwdata3 hKwdata3_nn
  obtain ⟨Cm6, hCm6_nn, hCm6⟩ :=
    coeffContract_iteratedCovGrad_jet_bound (I := I) (M := M) g a ha (R₀ := R0) 5 4 2 3
      (by norm_num) (by norm_num) KcC5 hKcC5_nn Kwdata3 hKwdata3_nn
  let inner4 : SmoothCcTensor g 0 4 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 4 C4 Wdata
  let inner5 : SmoothCcTensor g 0 4 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 5 4 C5 Wdata3
  let inner6 : SmoothCcTensor g 0 4 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 5 4 C6 Wdata3
  let inner : SmoothCcTensor g 0 4 := inner4 + inner5 + inner6
  have hinner4 : ∀ l, ‖iteratedCovGrad (I := I) g 0 4 l inner4‖ ≤
      Cm4 l * ‖smoothCcToTensorHs (I := I) (M := M) g ((l + 3 : ℕ) : ℝ) S‖ :=
    fun l => hCm4 p T0 hball C4 hC4_tame Wdata hWdata l
  have hinner5 : ∀ l, ‖iteratedCovGrad (I := I) g 0 4 l inner5‖ ≤
      Cm5 l * ‖smoothCcToTensorHs (I := I) (M := M) g ((l + 3 : ℕ) : ℝ) S‖ :=
    fun l => hCm5 p T0 hball C5 hC5_tame Wdata3 hWdata3 l
  have hinner6 : ∀ l, ‖iteratedCovGrad (I := I) g 0 4 l inner6‖ ≤
      Cm6 l * ‖smoothCcToTensorHs (I := I) (M := M) g ((l + 3 : ℕ) : ℝ) S‖ :=
    fun l => hCm6 p T0 hball C6 hC6_tame Wdata3 hWdata3 l
  let Kwinner : ℕ → ℝ := fun l => Cm4 l + Cm5 l + Cm6 l
  have hKwinner_nn : ∀ l, 0 ≤ Kwinner l := fun l =>
    add_nonneg (add_nonneg (hCm4_nn l) (hCm5_nn l)) (hCm6_nn l)
  have hWinner : ∀ l, ‖iteratedCovGrad (I := I) g 0 4 l inner‖ ≤
      Kwinner l * ‖smoothCcToTensorHs (I := I) (M := M) g ((l + 3 : ℕ) : ℝ) S‖ := by
    intro l
    have h1 : ‖iteratedCovGrad (I := I) g 0 4 l inner‖ ≤
        ‖iteratedCovGrad (I := I) g 0 4 l inner4‖ +
          ‖iteratedCovGrad (I := I) g 0 4 l inner5‖ +
          ‖iteratedCovGrad (I := I) g 0 4 l inner6‖ := by
      rw [show inner = inner4 + inner5 + inner6 from rfl,
        iteratedCovGrad_add, iteratedCovGrad_add]
      refine le_trans (norm_add_le _ _) ?_
      exact add_le_add (norm_add_le _ _) (le_refl _)
    refine le_trans h1 ?_
    have hsum := add_le_add (add_le_add (hinner4 l) (hinner5 l)) (hinner6 l)
    have hK : Kwinner l * ‖smoothCcToTensorHs (I := I) (M := M) g
        ((l + 3 : ℕ) : ℝ) S‖ =
        (Cm4 l * ‖smoothCcToTensorHs (I := I) (M := M) g ((l + 3 : ℕ) : ℝ) S‖ +
          Cm5 l * ‖smoothCcToTensorHs (I := I) (M := M) g ((l + 3 : ℕ) : ℝ) S‖ +
          Cm6 l * ‖smoothCcToTensorHs (I := I) (M := M) g ((l + 3 : ℕ) : ℝ) S‖) := by
      dsimp only [Kwinner]
      ring
    rw [hK]
    exact hsum
  obtain ⟨CEouter, hCEouter_nn, hCEouter⟩ :=
    coeffContract_Hs_bound (I := I) (M := M) g a ha (R₀ := R0) 4 2 3
      (by norm_num) (by norm_num) KcDT hKcDT_nn Kwinner hKwinner_nn
  have houter : ∀ j, ‖smoothCcToTensorHs (I := I) (M := M) g ((j : ℕ) : ℝ)
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 DT2 inner)‖ ≤
      CEouter j * ‖smoothCcToTensorHs (I := I) (M := M) g ((j + 3 : ℕ) : ℝ) S‖ :=
    fun j => hCEouter p T0 hball DT2 hDT_tame inner hWinner j
  have hdecomp : DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
        (iteratedCovGrad (I := I) g 0 2 2 S)) -
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
        (iteratedCovGrad (I := I) g 0 2 2
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 S)) =
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C W2 +
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C W3 +
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 DT2 inner := by
    rw [show W2 = covGrad (I := I) (M := M) g 0 3
        (pointwiseTensorCurv (I := I) (M := M) g 2 S) from rfl]
    rw [show W3 = pointwiseTensorCurv (I := I) (M := M) g 3
        (covGrad (I := I) (M := M) g 0 2 S) from rfl]
    rw [show inner = inner4 + inner5 + inner6 from rfl]
    rw [show inner4 = DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 4 C4 Wdata from rfl]
    rw [show inner5 = DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 5 4 C5 Wdata3 from rfl]
    rw [show inner6 = DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 5 4 C6 Wdata3 from rfl]
    rw [rawConnLap_operatorFieldApplication_iteratedCovGrad_two_comm (I := I) g 2 2 C S]
    rw [DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.operatorFieldApplication_add_right, DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.operatorFieldApplication_add_right]
    abel
  have hWu2 : ∀ j, ‖smoothCcToTensorHs (I := I) (M := M) g ((j : ℕ) : ℝ)
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C W2)‖ ≤
      CE2 j * ‖smoothCcToTensorHs (I := I) (M := M) g ((j + 3 : ℕ) : ℝ) S‖ :=
    fun j => hCE2 p T0 hball C hC_tame W2 hW2 j
  have hWu3 : ∀ j, ‖smoothCcToTensorHs (I := I) (M := M) g ((j : ℕ) : ℝ)
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C W3)‖ ≤
      CE3 j * ‖smoothCcToTensorHs (I := I) (M := M) g ((j + 3 : ℕ) : ℝ) S‖ :=
    fun j => hCE3 p T0 hball C hC_tame W3 hW3 j
  let CEall : ℕ → ℝ := fun j => CE2 j + CE3 j + CEouter j
  have hCEall_nn : ∀ j, 0 ≤ CEall j := fun j =>
    add_nonneg (add_nonneg (hCE2_nn j) (hCE3_nn j)) (hCEouter_nn j)
  have hHall : ∀ j, ‖smoothCcToTensorHs (I := I) (M := M) g ((j : ℕ) : ℝ)
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
          (iteratedCovGrad (I := I) g 0 2 2 S)) -
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
          (iteratedCovGrad (I := I) g 0 2 2
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 S)))‖ ≤
      CEall j * ‖smoothCcToTensorHs (I := I) (M := M) g ((j + 3 : ℕ) : ℝ) S‖ := by
    intro j
    rw [hdecomp]
    have htri : ‖smoothCcToTensorHs (I := I) (M := M) g ((j : ℕ) : ℝ)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C W2 +
          DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C W3 +
          DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 DT2 inner)‖ ≤
        ‖smoothCcToTensorHs (I := I) (M := M) g ((j : ℕ) : ℝ)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C W2)‖ +
        ‖smoothCcToTensorHs (I := I) (M := M) g ((j : ℕ) : ℝ)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C W3)‖ +
        ‖smoothCcToTensorHs (I := I) (M := M) g ((j : ℕ) : ℝ)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 DT2 inner)‖ := by
      rw [smoothCcToTensorHs_add, smoothCcToTensorHs_add]
      refine le_trans (norm_add_le _ _) ?_
      exact add_le_add (norm_add_le _ _) (le_refl _)
    refine le_trans htri ?_
    have hsum := add_le_add (add_le_add (hWu2 j) (hWu3 j)) (houter j)
    have hCE : CEall j * ‖smoothCcToTensorHs (I := I) (M := M) g
        ((j + 3 : ℕ) : ℝ) S‖ =
        (CE2 j * ‖smoothCcToTensorHs (I := I) (M := M) g ((j + 3 : ℕ) : ℝ) S‖ +
          CE3 j * ‖smoothCcToTensorHs (I := I) (M := M) g ((j + 3 : ℕ) : ℝ) S‖ +
          CEouter j * ‖smoothCcToTensorHs (I := I) (M := M) g ((j + 3 : ℕ) : ℝ) S‖) := by
      dsimp only [CEall]
      ring
    rw [hCE]
    exact hsum
  let Cjet : ℕ → ℝ := fun j =>
    (exists_iteratedCovGrad_sum_le_smoothCcToTensorHs (I := I) (M := M) g j).choose
  have hCjet_nn : ∀ j, 0 ≤ Cjet j := fun j =>
    (exists_iteratedCovGrad_sum_le_smoothCcToTensorHs (I := I) (M := M) g j).choose_spec.1
  have hCjet : ∀ (j : ℕ) (Z : SmoothCcTensor g 0 2),
      ‖iteratedCovGrad (I := I) g 0 2 j Z‖ ≤
        Cjet j * ‖smoothCcToTensorHs (I := I) (M := M) g ((j : ℕ) : ℝ) Z‖ := by
    intro j Z
    have hsum := (exists_iteratedCovGrad_sum_le_smoothCcToTensorHs
      (I := I) (M := M) g j).choose_spec.2 Z
    exact le_trans (Finset.single_le_sum
      (f := fun k => ‖iteratedCovGrad (I := I) g 0 2 k Z‖)
      (fun k _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self j))) hsum
  refine ⟨fun j => Cjet j * CEall j, fun j => mul_nonneg (hCjet_nn j) (hCEall_nn j), ?_⟩
  intro j
  set D : SmoothCcTensor g 0 2 :=
    DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
          (iteratedCovGrad (I := I) g 0 2 2 S)) -
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
        (iteratedCovGrad (I := I) g 0 2 2
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 S)) with hD
  have hDjet := hCjet j D
  have hDH := hHall j
  calc
    ‖iteratedCovGrad (I := I) g 0 2 j D‖ ≤
        Cjet j * ‖smoothCcToTensorHs (I := I) (M := M) g ((j : ℕ) : ℝ) D‖ := hDjet
    _ ≤ Cjet j * (CEall j *
          ‖smoothCcToTensorHs (I := I) (M := M) g ((j + 3 : ℕ) : ℝ) S‖) := by
      exact mul_le_mul_of_nonneg_left hDH (hCjet_nn j)
    _ = (Cjet j * CEall j) *
          ‖smoothCcToTensorHs (I := I) (M := M) g ((j + 3 : ℕ) : ℝ) S‖ := by ring

end Elliptic
end Analysis
end DifferentialGeometry

end
