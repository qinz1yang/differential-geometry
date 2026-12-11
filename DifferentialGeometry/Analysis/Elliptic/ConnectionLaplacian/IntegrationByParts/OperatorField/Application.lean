module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.CovariantTensor.Mixed
public import DifferentialGeometry.Analysis.Integration.L2.Pairing.Algebra
public import DifferentialGeometry.Geometry.Connection.OperatorField.Calculus.Covariant

@[expose] public section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem tensorL2Inner_covGrad_operatorFieldApplication_eq_add (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) (T : SmoothCcTensor g 0 (s + 1)) :
    Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 (s + 1)
        (covGrad (I := I) (M := M) g 0 s
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W)).toFun T.toFun =
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 (s + 1)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r (s + 1)
            (covGrad (I := I) (M := M) g r s Φ) W).toFun T.toFun +
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 (s + 1)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (r + 1) (s + 1)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s Φ)
            (covGrad (I := I) (M := M) g 0 r W)).toFun T.toFun := by
  classical
  set A1 : SmoothCcTensor g 0 (s + 1) :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r (s + 1) (covGrad (I := I) (M := M) g r s Φ) W with hA1
  set A2 : SmoothCcTensor g 0 (s + 1) :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (r + 1) (s + 1) (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s Φ)
      (covGrad (I := I) (M := M) g 0 r W) with hA2
  have hB : covGrad (I := I) (M := M) g 0 s (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W) = A1 +
    A2 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Calculus.covGrad_operatorFieldApply_eq (I := I) (M := M) g r s Φ W
  have hstep := congrArg
    (fun Z : SmoothCcTensor g 0 (s + 1) =>
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 (s + 1) Z.toFun T.toFun) hB
  rw [hstep, SmoothCcTensor.toFun_add]
  exact Integration.L2.Pairing.tensorL2Inner_add_left (I := I) (M := M) g 0 (s + 1)
    A1.toFun A2.toFun T.toFun
    (SmoothCcTensor.integrable_inner_cross (I := I) (M := M) A1 T)
    (SmoothCcTensor.integrable_inner_cross (I := I) (M := M) A2 T)

omit [BoundarylessManifold I M] in
theorem tensorL2Inner_operatorFieldApplication_covGrad_covGrad_eq_neg (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Φ : SmoothCcTensor g s s) (S : SmoothCcTensor g 0 s) :
    Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 (s + 1)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g s (s + 1)
          (covGrad (I := I) (M := M) g s s Φ) S).toFun
        (covGrad (I := I) (M := M) g 0 s S).toFun =
      - Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g s s Φ S)).toFun S.toFun -
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 (s + 1)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 1) (s + 1)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g s s Φ)
            (covGrad (I := I) (M := M) g 0 s S)).toFun
          (covGrad (I := I) (M := M) g 0 s S).toFun := by
  classical
  have hsplit := tensorL2Inner_covGrad_operatorFieldApplication_eq_add (I := I) (M := M) g s s Φ S
    (covGrad (I := I) (M := M) g 0 s S)
  have hgreen := tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawTensorConnLapSmooth_rs
    (I := I) (M := M) g 0 s (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g s s Φ S) S
  rw [hgreen] at hsplit
  linarith [hsplit]

omit [BoundarylessManifold I M] in
theorem tensorL2Inner_operatorFieldApplication_slotExtend_input_covGrad_eq (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (X : SmoothCcTensor g 0 r) (V : SmoothCcTensor g 0 s) :
    Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 (s + 1)
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (r + 1) (s + 1)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s Φ)
          (covGrad (I := I) (M := M) g 0 r X)).toFun
        (covGrad (I := I) (M := M) g 0 s V).toFun =
      - Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ X)).toFun V.toFun -
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 (s + 1)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r (s + 1)
            (covGrad (I := I) (M := M) g r s Φ) X).toFun
          (covGrad (I := I) (M := M) g 0 s V).toFun := by
  classical
  have hsplit := tensorL2Inner_covGrad_operatorFieldApplication_eq_add (I := I) (M := M) g r s Φ X
    (covGrad (I := I) (M := M) g 0 s V)
  have hgreen := tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawTensorConnLapSmooth_rs
    (I := I) (M := M) g 0 s (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ X) V
  rw [hgreen] at hsplit
  linarith [hsplit]

omit [BoundarylessManifold I M] in
theorem tensorL2Inner_rawConnLap_operatorFieldApplication_eq_neg_covGrad_split (g : SmoothRiemannianMetric I M)
    (r s : ℕ) (A : SmoothCcTensor g 0 s) (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) :
    Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 s
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s A).toFun
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W).toFun =
      - Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 (s + 1)
          (covGrad (I := I) (M := M) g 0 s A).toFun
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (r + 1) (s + 1)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s Φ)
            (covGrad (I := I) (M := M) g 0 r W)).toFun -
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 (s + 1)
          (covGrad (I := I) (M := M) g 0 s A).toFun
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r (s + 1)
            (covGrad (I := I) (M := M) g r s Φ) W).toFun := by
  classical
  have hgreen := tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawTensorConnLapSmooth_rs
    (I := I) (M := M) g 0 s A (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W)
  have hsplit := tensorL2Inner_covGrad_operatorFieldApplication_eq_add (I := I) (M := M) g r s Φ W
    (covGrad (I := I) (M := M) g 0 s A)
  have hsymm0 := Integration.L2.Pairing.tensorL2Inner_symm (I := I) (M := M) g 0 (s + 1)
    (covGrad (I := I) (M := M) g 0 s A).toFun
    (covGrad (I := I) (M := M) g 0 s (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W)).toFun
  have hsymm1 := Integration.L2.Pairing.tensorL2Inner_symm (I := I) (M := M) g 0 (s + 1)
    (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r (s + 1) (covGrad (I := I) (M := M) g r s Φ) W).toFun
    (covGrad (I := I) (M := M) g 0 s A).toFun
  have hsymm2 := Integration.L2.Pairing.tensorL2Inner_symm (I := I) (M := M) g 0 (s + 1)
    (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (r + 1) (s + 1)
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r s Φ)
      (covGrad (I := I) (M := M) g 0 r W)).toFun
    (covGrad (I := I) (M := M) g 0 s A).toFun
  linarith [hgreen, hsplit, hsymm0, hsymm1, hsymm2]

end Elliptic
end Analysis
end DifferentialGeometry

end
