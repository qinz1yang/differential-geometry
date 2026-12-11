module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.FrameContraction
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.Basic

public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]


omit [BoundarylessManifold I M] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem decompositionKernelContractionMonomialField_sub
    (g : SmoothRiemannianMetric I M)
    (G H : SmoothCcTensor g 0 4) (σ : Equiv.Perm (Fin 4)) :
    decompositionKernelContractionMonomialField (I := I) (M := M) g g (G - H) σ =
      decompositionKernelContractionMonomialField (I := I) (M := M) g g G σ -
        decompositionKernelContractionMonomialField (I := I) (M := M) g g H σ := by
  classical
  have hiter : ∀ D : SmoothCcTensor g 0 4,
      Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2 D =
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 5
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 4 D) := fun _ => rfl
  simp only [TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.decompositionKernelContractionMonomialField_eq_movingMetricPairTraceOperator_comp, hiter]
  rw [domDomCongrSection_sub, DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.slotExtend_sub, DifferentialGeometry.Geometry.Connection.OperatorField.Basic.Spectral.slotExtend_sub, DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongr_sub,
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp_sub_right]




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient
