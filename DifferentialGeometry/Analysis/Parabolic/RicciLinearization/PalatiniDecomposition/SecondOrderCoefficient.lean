module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.CovariantDerivativeTerm
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.PermCoeff

public section

noncomputable section

open Bundle Manifold DifferentialGeometry.Geometry.TensorField
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma termSlotFib_toModel_apply (s : ℕ) (x : M)
    (Term : TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x))
    (D : Tensor0SSpace (s + 1) I x) (v : Fin (s + 1 + 1) → E) :
    Tensor0SSpace.toModel (termSlotFib (I := I) (M := M) s x Term D) v =
      Tensor0SSpace.toModel
        (DifferentialGeometry.Geometry.TensorField.SlotSubstitution.slotInsertEndoFib
          (I := I) (M := M) (s + 1) 0 x
          (Term ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))) D)
        (Matrix.vecTail v) := by
  exact termSlotFib_apply_eval (I := I) (M := M) s x Term D
    (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem deTurckLieCovariantDerivativeSecondOrderCoefficient_eq_permuted_connection_insertion
    (g gm : SmoothRiemannianMetric I M) :
    deTurckLieCovariantDerivativeSecondOrderCoefficient (I := I) (M := M) g gm =
      OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 4 4
        (permCoeff (I := I) (M := M) g TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks)
        (TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm) := by
  rw [ccOperatorFieldComp_permCoeff_eq_rsDomDomCongrSection (I := I) (M := M) g TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks]
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [deTurckLieCovariantDerivativeSecondOrderCoefficient, termSlotEndoCc_toSection,
    DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection_toSection]
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  change Tensor0SSpace.toModel
      (termSlotFib (I := I) (M := M) 2 x
        (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gm x) D) v =
    Tensor0SSpace.toModel
      ((rsDomDomCongr TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks
        ((TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm).toSection x)) D) v
  rw [termSlotFib_toModel_apply, slotInsertEndoFib_apply_eval]
  rw [toModel_rsDomDomCongr_apply,
    ContinuousMultilinearMap.domDomCongr_apply]
  rw [TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField_toSection, ConnectionDifference.connectionContraction_two_one_insert]
  rw [connectionDifferenceEndomorphism_apply]
  congr 1
  funext k
  fin_cases k <;> simp [TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks] <;> rfl

end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition

end
