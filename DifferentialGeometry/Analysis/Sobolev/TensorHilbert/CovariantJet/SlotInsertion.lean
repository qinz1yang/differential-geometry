module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.SymmetrizedSlotInsertion
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.EndomorphismInsertion.TopOrderSeparation
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.TameLipschitz.ConnectionLaplacianJetBounds
public import DifferentialGeometry.Geometry.Operator.Tensor.CometricRaise
public import DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.TensorRaise
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion

public section

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.EndomorphismInsertion
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] in
theorem covariantJetNormSq_slotInsertEndoCc_symmRaiseEndo_le
    (g : SmoothRiemannianMetric I M) (s m : ℕ)
    (D : SmoothCcTensor g 0 2)
    (hD : ccTensor02Symm (I := I) (M := M) g D = D) :
    covariantJetNormSq (I := I) (M := M) g m
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g s
          (DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g D)) ≤
      (Module.finrank ℝ E : ℝ) ^ s *
        covariantJetNormSq (I := I) (M := M) g m D := by
  have h0 :
      covariantJetNormSq (I := I) (M := M) g m
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0
            (DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g D)) =
        covariantJetNormSq (I := I) (M := M) g m D := by
    rw [DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.insert_symmRaise_eq (I := I) (M := M) g D]
    calc
      covariantJetNormSq (I := I) (M := M) g m
          (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 0
            (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
              (Equiv.swap (0 : Fin 2) 1)
              (ccTensor02Symm (I := I) (M := M) g D))) =
        covariantJetNormSq (I := I) (M := M) g m
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
            (Equiv.swap (0 : Fin 2) 1)
            (ccTensor02Symm (I := I) (M := M) g D)) := by
          unfold covariantJetNormSq
          apply Finset.sum_congr rfl
          intro q _
          rw [norm_iteratedCovGrad_cometricRaiseSlot0Field_eq
            (I := I) (M := M) g 0
            (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
              (Equiv.swap (0 : Fin 2) 1)
              (ccTensor02Symm (I := I) (M := M) g D)) q]
      _ = covariantJetNormSq (I := I) (M := M) g m
          (ccTensor02Symm (I := I) (M := M) g D) := by
        unfold covariantJetNormSq
        apply Finset.sum_congr rfl
        intro q _
        rw [Analysis.Spectral.norm_iteratedCovGrad_domDomCongrSection_eq
          (I := I) (M := M) g (Equiv.swap (0 : Fin 2) 1)
          (ccTensor02Symm (I := I) (M := M) g D) q]
      _ = covariantJetNormSq (I := I) (M := M) g m D := by rw [hD]
  have hslot := covariantJetNormSq_slotInsertEndoCc_le (I := I) (M := M) g s m
    (DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g D)
  rw [h0] at hslot
  exact hslot

end DifferentialGeometry.Analysis.Sobolev

end
