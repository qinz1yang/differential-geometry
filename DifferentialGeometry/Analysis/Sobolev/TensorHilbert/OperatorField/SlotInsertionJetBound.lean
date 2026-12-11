module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.PureTraceDifference
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.SymmetrizedSlotInsertion
public import DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.TensorRaise
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.TameLipschitz.ConnectionLaplacianJetBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic

public section

noncomputable section

open Bundle Manifold
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.EndomorphismInsertion
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference
open DifferentialGeometry.Analysis.Integration.L2.Tensor (integrable_riemannianFiberNormSq_toSection)
open DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral (slotExtend)
open DifferentialGeometry.Analysis.Spectral (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion (slotInsertEndoCc)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] in
theorem covariantJetNormSq_slotInsert_symmRaiseEndo_le
    (g : SmoothRiemannianMetric I M) (m : ℕ)
    (D : SmoothCcTensor g 0 2)
    (hD : ccTensor02Symm (I := I) (M := M) g D = D) :
    covariantJetNormSq (I := I) (M := M) g m
        (slotInsertEndoCc (I := I) (M := M) g 1
          (DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g D)) ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g m D := by
  have h0 :
      covariantJetNormSq (I := I) (M := M) g m
          (slotInsertEndoCc (I := I) (M := M) g 0
            (DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g D)) =
        covariantJetNormSq (I := I) (M := M) g m D := by
    rw [DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.insert_symmRaise_eq (I := I) (M := M) g D]
    calc
      covariantJetNormSq (I := I) (M := M) g m
          (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 0
            (Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
              (Equiv.swap (0 : Fin 2) 1)
              (ccTensor02Symm (I := I) (M := M) g D))) =
        covariantJetNormSq (I := I) (M := M) g m
          (Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
            (Equiv.swap (0 : Fin 2) 1)
            (ccTensor02Symm (I := I) (M := M) g D)) := by
          unfold covariantJetNormSq
          apply Finset.sum_congr rfl
          intro q _
          rw [norm_iteratedCovGrad_cometricRaiseSlot0Field_eq
            (I := I) (M := M) g 0
            (Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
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
  have hslot := DifferentialGeometry.Analysis.Sobolev.covariantJetNormSq_slotInsertEndoCc_le (I := I) (M := M) g 1 m
    (DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g D)
  rw [h0] at hslot
  simpa only [pow_one] using hslot

omit [I.Boundaryless] in
private theorem iteratedCovGrad_slotInsertEndoCc_succ_norm_sq_le
    (g : SmoothRiemannianMetric I M) (s i : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 2) (s + 2) i
        (slotInsertEndoCc (I := I) (M := M) g (s + 1) Λ)‖ ^ 2 ≤
      (Module.finrank ℝ E : ℝ) *
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 1) (s + 1) i
          (slotInsertEndoCc (I := I) (M := M) g s Λ)‖ ^ 2 := by
  let F : M → ℝ := fun x =>
    (Module.finrank ℝ E : ℝ) *
      riemannianFiberNormSq (I := I) (M := M) g
        (s + 1) ((s + 1) + i) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 1) (s + 1) i
          (slotInsertEndoCc (I := I) (M := M) g s Λ)).toSection x)
  have hF : MeasureTheory.Integrable F
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    dsimp only [F]
    exact (integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g (s + 1) ((s + 1) + i)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 1) (s + 1) i
        (slotInsertEndoCc (I := I) (M := M) g s Λ))).const_mul _
  have hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g
          (s + 2) ((s + 2) + i) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 2) (s + 2) i
            (slotInsertEndoCc (I := I) (M := M) g (s + 1) Λ)).toSection x) ≤
        F x := by
    intro x
    have heq :
        riemannianFiberNormSq (I := I) (M := M) g
            (s + 2) ((s + 2) + i) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 2) (s + 2) i
              (slotInsertEndoCc (I := I) (M := M) g (s + 1) Λ)).toSection x) =
          riemannianFiberNormSq (I := I) (M := M) g
            (s + 2) ((s + 2) + i) x
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 2) (s + 2) i
              (slotExtend (I := I) (M := M) g (s + 1) (s + 1)
                (slotInsertEndoCc (I := I) (M := M) g s Λ))).toSection x) := by
      rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.TopOrder.slotInsertEndoCc_succ_eq_reindex_slotExtend
        (I := I) (M := M) g s Λ]
      simpa only [Nat.add_assoc] using
        riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq
          (I := I) (M := M) g (s + 2) (s + 2)
          (Equiv.swap (0 : Fin (s + 2)) 1)
          (Equiv.swap (0 : Fin (s + 2)) 1)
          (slotExtend (I := I) (M := M) g (s + 1) (s + 1)
            (slotInsertEndoCc (I := I) (M := M) g s Λ)) i x
    rw [heq]
    simpa only [F, Nat.add_assoc] using
      riemannianFiberNormSq_iteratedCovGrad_slotExtend_le
        (I := I) (M := M) g (s + 1) (s + 1)
        (slotInsertEndoCc (I := I) (M := M) g s Λ) i x
  have hsq := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g (s + 2) ((s + 2) + i)
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 2) (s + 2) i
      (slotInsertEndoCc (I := I) (M := M) g (s + 1) Λ)) F hF hpt
  have hint :
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g
          (s + 1) ((s + 1) + i) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 1) (s + 1) i
            (slotInsertEndoCc (I := I) (M := M) g s Λ)).toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 1) (s + 1) i
        (slotInsertEndoCc (I := I) (M := M) g s Λ)‖ ^ 2 := by
    rw [SmoothCcTensor.norm_def,
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g (s + 1) ((s + 1) + i)]
  dsimp only [F] at hsq
  rw [MeasureTheory.integral_const_mul, hint] at hsq
  exact hsq

omit [I.Boundaryless] in
theorem covariantJetNormSq_slotInsertEndoCc_succ_le
    (g : SmoothRiemannianMetric I M) (s m : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    covariantJetNormSq (I := I) (M := M) g m
        (slotInsertEndoCc (I := I) (M := M) g (s + 1) Λ) ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g m
          (slotInsertEndoCc (I := I) (M := M) g s Λ) := by
  unfold covariantJetNormSq
  calc
    ∑ i ∈ Finset.range (m + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 2) (s + 2) i
          (slotInsertEndoCc (I := I) (M := M) g (s + 1) Λ)‖ ^ 2 ≤
      ∑ i ∈ Finset.range (m + 1), (Module.finrank ℝ E : ℝ) *
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 1) (s + 1) i
          (slotInsertEndoCc (I := I) (M := M) g s Λ)‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => iteratedCovGrad_slotInsertEndoCc_succ_norm_sq_le (I := I) (M := M) g s i Λ
    _ = (Module.finrank ℝ E : ℝ) *
        ∑ i ∈ Finset.range (m + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (s + 1) (s + 1) i
            (slotInsertEndoCc (I := I) (M := M) g s Λ)‖ ^ 2 := by
      rw [Finset.mul_sum]

end DifferentialGeometry.Analysis.Sobolev.TensorHilbert

end
