module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.FrameContraction
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.Basic
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.MovingPairTrace.Defs
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.JetProduct
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic

@[expose] public section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

theorem exists_decompositionKernelContractionMonomialField_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (G : SmoothCcTensor g 0 4) (σ : Equiv.Perm (Fin 4)),
        covariantJetNormSq (I := I) (M := M) g 2
            (decompositionKernelContractionMonomialField
              (I := I) (M := M) g g G σ) ≤
          K * covariantJetNormSq (I := I) (M := M) g 2 G := by
  obtain ⟨C, hC, happ⟩ :=
    exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g 2 6 2
  let Km : ℝ := covariantJetNormSq (I := I) (M := M) g 2
    (Tensor.CovGrad.Metric.MovingPairTrace.movingMetricPairTraceOperator (I := I) (M := M) g g)
  let fr : ℝ := Module.finrank ℝ E
  let K : ℝ := C * Km * (fr * fr)
  have hKm : 0 ≤ Km := covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g _
  have hfr : 0 ≤ fr := Nat.cast_nonneg _
  have hK : 0 ≤ K :=
    mul_nonneg (mul_nonneg hC hKm) (mul_nonneg hfr hfr)
  refine ⟨K, hK, ?_⟩
  intro G σ
  let τ : Equiv.Perm (Fin 4) :=
    Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 * σ
  let D : SmoothCcTensor g 0 4 :=
    Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g τ G
  let S : SmoothCcTensor g 2 6 :=
    Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2 D
  let R : SmoothCcTensor g 2 6 :=
    Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation S
  have hD :
      covariantJetNormSq (I := I) (M := M) g 2 D =
        covariantJetNormSq (I := I) (M := M) g 2 G := by
    simpa only [D, τ] using
      covariantJetNormSq_domDomCongrSection (I := I) (M := M) g τ G
  have hS :
      covariantJetNormSq (I := I) (M := M) g 2 S ≤
        fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 D) := by
    have hfr : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
    change covariantJetNormSq (I := I) (M := M) g 2
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 5
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 4 D)) ≤
      fr * (fr * covariantJetNormSq (I := I) (M := M) g 2 D)
    exact (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 1 5
        (Φ := OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 4 D)).trans
      (mul_le_mul_of_nonneg_left
        (covariantJetNormSq_slotExtend_le (I := I) (M := M) g 0 4 (Φ := D)) hfr)
  have hR :
      covariantJetNormSq (I := I) (M := M) g 2 R =
        covariantJetNormSq (I := I) (M := M) g 2 S := by
    simpa only [R] using
      covariantJetNormSq_rsDomDomCongrSection (I := I) (M := M) g
        TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation S
  have href :
      decompositionKernelContractionMonomialField
          (I := I) (M := M) g g G σ =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 6 2
          (Tensor.CovGrad.Metric.MovingPairTrace.movingMetricPairTraceOperator (I := I) (M := M) g g) R := by
    have htrace : TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g g =
        Tensor.CovGrad.Metric.MovingPairTrace.movingMetricPairTraceOperator (I := I) (M := M) g g := by
      apply SmoothCcTensor.ext
      apply ContMDiffSection.ext
      intro x
      rfl
    have hperm : TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation = TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation := by
      rfl
    have hbase :=
      TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.decompositionKernelContractionMonomialField_eq_movingMetricPairTraceOperator_comp
        (I := I) (M := M) g g G σ
    rw [htrace, hperm] at hbase
    simpa only [R, S, D, τ] using hbase
  rw [href]
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 6 2
          (Tensor.CovGrad.Metric.MovingPairTrace.movingMetricPairTraceOperator (I := I) (M := M) g g) R) ≤
      C * covariantJetNormSq (I := I) (M := M) g 2
          (Tensor.CovGrad.Metric.MovingPairTrace.movingMetricPairTraceOperator (I := I) (M := M) g g) *
        covariantJetNormSq (I := I) (M := M) g 2 R :=
      happ _ _
    _ = C * Km * covariantJetNormSq (I := I) (M := M) g 2 S := by
      rw [hR]
    _ ≤ C * Km * (fr *
        (fr * covariantJetNormSq (I := I) (M := M) g 2 D)) :=
      mul_le_mul_of_nonneg_left hS (mul_nonneg hC hKm)
    _ = K * covariantJetNormSq (I := I) (M := M) g 2 G := by
      rw [hD]
      simp only [K]
      ring




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient

end
