module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.MoserTameBounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Lowered
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.CompositionJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder

public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg
    riemannianFiberNormSq_add_le riemannianFiberNormSq_sub_le)

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter
open scoped BigOperators Manifold ContDiff
namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.HasMoserTameBounds



open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

section Families

theorem connectionDifferenceLowOrderOperator
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ (A : ℕ → ℝ) (S : ℝ),
      ∀ (T : SmoothCcTensor g 0 2) (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2),
        IsControlledMetricPerturbation (I := I) (M := M) g g₁ P T δ₀ →
        HasMoserTameBounds (I := I) (M := M) g T A S
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g g₁) := by
  obtain ⟨Q, Kop, hcl⟩ : ∃ Q Kop : SmoothCcTensor g 3 3,
      ∀ g₁ : SmoothRiemannianMetric I M,
        DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.connectionDifferenceLowOrderOperator (I := I) (M := M) g g₁ =
          OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3 Q
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 3 3 3
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 2
                (metricComparisonEndomorphismField (I := I) (M := M) g g₁)) Kop) :=
    ⟨_, _, fun _ => rfl⟩
  obtain ⟨AQ, SQ, hQ⟩ := HasMoserTameBounds.const (I := I) (M := M) g Q
  obtain ⟨AK, SK, hK⟩ := HasMoserTameBounds.const (I := I) (M := M) g Kop
  obtain ⟨AF, SF, hF⟩ :=
    HasMoserTameBounds.metricComparisonEndomorphismSlot (I := I) (M := M) g 2 hδ₀0 hδ₀
  obtain ⟨C, hC0, happ⟩ := HasMoserTameBounds.operatorFieldComposition (I := I) (M := M) g 3 3 3
  refine ⟨fun n => C n * ((SF * SK) ^ 2 * AQ n +
      SQ ^ 2 * (C n * (SK ^ 2 * AF n + SF ^ 2 * AK n))),
    SQ * (SF * SK), ?_⟩
  intro T g₁ P hpert
  rw [hcl g₁]
  exact happ T AQ (fun n => C n * (SK ^ 2 * AF n + SF ^ 2 * AK n))
    SQ (SF * SK) _ _ (hQ T)
    (happ T AF AK SF SK _ _ (hF T g₁ P hpert) (hK T))

theorem ricciConnectionPrincipalCoefficient
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ (A : ℕ → ℝ) (S : ℝ),
      ∀ (T : SmoothCcTensor g 0 2) (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2),
        IsControlledMetricPerturbation (I := I) (M := M) g g₁ P T δ₀ →
        HasMoserTameBounds (I := I) (M := M) g T A S
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient (I := I) (M := M) g g₁) := by
  obtain ⟨AC, SC, hCw⟩ := HasMoserTameBounds.connectionDifferenceLowOrderOperator (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨AP, SP, hP⟩ := HasMoserTameBounds.const (I := I) (M := M) g
    (permCoeff (I := I) (M := M) g Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation)
  obtain ⟨C, hC0, happ⟩ := HasMoserTameBounds.operatorFieldComposition (I := I) (M := M) g 4 4 4
  refine ⟨fun n => C n *
      ((Real.sqrt (Module.finrank ℝ E : ℝ) * SC) ^ 2 * AP n +
        SP ^ 2 * ((Module.finrank ℝ E : ℝ) * AC n)),
    SP * (Real.sqrt (Module.finrank ℝ E : ℝ) * SC), ?_⟩
  intro T g₁ P hpert
  rw [DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionPrincipalCoefficient]
  exact happ T AP (fun n => (Module.finrank ℝ E : ℝ) * AC n) SP
    (Real.sqrt (Module.finrank ℝ E : ℝ) * SC) _ _ (hP T)
    (HasMoserTameBounds.slotExtend (I := I) (M := M) (hCw T g₁ P hpert))

theorem ricciConnectionDifferenceDerivativeMetricWeight
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ (A : ℕ → ℝ) (S : ℝ),
      ∀ (T : SmoothCcTensor g 0 2),
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (T.toSection x) ≤ ((Module.finrank ℝ E : ℝ) * δ₀) ^ 2) →
        ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2),
        IsControlledMetricPerturbation (I := I) (M := M) g g₁ P T δ₀ →
        HasMoserTameBounds (I := I) (M := M) g T A S
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight
            (I := I) (M := M) g g₁ T) := by
  obtain ⟨AF, SF, hF⟩ :=
    HasMoserTameBounds.metricComparisonEndomorphismSlot (I := I) (M := M) g 1 hδ₀0 hδ₀
  obtain ⟨C, hC0, happ⟩ := HasMoserTameBounds.operatorFieldComposition (I := I) (M := M) g 0 2 2
  refine ⟨fun n => C n * (((Module.finrank ℝ E : ℝ) * δ₀) ^ 2 * AF n +
      SF ^ 2 * 1), SF * ((Module.finrank ℝ E : ℝ) * δ₀), ?_⟩
  intro T hTsup g₁ P hpert
  have hself := HasMoserTameBounds.reference (I := I) (M := M) hδ₀0 hTsup
  rw [DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight]
  have happEq :
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
            (metricComparisonEndomorphismField (I := I) (M := M) g g₁)) T =
        OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 2 2
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
            (metricComparisonEndomorphismField (I := I) (M := M) g g₁)) T :=
    (OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply (I := I) (M := M) g 2 2
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 1
        (metricComparisonEndomorphismField (I := I) (M := M) g g₁)) T).symm
  rw [happEq]
  exact happ T AF (fun _ => 1) SF ((Module.finrank ℝ E : ℝ) * δ₀) _ _
    (hF T g₁ P hpert) hself

theorem curvatureDecompositionMonomialCoefficient
    (g : SmoothRiemannianMetric I M)
    {A : ℕ → ℝ} {S : ℝ} :
    ∃ (A' : ℕ → ℝ) (S' : ℝ),
      ∀ (T Y : SmoothCcTensor g 0 2) (σ : Equiv.Perm (Fin 4)),
        HasMoserTameBounds (I := I) (M := M) g T A S Y →
        HasMoserTameBounds (I := I) (M := M) g T A' S'
          (Curvature.curvatureDecompositionMonomialCoeffField (I := I) (M := M) g g
            (ccTensorUnitValueSection (I := I) (M := M) g Y)
            (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g Y) σ) := by
  obtain ⟨AL, SL, hL⟩ := HasMoserTameBounds.const (I := I) (M := M) g
    (RicciLinearization.PalatiniDecomposition.cometricDoublePairTraceCoefficient (I := I) (M := M) g g)
  obtain ⟨C, hC0, happ⟩ := HasMoserTameBounds.operatorFieldComposition (I := I) (M := M) g 4 6 2
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  set sfr : ℝ := Real.sqrt fr with hsfr_def
  refine ⟨fun n => C n *
      ((sfr * (sfr * (sfr * (sfr * S)))) ^ 2 * AL n +
        SL ^ 2 * (fr * (fr * (fr * (fr * A n))))),
    SL * (sfr * (sfr * (sfr * (sfr * S)))), ?_⟩
  intro T Y σ hY
  have hiter : Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 2 4 Y =
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 3 5
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 2 4
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 3
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 2 Y))) := rfl
  have hslots : HasMoserTameBounds (I := I) (M := M) g T
      (fun n => fr * (fr * (fr * (fr * A n))))
      (sfr * (sfr * (sfr * (sfr * S))))
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 2 4 Y) := by
    rw [hiter]
    exact HasMoserTameBounds.slotExtend (I := I) (M := M)
      (HasMoserTameBounds.slotExtend (I := I) (M := M)
        (HasMoserTameBounds.slotExtend (I := I) (M := M)
          (HasMoserTameBounds.slotExtend (I := I) (M := M) hY)))
  rw [curvMono_eq (I := I) (M := M) g g Y σ]
  exact happ T AL (fun n => fr * (fr * (fr * (fr * A n)))) SL
    (sfr * (sfr * (sfr * (sfr * S)))) _ _ (hL T)
    (HasMoserTameBounds.permuteCovariantSlots (I := I) (M := M) (monoPerm σ) hslots)

theorem ricciConnectionDifferenceDerivativeTransposedCoefficient
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ (A : ℕ → ℝ) (S : ℝ),
      ∀ (T : SmoothCcTensor g 0 2),
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (T.toSection x) ≤ ((Module.finrank ℝ E : ℝ) * δ₀) ^ 2) →
        ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2),
        IsControlledMetricPerturbation (I := I) (M := M) g g₁ P T δ₀ →
        HasMoserTameBounds (I := I) (M := M) g T A S
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient
            (I := I) (M := M) g g₁ T) := by
  obtain ⟨AW, SW, hW⟩ :=
    HasMoserTameBounds.ricciConnectionDifferenceDerivativeMetricWeight (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨A', S', hmono⟩ :=
    HasMoserTameBounds.curvatureDecompositionMonomialCoefficient (I := I) (M := M) g (A := AW) (S := SW)
  refine ⟨fun n => 2 * (A' n + A' n),
    Real.sqrt (2 * S' ^ 2 + 2 * S' ^ 2), ?_⟩
  intro T hTsup g₁ P hpert
  rw [DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient,
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedMonomial,
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedMonomial]
  exact HasMoserTameBounds.sub (I := I) (M := M)
    (hmono T _ Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation (hW T hTsup g₁ P hpert))
    (hmono T _ DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.ricciConnectionDifferenceDerivativeFirstPairSwap (hW T hTsup g₁ P hpert))

theorem ricciConnectionDifferenceTopOrderCoefficient
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ (A : ℕ → ℝ) (S : ℝ),
      ∀ (T : SmoothCcTensor g 0 2),
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (T.toSection x) ≤ ((Module.finrank ℝ E : ℝ) * δ₀) ^ 2) →
        ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2),
        IsControlledMetricPerturbation (I := I) (M := M) g g₁ P T δ₀ →
        HasMoserTameBounds (I := I) (M := M) g T A S
          (DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient
            (I := I) (M := M) g g₁ T) := by
  obtain ⟨AT, ST, hT⟩ :=
    HasMoserTameBounds.ricciConnectionDifferenceDerivativeTransposedCoefficient (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨AD, SD, hD⟩ := HasMoserTameBounds.ricciConnectionPrincipalCoefficient (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨C, hC0, happ⟩ := HasMoserTameBounds.operatorFieldComposition (I := I) (M := M) g 4 4 2
  refine ⟨fun n => C n * (SD ^ 2 * AT n + ST ^ 2 * AD n), ST * SD, ?_⟩
  intro T hTsup g₁ P hpert
  rw [DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.RicciDeTurckLowOrder.ricciConnectionDifferenceTopOrderCoefficient]
  exact happ T AT AD ST SD _ _ (hT T hTsup g₁ P hpert) (hD T g₁ P hpert)

end Families

section LieDecomposition

theorem movingMetricCurvatureDecompositionMonomialCoefficient
    (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) {A : ℕ → ℝ} {S : ℝ} :
    ∃ (A' : ℕ → ℝ) (S' : ℝ),
      ∀ (T : SmoothCcTensor g 0 2) (g₁ : SmoothRiemannianMetric I M)
        (P : SmoothCcTensor g 0 2),
        IsControlledMetricPerturbation (I := I) (M := M) g g₁ P T δ₀ →
        ∀ (Y : SmoothCcTensor g 0 2) (σ : Equiv.Perm (Fin 4)),
        HasMoserTameBounds (I := I) (M := M) g T A S Y →
        HasMoserTameBounds (I := I) (M := M) g T A' S'
          (Curvature.curvatureDecompositionMonomialCoeffField (I := I) (M := M) g g₁
            (ccTensorUnitValueSection (I := I) (M := M) g Y)
            (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g Y) σ) := by
  obtain ⟨AL, SL, hL⟩ := HasMoserTameBounds.cometricDoublePairTraceCoefficient (I := I) (M := M) g hδ₀0 hδ₀
  obtain ⟨C, hC0, happ⟩ := HasMoserTameBounds.operatorFieldComposition (I := I) (M := M) g 4 6 2
  set fr : ℝ := (Module.finrank ℝ E : ℝ) with hfr_def
  set sfr : ℝ := Real.sqrt fr with hsfr_def
  refine ⟨fun n => C n *
      ((sfr * (sfr * (sfr * (sfr * S)))) ^ 2 * AL n +
        SL ^ 2 * (fr * (fr * (fr * (fr * A n))))),
    SL * (sfr * (sfr * (sfr * (sfr * S)))), ?_⟩
  intro T g₁ P hpert Y σ hY
  have hiter : Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 2 4 Y =
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 3 5
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 2 4
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 3
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 2 Y))) := rfl
  have hslots : HasMoserTameBounds (I := I) (M := M) g T
      (fun n => fr * (fr * (fr * (fr * A n))))
      (sfr * (sfr * (sfr * (sfr * S))))
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 2 4 Y) := by
    rw [hiter]
    exact HasMoserTameBounds.slotExtend (I := I) (M := M)
      (HasMoserTameBounds.slotExtend (I := I) (M := M)
        (HasMoserTameBounds.slotExtend (I := I) (M := M)
          (HasMoserTameBounds.slotExtend (I := I) (M := M) hY)))
  rw [curvMono_eq (I := I) (M := M) g g₁ Y σ]
  exact happ T AL (fun n => fr * (fr * (fr * (fr * A n)))) SL
    (sfr * (sfr * (sfr * (sfr * S)))) _ _ (hL T g₁ P hpert)
    (HasMoserTameBounds.permuteCovariantSlots (I := I) (M := M) (monoPerm σ) hslots)

theorem lieDecomposition2 (g : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀) (hδ₀ : δ₀ < 1) :
    ∃ (A : ℕ → ℝ) (S : ℝ),
      ∀ (T : SmoothCcTensor g 0 2),
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (T.toSection x) ≤ ((Module.finrank ℝ E : ℝ) * δ₀) ^ 2) →
        ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ δ₀ → δ < 1 →
        ∀ (hδg : gFibreOpBound (I := I) (M := M) g
            (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) δ)
          (hδZ : gFibreOpBound (I := I) (M := M) g
            (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ)
          {s : ℝ}, s ∈ Set.Icc (0 : ℝ) 1 →
        HasMoserTameBounds (I := I) (M := M) g T A S
          (DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.lieDecomposition2
            (I := I) (M := M) g T hδg hδZ s) := by
  obtain ⟨AY, SY, hY⟩ := HasMoserTameBounds.symmetrization (I := I) (M := M) g hδ₀0
  obtain ⟨AM, SM, hM⟩ :=
    HasMoserTameBounds.movingMetricCurvatureDecompositionMonomialCoefficient (I := I) (M := M) g hδ₀0 hδ₀ (A := AY) (S := SY)
  refine ⟨fun n => 2 * (2 * (AM n + AM n) + AM n),
    Real.sqrt (2 * Real.sqrt (2 * SM ^ 2 + 2 * SM ^ 2) ^ 2 + 2 * SM ^ 2), ?_⟩
  intro T hTsup δ hδ0 hδ_le hδ_lt hδg hδZ s hs
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have hpert :=
    metricPerturbationPath_isControlledMetricPerturbation (I := I) (M := M) g T hδ0 hδ_le hδ_lt hδg hδZ hTsup hs
  have hmono : ∀ σ : Equiv.Perm (Fin 4),
      HasMoserTameBounds (I := I) (M := M) g T AM SM
        (Curvature.curvatureDecompositionMonomialCoeffField (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδg hδZ s)
          (ccTensorUnitValueSection (I := I) (M := M) g
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T))
          (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T)) σ) :=
    fun σ => hM T _ _ hpert (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T) σ (hY T hTsup)
  have hAM : ∀ n, 0 ≤ AM n :=
    fun n => HasMoserTameBounds.coefficient_nonneg (I := I) (M := M) (hmono Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation) n
  have hSM : 0 ≤ SM := (hmono Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation).1
  have hscal : ∀ i : Fin 3,
      HasMoserTameBounds (I := I) (M := M) g T AM SM
        (Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionEps i •
          Curvature.curvatureDecompositionMonomialCoeffField (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδg hδZ s)
            (ccTensorUnitValueSection (I := I) (M := M) g
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T))
            (ccTensorUnitValueSection_contMDiff (I := I) (M := M) g
              (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T)) (Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionQ i)) := by
    intro i
    have heps : |Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionEps i| ≤ (1 : ℝ) := by
      fin_cases i <;> simp [Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionEps]
    have heps2 : Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionEps i ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg (Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionEps i), sq_abs (Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionEps i), heps]
    refine HasMoserTameBounds.mono (I := I) (M := M)
      (HasMoserTameBounds.smul (I := I) (M := M) (Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionEps i)
        (hmono (Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionQ i))) (fun n => ?_) ?_
    · nlinarith [hAM n]
    · nlinarith [hSM, abs_nonneg (Intrinsic.DeTurck.RHS.Decomposition.lieDecompositionEps i)]
  rw [DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.lieDecomposition2,
    RicciLinearization.PalatiniDecomposition.deTurckLieCovariantDerivativeDecompositionC2Family_eq_ccTensor02Symm_weight,
    Fin.sum_univ_three]
  have hsum := HasMoserTameBounds.add (I := I) (M := M)
    (HasMoserTameBounds.add (I := I) (M := M) (hscal 0) (hscal 1)) (hscal 2)
  refine HasMoserTameBounds.mono (I := I) (M := M)
    (HasMoserTameBounds.smul (I := I) (M := M) s hsum) (fun n => ?_) ?_
  · have hs2 : s ^ 2 ≤ 1 := by nlinarith
    nlinarith [hAM n]
  · have habs : |s| = s := abs_of_nonneg hs0
    rw [habs]
    nlinarith [Real.sqrt_nonneg
      (2 * Real.sqrt (2 * SM ^ 2 + 2 * SM ^ 2) ^ 2 + 2 * SM ^ 2)]

end LieDecomposition



end DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.HasMoserTameBounds
