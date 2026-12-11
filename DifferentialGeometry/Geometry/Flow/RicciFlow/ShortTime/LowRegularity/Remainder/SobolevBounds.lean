module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.LowerScaleSobolevExtensions

public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq)

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Remainder



open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem exists_ricciDeTurckRemainder_lowOrder_spectralSobolev_bounds
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ κ K C : ℝ, 0 ≤ κ ∧ 0 ≤ K ∧ 0 ≤ C ∧
      ∀ (T : SmoothCcTensor g 0 2)
        (hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        {δ : ℝ} (hδ_le : δ ≤ 1 / 3) (hδ0 : 0 ≤ δ)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g
            (0 : SmoothCcTensor g 0 2)) δ),
      ∃ A : LowRegularity.Action.Remainder.LowerScaleActionCoefficients g,
        deTurckSmoothRemainder (I := I) g g T
              (lt_of_le_of_lt hδ_le (by norm_num)) hδ -
            deTurckSmoothRemainder (I := I) g g
              (0 : SmoothCcTensor g 0 2)
              (lt_of_le_of_lt hδ_le (by norm_num)) hδZ =
          A.secondOrderAction (I := I) (M := M) T + A.firstOrderAction (I := I) (M := M) T ∧
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 4 2 x
              (A.secondOrderCoefficient.toSection x) ≤
            (κ * (δ / (1 - δ) ^ 2)) ^ 2) ∧
        ‖A.firstOrderActionThirdToSecondOrder (I := I) (M := M)‖ ≤
          C * Real.sqrt
            (K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 6) ∧
        ‖A.firstOrderActionSecondToFirstOrder (I := I) (M := M)‖ ≤
          C * Real.sqrt
            (K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 6) ∧
        (∀ W : SmoothCcTensor g 0 2,
          A.firstOrderActionThirdToSecondOrder (I := I) (M := M)
              (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) W) =
            TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
              (A.firstOrderAction (I := I) (M := M) W)) ∧
        (∀ W : SmoothCcTensor g 0 2,
          A.firstOrderActionSecondToFirstOrder (I := I) (M := M)
              (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) W) =
            TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (1 : ℝ)
              (A.firstOrderAction (I := I) (M := M) W)) ∧
        (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g)
            (r := 0) (s := 2) (show (1 : ℝ) ≤ 2 by norm_num)).comp
              (A.firstOrderActionThirdToSecondOrder (I := I) (M := M)) =
          (A.firstOrderActionSecondToFirstOrder (I := I) (M := M)).comp
            (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g)
              (r := 0) (s := 2) (show (2 : ℝ) ≤ 3 by norm_num)) := by
  obtain ⟨κ, K, hκ, hK, hrem⟩ :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.Remainder.IntrinsicSpectral.ricciDeTurckRemainder_lowOrder_split (I := I) (M := M) hDim g
  obtain ⟨C, hC, hextensions⟩ :=
    LowRegularity.Action.exists_firstOrderAction_spectralSobolev_extensions (I := I) (M := M) g
  refine ⟨κ, K, C, hκ, hK, hC, ?_⟩
  intro T hT δ hδ_le hδ0 hδ hδZ
  obtain ⟨A, hsplit, hcap, hHi, hLo⟩ :=
    hrem T hT hδ_le hδ0 hδ hδZ
  have hjet : 0 ≤ covariantJetNormSq (I := I) (M := M) g 3 T :=
    covariantJetNormSq_nonneg (I := I) (M := M) (m := 3) g T
  obtain ⟨hHiNorm, hLoNorm, hHiCore, hLoCore, hcompat⟩ :=
    hextensions A (K * (1 + covariantJetNormSq (I := I) (M := M) g 3 T) ^ 6)
      (mul_nonneg hK (pow_nonneg (add_nonneg zero_le_one hjet) 6)) hHi hLo
  exact ⟨A, hsplit, hcap, hHiNorm, hLoNorm, hHiCore, hLoCore, hcompat⟩



end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Remainder

end
