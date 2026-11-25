module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.ConnectionDifferencePairingBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.LowOrderDecomposition

@[expose] public section

open DifferentialGeometry.TensorMetric
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Tensor.RSTensor

noncomputable section

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem exists_bilinearSlotInsertionCoefficient_connectionDifferenceEndomorphism_jet_two_difference_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (T U : SmoothCcTensor g 0 2)
        (_hT : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g T x u v =
            ccTensorBilin (I := I) g T x v u)
        (_hU : ∀ (x : M) (u v : TangentSpace I x),
          ccTensorBilin (I := I) g U x u v =
            ccTensorBilin (I := I) g U x v u)
        (_hTtie : ∀ (x : M) (u v : TangentSpace I x),
          gT.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
        (_hUtie : ∀ (x : M) (u v : TangentSpace I x),
          gU.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g U x u v)
        {δ : ℝ} (_hδ_le : δ ≤ 1 / 3) (_hδ0 : 0 ≤ δ)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δ)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δ)
        (R A D2 D3 : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D2 → 0 ≤ D3 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 (T - U) ≤ D3 ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
              (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gT) -
            bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
              (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gU)) ≤
        ((Module.finrank ℝ E : ℝ) * B0 R * D3 +
          (Module.finrank ℝ E : ℝ) * B1 R * D2 +
          (Module.finrank ℝ E : ℝ) * B1 R * A * D2) ^ 2 := by
  obtain ⟨B0, B1, hB0, hB1, hpair⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_connectionSecondOrder_difference_tame_bound (I := I) (M := M) hDim g
      (δ₀ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  refine ⟨B0, B1, hB0, hB1, ?_⟩
  intro gT gU T U hT hU hTtie hUtie δ hδ_le hδ0 hδT hδU
    R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  have hbT : bilinearSlotInsertionCoefficient (I := I) (M := M) g 0
      (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gT) =
      connectionDifferenceSection (I := I) gT g :=
    (connectionDifferenceSection_eq_bilinearSlotInsertionCoefficient_zero
      (I := I) (M := M) g gT).symm
  have hbU : bilinearSlotInsertionCoefficient (I := I) (M := M) g 0
      (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gU) =
      connectionDifferenceSection (I := I) gU g :=
    (connectionDifferenceSection_eq_bilinearSlotInsertionCoefficient_zero
      (I := I) (M := M) g gU).symm
  have h0 : covariantJetNormSq (I := I) (M := M) g 2
      (bilinearSlotInsertionCoefficient (I := I) (M := M) g 0
          (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gT) -
        bilinearSlotInsertionCoefficient (I := I) (M := M) g 0
          (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gU)) ≤
      (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 := by
    rw [hbT, hbU]
    exact hpair gT gU T U hT hU hTtie hUtie
      hδ_le hδ0 hδT hδ_le hδ0 hδU
      R A D2 D3 hR hA hD2 hD3 hU2 hT3 hTU2 hTU3
  calc
    covariantJetNormSq (I := I) (M := M) g 2
        (bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
            (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gT) -
          bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
            (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gU)) =
      covariantJetNormSq (I := I) (M := M) g 2
        (bilinearSlotInsertionCoefficient (I := I) (M := M) g 2
          (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gT -
            deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gU)) := by
      rw [DifferentialGeometry.Analysis.Sobolev.termSlotEndoCc_sub]
    _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 2
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g 0
            (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gT -
              deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gU)) :=
      covariantJetNormSq_bilinearSlotInsertionCoefficient_two_le (I := I) (M := M) g _
    _ = (Module.finrank ℝ E : ℝ) ^ 2 *
        covariantJetNormSq (I := I) (M := M) g 2
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g 0
              (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gT) -
            bilinearSlotInsertionCoefficient (I := I) (M := M) g 0
              (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g gU)) := by
      rw [DifferentialGeometry.Analysis.Sobolev.termSlotEndoCc_sub]
    _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 *
        (B0 R * D3 + B1 R * D2 + B1 R * A * D2) ^ 2 :=
      mul_le_mul_of_nonneg_left h0 (pow_nonneg (Nat.cast_nonneg _) 2)
    _ = ((Module.finrank ℝ E : ℝ) * B0 R * D3 +
        (Module.finrank ℝ E : ℝ) * B1 R * D2 +
        (Module.finrank ℝ E : ℝ) * B1 R * A * D2) ^ 2 := by ring

end DifferentialGeometry.Analysis.Spectral

end
