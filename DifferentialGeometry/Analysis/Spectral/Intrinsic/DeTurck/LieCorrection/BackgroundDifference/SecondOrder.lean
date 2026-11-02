import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.DeTurckLieBicontraction
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.FiberOperators
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.Splitting
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic

noncomputable section

open Bundle Manifold Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] in
theorem covariantJetNormSq_three_component_two_le
    (g : SmoothRiemannianMetric I M)
    (X Y Z : SmoothCcTensor g 2 2) (SX SY SZ : ℝ)
    (hSX : 0 ≤ SX) (hSY : 0 ≤ SY) (hSZ : 0 ≤ SZ)
    (hX : covariantJetNormSq (I := I) (M := M) g 2 X ≤ SX ^ 2)
    (hY : covariantJetNormSq (I := I) (M := M) g 2 Y ≤ SY ^ 2)
    (hZ : covariantJetNormSq (I := I) (M := M) g 2 Z ≤ SZ ^ 2) :
    covariantJetNormSq (I := I) (M := M) g 2 ((X + Y) + Z) ≤
      (2 * (SX + SY + SZ)) ^ 2 := by
  have hsum : covariantJetNormSq (I := I) (M := M) g 2 ((X + Y) + Z) ≤
      4 * SX ^ 2 + 4 * SY ^ 2 + 2 * SZ ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 2 ((X + Y) + Z) ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 2 (X + Y) +
            covariantJetNormSq (I := I) (M := M) g 2 Z) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 2 (X + Y) Z
      _ ≤ 2 * (2 * (covariantJetNormSq (I := I) (M := M) g 2 X +
              covariantJetNormSq (I := I) (M := M) g 2 Y) +
            covariantJetNormSq (I := I) (M := M) g 2 Z) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add (covariantJetNormSq_add_le (I := I) (M := M) g 2 X Y) le_rfl)
          (by norm_num)
      _ ≤ 2 * (2 * (SX ^ 2 + SY ^ 2) + SZ ^ 2) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add
            (mul_le_mul_of_nonneg_left (add_le_add hX hY) (by norm_num)) hZ)
          (by norm_num)
      _ = 4 * SX ^ 2 + 4 * SY ^ 2 + 2 * SZ ^ 2 := by ring
  have hsq : 4 * SX ^ 2 + 4 * SY ^ 2 + 2 * SZ ^ 2 ≤
      (2 * (SX + SY + SZ)) ^ 2 := by
    nlinarith only [mul_nonneg hSX hSY, mul_nonneg hSX hSZ,
      mul_nonneg hSY hSZ, sq_nonneg SZ]
  exact hsum.trans hsq

theorem exists_deTurckLieCoefficient_background_difference_covariantJetNormSq_two_tame_bound
    (g gB : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (gT gU : SmoothRiemannianMetric I M)
        (X Y Z : SmoothCcTensor g 2 2) (SX SY SZ : ℝ),
        0 ≤ SX → 0 ≤ SY → 0 ≤ SZ →
        (((deTurckLieCoeffField (I := I) (M := M) g gT gB +
              lieCorrectionZeroField (I := I) (M := M) g gT gB) -
            (deTurckLieCoeffField (I := I) (M := M) g gT g +
              lieCorrectionZeroField (I := I) (M := M) g gT g)) -
          ((deTurckLieCoeffField (I := I) (M := M) g gU gB +
              lieCorrectionZeroField (I := I) (M := M) g gU gB) -
            (deTurckLieCoeffField (I := I) (M := M) g gU g +
              lieCorrectionZeroField (I := I) (M := M) g gU g))) =
          (X + Y) + Z →
        covariantJetNormSq (I := I) (M := M) g 2 X ≤ SX ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 Y ≤ SY ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 Z ≤ SZ ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2
            (((deTurckLieCoeffField (I := I) (M := M) g gT gB +
                lieCorrectionZeroField (I := I) (M := M) g gT gB) -
              (deTurckLieCoeffField (I := I) (M := M) g gT g +
                lieCorrectionZeroField (I := I) (M := M) g gT g)) -
            ((deTurckLieCoeffField (I := I) (M := M) g gU gB +
                lieCorrectionZeroField (I := I) (M := M) g gU gB) -
              (deTurckLieCoeffField (I := I) (M := M) g gU g +
                lieCorrectionZeroField (I := I) (M := M) g gU g))) ≤
          (C * (SX + SY + SZ)) ^ 2 := by
  refine ⟨2, by norm_num, ?_⟩
  intro gT gU X Y Z SX SY SZ hSX hSY hSZ hsplit hX hY hZ
  rw [hsplit]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using
    covariantJetNormSq_three_component_two_le (I := I) (M := M) g X Y Z SX SY SZ
      hSX hSY hSZ hX hY hZ

end Spectral
end Analysis
end DifferentialGeometry
