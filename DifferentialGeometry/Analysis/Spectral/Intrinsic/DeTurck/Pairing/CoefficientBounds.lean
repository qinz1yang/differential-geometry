module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.JetProduct
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs
public import DifferentialGeometry.Geometry.Connection.OperatorField.NormalForm
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Kernel.SecondOrderCoefficientBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.TameEnvelope
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.KoszulSecondCovariantDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.PureTraceDifference
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.TameLipschitz.Basic
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality

public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_nonneg)

noncomputable section

open Bundle Manifold Set
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem exists_operatorFieldComposition_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (p r c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g r c) (W : SmoothCcTensor g p r)
        (X Y : ℝ), 0 ≤ X → 0 ≤ Y →
        covariantJetNormSq (I := I) (M := M) g 2 Φ ≤ X ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 W ≤ Y ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W) ≤
        (C * X * Y) ^ 2 := by
  obtain ⟨K, hK, happ⟩ := exists_covariantJetNormSq_two_operatorFieldComposition_le (I := I) (M := M) hDim g p r c
  let C : ℝ := Real.sqrt K
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hCsq : C ^ 2 = K := by
    simpa only [C] using Real.sq_sqrt hK
  refine ⟨C, hC, ?_⟩
  intro Φ W X Y hX hY hΦ hW
  refine (happ Φ W).trans ?_
  calc
    K * covariantJetNormSq (I := I) (M := M) g 2 Φ *
        covariantJetNormSq (I := I) (M := M) g 2 W ≤
      K * X ^ 2 * Y ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hΦ hK) hW
          (covariantJetNormSq_nonneg (I := I) (M := M) (m := 2) g W)
          (mul_nonneg hK (sq_nonneg X))
    _ = (C * X * Y) ^ 2 := by rw [← hCsq]; ring

theorem exists_operatorFieldComposition_difference_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (p r c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ΦT ΦU : SmoothCcTensor g r c)
        (WT WU : SmoothCcTensor g p r)
        (FD FB WB WD : ℝ),
        0 ≤ FD → 0 ≤ FB → 0 ≤ WB → 0 ≤ WD →
        covariantJetNormSq (I := I) (M := M) g 2 (ΦT - ΦU) ≤ FD ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 ΦU ≤ FB ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 WT ≤ WB ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (WT - WU) ≤ WD ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 2
          (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c ΦT WT -
            DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c ΦU WU) ≤
        (C * (FD * WB + FB * WD)) ^ 2 := by
  obtain ⟨C₀, hC₀, happ⟩ :=
    exists_operatorFieldComposition_covariantJetNormSq_two_bound (I := I) (M := M) hDim g p r c
  let C : ℝ := 2 * C₀
  refine ⟨C, mul_nonneg (by norm_num) hC₀, ?_⟩
  intro ΦT ΦU WT WU FD FB WB WD hFD hFB hWB hWD
    hΦdiff hΦU hWT hWdiff
  let X : SmoothCcTensor g p c :=
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c (ΦT - ΦU) WT
  let Y : SmoothCcTensor g p c :=
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c ΦU (WT - WU)
  let x : ℝ := C₀ * FD * WB
  let y : ℝ := C₀ * FB * WD
  have hx0 : 0 ≤ x := mul_nonneg (mul_nonneg hC₀ hFD) hWB
  have hy0 : 0 ≤ y := mul_nonneg (mul_nonneg hC₀ hFB) hWD
  have hX : covariantJetNormSq (I := I) (M := M) g 2 X ≤ x ^ 2 := by
    simpa only [X, x] using happ (ΦT - ΦU) WT FD WB hFD hWB hΦdiff hWT
  have hY : covariantJetNormSq (I := I) (M := M) g 2 Y ≤ y ^ 2 := by
    simpa only [Y, y] using happ ΦU (WT - WU) FB WD hFB hWD hΦU hWdiff
  have hsplit :
      DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c ΦT WT -
          DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c ΦU WU = X + Y := by
    simp only [X, Y, DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_sub_left, DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp_sub_right]
    module
  rw [hsplit]
  refine (covariantJetNormSq_add_le (I := I) (M := M) g 2 X Y).trans ?_
  calc
    2 * (covariantJetNormSq (I := I) (M := M) g 2 X +
        covariantJetNormSq (I := I) (M := M) g 2 Y) ≤
      2 * (x ^ 2 + y ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hX hY) (by norm_num)
    _ ≤ (2 * (x + y)) ^ 2 := by
      nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg hx0 hy0]
    _ = (C * (FD * WB + FB * WD)) ^ 2 := by
      simp only [C, x, y]
      ring

section

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

theorem exists_ricciCometricFourTraceCoefficient_covariantJetNormSq_two_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ B : ℝ, 0 < ρ ∧ 0 ≤ B ∧
      ∀ (P : SmoothCcTensor g 0 2)
        (gm : SmoothRiemannianMetric I M),
        (∀ (x : M) (u v : TangentSpace I x),
          gm.inner x u v =
            g.inner x u v + ccTensorBilinSymm (I := I) g P x u v) →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ ρ →
        covariantJetNormSq (I := I) (M := M) g 2
            (ricciCometricFourTraceCoefficient (I := I) g gm) ≤ B ^ 2 := by
  obtain ⟨ρ, C, hρ, hC, hbdd⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_deTurckLieTraceTwo_covariantJetNormSq_two_bound (I := I) (M := M) hDim g
  let L : ℝ := 22 * C ^ 2
  let B : ℝ := Real.sqrt L
  have hL : 0 ≤ L := mul_nonneg (by norm_num) (sq_nonneg C)
  refine ⟨ρ, B, hρ, Real.sqrt_nonneg _, ?_⟩
  intro P gm htie hPn
  have hF : covariantJetNormSq (I := I) (M := M) g 2
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g gm) ≤ C ^ 2 := by
    rw [pure_eq]
    exact hbdd P gm htie hPn
  rw [ricciCometricFourTraceCoefficient_eq_reindex_combination
    (I := I) (M := M) g gm]
  refine (DifferentialGeometry.Analysis.Spectral.covariantJetNormSq_two_fourTrace_le
    (I := I) (M := M) g _).trans ?_
  rw [show B ^ 2 = L by simpa only [B] using Real.sq_sqrt hL]
  simp only [L]
  exact mul_le_mul_of_nonneg_left hF (by norm_num)

end

end DifferentialGeometry.Analysis.Spectral

end
