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
theorem covariantJetNormSq_three_component_le
    (g : SmoothRiemannianMetric I M)
    (X Y Z : SmoothCcTensor g 2 2) (SX SY SZ : ℝ)
    (hSX : 0 ≤ SX) (hSY : 0 ≤ SY) (hSZ : 0 ≤ SZ)
    (hX : covariantJetNormSq (I := I) (M := M) g 1 X ≤ SX ^ 2)
    (hY : covariantJetNormSq (I := I) (M := M) g 1 Y ≤ SY ^ 2)
    (hZ : covariantJetNormSq (I := I) (M := M) g 1 Z ≤ SZ ^ 2) :
    covariantJetNormSq (I := I) (M := M) g 1 ((X + Y) + Z) ≤
      (2 * (SX + SY + SZ)) ^ 2 := by
  have hsum : covariantJetNormSq (I := I) (M := M) g 1 ((X + Y) + Z) ≤
      4 * SX ^ 2 + 4 * SY ^ 2 + 2 * SZ ^ 2 := by
    calc
      covariantJetNormSq (I := I) (M := M) g 1 ((X + Y) + Z) ≤
          2 * (covariantJetNormSq (I := I) (M := M) g 1 (X + Y) +
            covariantJetNormSq (I := I) (M := M) g 1 Z) :=
        covariantJetNormSq_add_le (I := I) (M := M) g 1 (X + Y) Z
      _ ≤ 2 * (2 * (covariantJetNormSq (I := I) (M := M) g 1 X +
              covariantJetNormSq (I := I) (M := M) g 1 Y) +
            covariantJetNormSq (I := I) (M := M) g 1 Z) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add (covariantJetNormSq_add_le (I := I) (M := M) g 1 X Y) le_rfl)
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

theorem exists_deTurckLieCoefficient_background_difference_covariantJetNormSq_one_tame_bound
    (g gB : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (_hδ₀0 : 0 ≤ δ₀) (_hδ₀ : δ₀ < 1)
    (ρ : ℝ) (Ba0 : ℝ → ℝ → ℝ) (Ba1 : ℝ → ℝ) (Cb Cm : ℝ)
    (_hρ : 0 < ρ)
    (hBa0 : ∀ R A : ℝ, 0 ≤ Ba0 R A)
    (hBa1 : ∀ A : ℝ, 0 ≤ Ba1 A)
    (hCb : 0 ≤ Cb) (hCm : 0 ≤ Cm) :
    ∃ B0 : ℝ → ℝ → ℝ, ∃ B1 : ℝ → ℝ,
      (∀ R A : ℝ, 0 ≤ B0 R A) ∧
      (∀ A : ℝ, 0 ≤ B1 A) ∧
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
        {δT δU : ℝ}
        (_hδT_le : δT ≤ δ₀) (_hδT0 : 0 ≤ δT)
        (_hδT : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g T) δT)
        (_hδU_le : δU ≤ δ₀) (_hδU0 : 0 ≤ δU)
        (_hδU : gFibreOpBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g U) δU),
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
        ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
        ∀ (R A D2 : ℝ), 0 ≤ R → 0 ≤ A → 0 ≤ D2 →
        covariantJetNormSq (I := I) (M := M) g 2 U ≤ R ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 3 T ≤ A ^ 2 →
        covariantJetNormSq (I := I) (M := M) g 2 (T - U) ≤ D2 ^ 2 →
      let N := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
      (((deTurckLieCoeffField (I := I) (M := M) g gT gB +
            lieCorrectionZeroField (I := I) (M := M) g gT gB) -
          (deTurckLieCoeffField (I := I) (M := M) g gT g +
            lieCorrectionZeroField (I := I) (M := M) g gT g)) -
        ((deTurckLieCoeffField (I := I) (M := M) g gU gB +
            lieCorrectionZeroField (I := I) (M := M) g gU gB) -
          (deTurckLieCoeffField (I := I) (M := M) g gU g +
            lieCorrectionZeroField (I := I) (M := M) g gU g))) =
        (((deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT gB -
              deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT g) -
            (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU gB -
              deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU g)) +
          (((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT gB -
                deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT g) +
              (lieCorrectionZeroInsertion (I := I) (M := M) g gT gB -
                lieCorrectionZeroInsertion (I := I) (M := M) g gT g)) -
            ((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU gB -
                deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU g) +
              (lieCorrectionZeroInsertion (I := I) (M := M) g gU gB -
                lieCorrectionZeroInsertion (I := I) (M := M) g gU g))) +
        ((lieCorrectionZeroMixedConnection (I := I) (M := M) g gT gB -
            lieCorrectionZeroMixedConnection (I := I) (M := M) g gT g) -
          (lieCorrectionZeroMixedConnection (I := I) (M := M) g gU gB -
            lieCorrectionZeroMixedConnection (I := I) (M := M) g gU g))) →
      covariantJetNormSq (I := I) (M := M) g 1
          ((deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT gB -
              deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT g) -
            (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU gB -
              deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU g)) ≤
        (Ba0 R A * D2 + Ba1 A * N) ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 1
          (((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT gB -
                deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT g) +
              (lieCorrectionZeroInsertion (I := I) (M := M) g gT gB -
                lieCorrectionZeroInsertion (I := I) (M := M) g gT g)) -
            ((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU gB -
                deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU g) +
              (lieCorrectionZeroInsertion (I := I) (M := M) g gU gB -
                lieCorrectionZeroInsertion (I := I) (M := M) g gU g))) ≤
        (Cb * N) ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 1
          ((lieCorrectionZeroMixedConnection (I := I) (M := M) g gT gB -
              lieCorrectionZeroMixedConnection (I := I) (M := M) g gT g) -
            (lieCorrectionZeroMixedConnection (I := I) (M := M) g gU gB -
              lieCorrectionZeroMixedConnection (I := I) (M := M) g gU g)) ≤
        (Cm * N) ^ 2 →
      covariantJetNormSq (I := I) (M := M) g 1
          (((deTurckLieCoeffField (I := I) (M := M) g gT gB +
                lieCorrectionZeroField (I := I) (M := M) g gT gB) -
              (deTurckLieCoeffField (I := I) (M := M) g gT g +
                lieCorrectionZeroField (I := I) (M := M) g gT g)) -
            ((deTurckLieCoeffField (I := I) (M := M) g gU gB +
                lieCorrectionZeroField (I := I) (M := M) g gU gB) -
              (deTurckLieCoeffField (I := I) (M := M) g gU g +
                lieCorrectionZeroField (I := I) (M := M) g gU g))) ≤
        (B0 R A * D2 + B1 A * N) ^ 2 := by
  let B0 : ℝ → ℝ → ℝ := fun R A => 2 * Ba0 R A
  let B1 : ℝ → ℝ := fun A => 2 * (Ba1 A + Cb + Cm)
  refine ⟨B0, B1, ?_, ?_, ?_⟩
  · intro R A
    exact mul_nonneg (by norm_num) (hBa0 R A)
  · intro A
    exact mul_nonneg (by norm_num)
      (add_nonneg (add_nonneg (hBa1 A) hCb) hCm)
  · intro gT gU T U hT hU hTtie hUtie
      δT δU hδT_le hδT0 hδT hδU_le hδU0 hδU hTHs hUHs
      R A D2 hR hA hD2 hU2 hT3 hTU2
    dsimp only
    intro hsplit hX hY hZ
    let N : ℝ :=
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
    let X : SmoothCcTensor g 2 2 :=
      (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT gB -
          deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gT g) -
        (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU gB -
          deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g gU g)
    let Y : SmoothCcTensor g 2 2 :=
      ((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT gB -
            deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gT g) +
          (lieCorrectionZeroInsertion (I := I) (M := M) g gT gB -
            lieCorrectionZeroInsertion (I := I) (M := M) g gT g)) -
        ((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU gB -
            deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g gU g) +
          (lieCorrectionZeroInsertion (I := I) (M := M) g gU gB -
            lieCorrectionZeroInsertion (I := I) (M := M) g gU g))
    let Z : SmoothCcTensor g 2 2 :=
      (lieCorrectionZeroMixedConnection (I := I) (M := M) g gT gB -
          lieCorrectionZeroMixedConnection (I := I) (M := M) g gT g) -
        (lieCorrectionZeroMixedConnection (I := I) (M := M) g gU gB -
          lieCorrectionZeroMixedConnection (I := I) (M := M) g gU g)
    let SX : ℝ := Ba0 R A * D2 + Ba1 A * N
    let SY : ℝ := Cb * N
    let SZ : ℝ := Cm * N
    have hN : 0 ≤ N := norm_nonneg _
    have hSX : 0 ≤ SX := by
      dsimp only [SX]
      exact add_nonneg (mul_nonneg (hBa0 R A) hD2) (mul_nonneg (hBa1 A) hN)
    have hSY : 0 ≤ SY := mul_nonneg hCb hN
    have hSZ : 0 ≤ SZ := mul_nonneg hCm hN
    have hX' : covariantJetNormSq (I := I) (M := M) g 1 X ≤ SX ^ 2 := by
      simpa only [X, SX, N] using hX
    have hY' : covariantJetNormSq (I := I) (M := M) g 1 Y ≤ SY ^ 2 := by
      simpa only [Y, SY, N] using hY
    have hZ' : covariantJetNormSq (I := I) (M := M) g 1 Z ≤ SZ ^ 2 := by
      simpa only [Z, SZ, N] using hZ
    have hsum : covariantJetNormSq (I := I) (M := M) g 1 ((X + Y) + Z) ≤
        4 * SX ^ 2 + 4 * SY ^ 2 + 2 * SZ ^ 2 := by
      calc
        covariantJetNormSq (I := I) (M := M) g 1 ((X + Y) + Z) ≤
            2 * (covariantJetNormSq (I := I) (M := M) g 1 (X + Y) +
              covariantJetNormSq (I := I) (M := M) g 1 Z) :=
          covariantJetNormSq_add_le (I := I) (M := M) g 1 (X + Y) Z
        _ ≤ 2 * (2 * (covariantJetNormSq (I := I) (M := M) g 1 X +
                covariantJetNormSq (I := I) (M := M) g 1 Y) +
              covariantJetNormSq (I := I) (M := M) g 1 Z) := by
          exact mul_le_mul_of_nonneg_left
            (add_le_add (covariantJetNormSq_add_le (I := I) (M := M) g 1 X Y) le_rfl)
            (by norm_num)
        _ ≤ 2 * (2 * (SX ^ 2 + SY ^ 2) + SZ ^ 2) := by
          exact mul_le_mul_of_nonneg_left
            (add_le_add
              (mul_le_mul_of_nonneg_left (add_le_add hX' hY') (by norm_num)) hZ')
            (by norm_num)
        _ = 4 * SX ^ 2 + 4 * SY ^ 2 + 2 * SZ ^ 2 := by ring
    have hsq : 4 * SX ^ 2 + 4 * SY ^ 2 + 2 * SZ ^ 2 ≤
        (2 * (SX + SY + SZ)) ^ 2 := by
      nlinarith only [mul_nonneg hSX hSY, mul_nonneg hSX hSZ,
        mul_nonneg hSY hSZ, sq_nonneg SZ]
    have hlin : B0 R A * D2 + B1 A * N =
        2 * (SX + SY + SZ) := by
      dsimp only [B0, B1, SX, SY, SZ]
      ring
    rw [hsplit]
    calc
      covariantJetNormSq (I := I) (M := M) g 1 ((X + Y) + Z) ≤
          4 * SX ^ 2 + 4 * SY ^ 2 + 2 * SZ ^ 2 := hsum
      _ ≤ (2 * (SX + SY + SZ)) ^ 2 := hsq
      _ = (B0 R A * D2 + B1 A * N) ^ 2 := by rw [hlin]

end Spectral
end Analysis
end DifferentialGeometry
