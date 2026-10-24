import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Embedding.H1L6
import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Embedding.H2Pointwise
import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.LpProduct
import DifferentialGeometry.Analysis.Sobolev.OperatorField.Composition

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Analysis.Spectral

open scoped ContDiff Manifold _root_.Topology BigOperators ENNReal
open MeasureTheory
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
private theorem h1_norm_sq_jet
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) :
    ‖(⟨S⟩ : SmoothCcTensorH1 g r s)‖ ^ 2 =
      ‖S‖ ^ 2 + ‖covGrad (I := I) (M := M) g r s S‖ ^ 2 := by
  rw [SmoothCcTensorH1.norm_sq_eq_inner_self (I := I) (M := M),
    tensorH1Inner_def,
    ← SmoothCcTensor.norm_sq_eq_inner_self (I := I) (M := M) S,
    ← tensorL2Inner_covGrad_eq_integral_tensorCovDerivPointwiseInner
      (I := I) (M := M) g r s S S,
    ← SmoothCcTensor.norm_sq_eq_inner_self (I := I) (M := M)
      (covGrad (I := I) (M := M) g r s S)]

theorem operator_field_application_h1_h2_to_h1_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (r c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g r c) (U : SmoothCcTensor g 0 r) (A : ℝ),
        0 ≤ A →
        (∑ j ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g r c j Φ‖ ^ 2) ≤ A ^ 2 →
        ‖ccTensorToHs (I := I) (M := M) g c (1 : ℝ)
            (operatorFieldApply (I := I) (M := M) g r c Φ U)‖ ≤
          C * A *
            ‖ccTensorToHs (I := I) (M := M) g r (2 : ℝ) U‖  := by
  classical
  obtain ⟨K, hK, hKle⟩ :=
    exists_sobolev_norm_comp_le_of_h1_h2 (I := I) (M := M) hDim g 0 r c
  obtain ⟨Csp, hCsp, hsp⟩ := hs_le_jet (I := I) (M := M) g c 1
  obtain ⟨Cin, hCin, hin⟩ := hsJet_le (I := I) (M := M) g r 2
  refine ⟨Csp * Real.sqrt 2 * K * Cin, by positivity, ?_⟩
  intro Φ U A hA hΦjet
  rw [← show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num,
    ← show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num]
  let N : ℝ := ‖ccTensorToHs (I := I) (M := M) g r ((2 : ℕ) : ℝ) U‖
  let B : ℝ := ∑ j ∈ Finset.range 3,
    ‖iteratedCovGrad (I := I) g 0 r j U‖
  let Y : SmoothCcTensor g 0 c :=
    ccOperatorFieldComp (I := I) (M := M) g 0 r c Φ U
  have hN : 0 ≤ N := norm_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have hBle : B ≤ Cin * N := by
    have h := hin U
    simpa only [B, N] using h
  have hB2 : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 0 r j U‖ ^ 2) ≤ B ^ 2 := by
    dsimp only [B]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => norm_nonneg _)
  have hcomp : ‖(⟨Y⟩ : SmoothCcTensorH1 g 0 c)‖ ≤ K * A * B := by
    simpa only [Y, B] using hKle Φ U A B hA hB hΦjet hB2
  have hYeq : Y = operatorFieldApply (I := I) (M := M) g r c Φ U :=
    operatorFieldComposition_zero_eq_operatorFieldApply (I := I) (M := M) g r c Φ U
  rw [← hYeq]
  have hjet : (∑ j ∈ Finset.range 2,
      ‖iteratedCovGrad (I := I) g 0 c j Y‖) =
      ‖Y‖ + ‖covGrad (I := I) (M := M) g 0 c Y‖ := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      iteratedCovGrad_zero, iteratedCovGrad_succ, Nat.add_zero]
  have hH1sq : ‖(⟨Y⟩ : SmoothCcTensorH1 g 0 c)‖ ^ 2 =
      ‖Y‖ ^ 2 + ‖covGrad (I := I) (M := M) g 0 c Y‖ ^ 2 :=
    h1_norm_sq_jet (I := I) (M := M) g 0 c Y
  have hsqrt2 : ‖Y‖ + ‖covGrad (I := I) (M := M) g 0 c Y‖ ≤
      Real.sqrt 2 * ‖(⟨Y⟩ : SmoothCcTensorH1 g 0 c)‖ := by
    have hnn : 0 ≤ Real.sqrt 2 * ‖(⟨Y⟩ : SmoothCcTensorH1 g 0 c)‖ := by positivity
    refine le_of_sq_le_sq ?_ hnn
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hH1sq]
    nlinarith [sq_nonneg (‖Y‖ - ‖covGrad (I := I) (M := M) g 0 c Y‖)]
  calc
    ‖ccTensorToHs (I := I) (M := M) g c ((1 : ℕ) : ℝ)
        (operatorFieldApply (I := I) (M := M) g r c Φ U)‖
        = ‖ccTensorToHs (I := I) (M := M) g c ((1 : ℕ) : ℝ) Y‖ := by rw [hYeq]
    _ ≤ Csp * ∑ j ∈ Finset.range 2,
          ‖iteratedCovGrad (I := I) g 0 c j Y‖ := by
      have h := hsp Y
      simpa only [Nat.reduceAdd] using h
    _ = Csp * (‖Y‖ + ‖covGrad (I := I) (M := M) g 0 c Y‖) := by rw [hjet]
    _ ≤ Csp * (Real.sqrt 2 * ‖(⟨Y⟩ : SmoothCcTensorH1 g 0 c)‖) :=
      mul_le_mul_of_nonneg_left hsqrt2 hCsp
    _ ≤ Csp * (Real.sqrt 2 * (K * A * B)) := by
      refine mul_le_mul_of_nonneg_left ?_ hCsp
      exact mul_le_mul_of_nonneg_left hcomp (Real.sqrt_nonneg 2)
    _ ≤ Csp * (Real.sqrt 2 * (K * A * (Cin * N))) := by
      refine mul_le_mul_of_nonneg_left ?_ hCsp
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2)
      exact mul_le_mul_of_nonneg_left hBle (mul_nonneg hK hA)
    _ = (Csp * Real.sqrt 2 * K * Cin) * A * N := by ring

end DifferentialGeometry.Analysis.Spectral
