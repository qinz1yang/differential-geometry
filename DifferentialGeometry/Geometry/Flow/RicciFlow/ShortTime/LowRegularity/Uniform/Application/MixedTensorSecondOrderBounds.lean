module

public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Order.Second
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.UniformProduct
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Grid.ConvexJets

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Application

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem operatorFieldApplication_h23_h2_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (Φ : SmoothCcTensor g 3 2) (U : SmoothCcTensor g 0 2) (A : ℝ),
          0 ≤ A →
          (∑ j ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 3 2 j Φ‖ ^ 2) ≤ A ^ 2 →
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
              (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 2 Φ
                (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 U))‖ ≤
            C * A *
              ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖ := by
  classical
  obtain ⟨K, hK⟩ :=
    DifferentialGeometry.Analysis.Spectral.exists_uniform_curvature_action_parameters
      (I := I) (M := M) gBase hΛ
  obtain ⟨Capp, hCapp, happ⟩ :=
    operatorFieldComposition_h2_h2_to_h2_uniform_bound (I := I) (M := M) hDim gBase hΛ 0 3 2
  let Csp : ℝ := hsTwoJetC (Module.finrank ℝ E)
  let Ch : ℝ := h3CovsumC K.rankTwo K.rankThree
  let C : ℝ := Csp * 3 * Capp * Ch
  have hCsp : 0 ≤ Csp := by
    simpa only [Csp] using hsTwoJetC_nonneg (Module.finrank ℝ E)
  have hCh : 0 ≤ Ch := by
    simpa only [Ch] using h3CovsumC_nonneg K.rankTwo K.rankThree
  refine ⟨C, by
    dsimp only [C]
    positivity, ?_⟩
  intro g hEq hjet Φ U A hA hΦ
  obtain ⟨hact2, hact3⟩ := hK.bounds g hEq hjet
  let N : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U‖
  let B : ℝ := Ch * N
  let W : SmoothCcTensor g 0 3 :=
    DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 U
  let Y : SmoothCcTensor g 0 2 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 2 Φ W
  let Q : ℝ := Capp * A * B
  have hN : 0 ≤ N := norm_nonneg _
  have hB : 0 ≤ B := mul_nonneg hCh hN
  have hQ : 0 ≤ Q := mul_nonneg (mul_nonneg hCapp hA) hB
  have hJ :
      ∑ j ∈ Finset.range 4,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j U‖ ≤ B := by
    simpa only [B, Ch, N] using
      covsum_hs_three (I := I) (M := M) g 2 hact2 hact3 U
  have hWsum :
      ∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 3 j W‖ ≤ B := by
    calc
      ∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 3 j W‖ =
          ∑ j ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 (1 + j) U‖ := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              simpa only [W] using
                iteratedCovGrad_comp_norm (I := I) (M := M) g 2 1 j U
      _ ≤ ∑ j ∈ Finset.range 4,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j U‖ := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero,
              zero_add, Nat.reduceAdd]
            nlinarith [
              norm_nonneg (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 0 U)]
      _ ≤ B := hJ
  have hWsq :
      (∑ j ∈ Finset.range 3,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 3 j W‖ ^ 2) ≤ B ^ 2 := by
    calc
      _ ≤ (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 3 j W‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg
          (fun j _ => norm_nonneg
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 3 j W))
      _ ≤ B ^ 2 := pow_le_pow_left₀
        (Finset.sum_nonneg (fun j _ => norm_nonneg
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 3 j W))) hWsum 2
  have hYsq :
      (∑ j ∈ Finset.range 3,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Y‖ ^ 2) ≤ Q ^ 2 := by
    have hmix := happ g hEq (hjet 1 (by norm_num)) (hjet 2 (by norm_num))
      Φ W A B hA hB hΦ hWsq
    simpa only [Y, Q, DifferentialGeometry.Geometry.Connection.OperatorField.operatorFieldComposition_zero_eq_operatorFieldApply] using hmix
  have hterm : ∀ j ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Y‖ ≤ Q := by
    intro j hj
    have hsingle :
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Y‖ ^ 2 ≤
          ∑ i ∈ Finset.range 3,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 i Y‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun i => ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 i Y‖ ^ 2)
        (fun i _ => sq_nonneg _) hj
    nlinarith [hsingle.trans hYsq,
      norm_nonneg (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Y)]
  have hYsum :
      ∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Y‖ ≤ 3 * Q := by
    calc
      _ ≤ ∑ _j ∈ Finset.range 3, Q :=
        Finset.sum_le_sum fun j hj => hterm j hj
      _ = 3 * Q := by norm_num
  have hspY :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
        Csp * ∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Y‖ := by
    simpa only [Csp] using hs_two_le_jet (I := I) (M := M) g 2 Y
  change ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) Y‖ ≤
    C * A * N
  calc
    _ ≤ Csp * ∑ j ∈ Finset.range 3,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j Y‖ := hspY
    _ ≤ Csp * (3 * Q) := mul_le_mul_of_nonneg_left hYsum hCsp
    _ = C * A * N := by
      dsimp only [C, Q, B, Ch]
      ring

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Application

end
