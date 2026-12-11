module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.ConnectionLaplacian.CommutatorCoefficientTame

@[expose] public section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem secondOrderOperatorField_norm_le_roughLaplacian
    (g : SmoothRiemannianMetric I M) (C : SmoothCcTensor g 4 2)
    (T0 : SmoothCcTensor g 0 2) (Kc : ℕ → ℝ) (dc : ℕ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hC : ∀ x, riemannianFiberNormSq (I := I) (M := M) g 4 2 x (C.toSection x) ≤ κ ^ 2)
    (htame : ∀ i, ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i C‖ ≤
      Kc i * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g ((i + dc : ℕ) : ℝ) T0‖))
    (S : SmoothCcTensor g 0 2)
    (hS : ∃ p, S = oneMinusConnLapSmoothIter (I := I) g 0 2 p T0) :
    ∃ Clower : ℕ → ℝ, (∀ m, 0 ≤ Clower m) ∧
      ∀ m, ‖smoothCcToTensorHs (I := I) (M := M) g ((m : ℕ) : ℝ)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 S))‖ ≤
        κ * ‖smoothCcToTensorHs (I := I) (M := M) g ((m : ℕ) : ℝ)
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 S)‖ +
          Clower m * ‖smoothCcToTensorHs (I := I) (M := M) g ((m + 1 : ℕ) : ℝ) S‖ := by
  classical
  let a : ℕ := max 2 (Module.finrank ℝ E / 2 * 2 + 1)
  let Kc' : ℕ → ℝ := fun i =>
    (Kc i * (1 + ‖smoothCcToTensorHs (I := I) (M := M) g ((i + dc : ℕ) : ℝ) T0‖)) ^ 2
  have hKc'_nn : ∀ i, 0 ≤ Kc' i := fun i => sq_nonneg _
  have hjets : ∀ i, ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i C‖ ^ 2 ≤
      Kc' i * (1 + ∑ j ∈ Finset.range (i + 2),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T0‖ ^ 2) := by
    intro i
    let Hc : ℝ := ‖smoothCcToTensorHs (I := I) (M := M) g ((i + dc : ℕ) : ℝ) T0‖
    have hHc_nn : 0 ≤ 1 + Hc := by positivity
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (i + 2),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T0‖ ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have hsq : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i C‖ ^ 2 ≤
        (Kc i * (1 + Hc)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (htame i) 2
    have hfac : (1 : ℝ) ≤ 1 + ∑ j ∈ Finset.range (i + 2),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T0‖ ^ 2 := by linarith
    calc
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i C‖ ^ 2 ≤ (Kc i * (1 + Hc)) ^ 2 := hsq
      _ ≤ (Kc i * (1 + Hc)) ^ 2 *
          (1 + ∑ j ∈ Finset.range (i + 2),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T0‖ ^ 2) := by
        calc
          (Kc i * (1 + Hc)) ^ 2 = (Kc i * (1 + Hc)) ^ 2 * 1 := by ring
          _ ≤ (Kc i * (1 + Hc)) ^ 2 *
              (1 + ∑ j ∈ Finset.range (i + 2),
                ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T0‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hfac (sq_nonneg _)
      _ = Kc' i * (1 + ∑ j ∈ Finset.range (i + 2),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T0‖ ^ 2) := rfl
  let R0 : ℝ := ‖smoothCcToTensorHs (I := I) (M := M) g (((a : ℕ) : ℝ) + 2) T0‖
  have hR0 : 0 ≤ R0 := norm_nonneg _
  have hball : ‖smoothCcToTensorHs (I := I) (M := M) g (((a : ℕ) : ℝ) + 2) T0‖ ≤ R0 :=
    le_rfl
  obtain ⟨Clower, hClower_nn, hClower⟩ :=
    exists_coeffContraction_secondCovGrad_smallFibreCoeff_Hs_family_le
      (I := I) (M := M) g a (le_refl a) (R₀ := R0) hR0 κ hκ Kc' hKc'_nn
  refine ⟨Clower, hClower_nn, fun m => ?_⟩
  exact hClower C T0 hball hC hjets m S hS

end Elliptic
end Analysis
end DifferentialGeometry
