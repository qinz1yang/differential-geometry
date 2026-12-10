module

public import Mathlib.Analysis.MeanInequalities
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Residual.AllOrders
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.Coefficient.PerOrderEnvelopes

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.RicciFlow
     DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath (metricPerturbationPath)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

section RaisedKoszulSuccHelpers

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference in
theorem raisedKoszul_order0sup_jetL2_succ
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ (Λ : ℝ) (F : ℕ → ℝ), 0 ≤ Λ ∧ (∀ i, 0 ≤ F i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        (∀ x : M, riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
            ((raisedKoszul (I := I) g₀ g₁).toSection x) ≤ Λ ^ 2) ∧
        ∀ (i : ℕ), i ≤ a + 1 →
          ∑ n ∈ Finset.range (i + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (raisedKoszul (I := I) g₀ g₁)‖ ^ 2 ≤ F i := by
  obtain ⟨C, hC_nn, hC⟩ :=
    riemannianFiberNormSq_raisedKoszul_le_of_lt_one (I := I) g₀ (le_max_right δ₀ 0)
      (max_lt hδ₀ one_pos)
  obtain ⟨Csob, hCsob_nn, hCsob⟩ :=
    Sobolev.Embedding.Tensor.exists_Csob_convexPerturbation_pointwise_C2_le (I := I) (E := E) g₀ a ha_super
  refine ⟨C * (Csob * R), fun i => ((i : ℝ) + 1) * (10 * R ^ 2),
    mul_nonneg hC_nn (mul_nonneg hCsob_nn hR), fun i => by positivity, ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball
  refine ⟨?_, ?_⟩
  · intro x
    obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x, v ≠ 0 := by
      have : Nontrivial (TangentSpace I x) := by
        have hfr : 0 < Module.finrank ℝ (TangentSpace I x) := by
          have heq : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
          rw [heq]; exact Nat.pos_of_ne_zero (NeZero.ne _)
        exact Module.nontrivial_of_finrank_pos hfr
      exact exists_ne 0
    have hpos : 0 < g₀.inner x v v := g₀.pos x v hv
    have hbound := hδ x v v
    have hsqrt_pos : 0 < Real.sqrt (g₀.inner x v v) := Real.sqrt_pos.mpr hpos
    have habs_nn : 0 ≤ |ccTensorBilinSymm (I := I) g₀ P x v v| := abs_nonneg _
    have hδ0 : 0 ≤ δ := by
      by_contra hδc
      have hδc' : δ < 0 := lt_of_not_ge hδc
      have hrhs_neg : δ * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x v v) < 0 := by
        have h1 : δ * Real.sqrt (g₀.inner x v v) < 0 := mul_neg_of_neg_of_pos hδc' hsqrt_pos
        exact mul_neg_of_neg_of_pos h1 hsqrt_pos
      linarith [le_trans habs_nn hbound]
    have hriemannianFiberNormSq := hC g₁ P htie (le_trans hδ_le (le_max_left δ₀ 0)) hδ0 hδ x
    have henv := hCsob P P hR hPball hPball 0 (Set.mem_Icc.mpr ⟨le_refl 0, zero_le_one⟩) x
    simp only [DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.convexPerturbation_zero] at henv
    let instTens12 : Bundle.RiemannianBundle
        (fun b : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 (2 + 1) I b) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 (2 + 1)
    set N : ℝ := ‖(CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 P).toSection x‖ with hN_def
    have hN_nn : 0 ≤ N := norm_nonneg _
    have hnorm_le : N ≤ Csob * R := by
      refine le_trans ?_ henv
      exact Finset.single_le_sum (f := fun j =>
          letI : Bundle.RiemannianBundle
              (fun b : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 (2 + j) I b) :=
            DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 (2 + j)
          ‖(CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x‖)
          (fun j _ =>
            letI : Bundle.RiemannianBundle
                (fun b : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 (2 + j) I b) :=
              DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 (2 + j)
            norm_nonneg ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P).toSection x))
          (by simp : (1 : ℕ) ∈ Finset.range 3)
    have hsq : N ^ 2 ≤ (Csob * R) ^ 2 := by nlinarith [hnorm_le, hN_nn]
    refine le_trans hriemannianFiberNormSq ?_
    rw [show (C * (Csob * R)) ^ 2 = C ^ 2 * (Csob * R) ^ 2 from by rw [mul_pow]]
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg C)
  · intro i hi
    have hbnd : ∀ n ∈ Finset.range (i + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (raisedKoszul (I := I) g₀ g₁)‖ ^ 2 ≤
          10 * R ^ 2 := by
      intro n hn
      have hni : n ≤ i := by have := Finset.mem_range.mp hn; omega
      have h3a := norm_iteratedCovGrad_raisedKoszul_eq_norm_iteratedCovGrad_koszulCovecCc (I := I) g₀ g₁ P htie n
      have h3b := koszul_l2_succ (I := I) (M := M) g₀ P n
      have hPn1 : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (n + 1) P‖ ≤ R := hPball (n + 1) (by omega)
      have hPn1sq : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (n + 1) P‖ ^ 2 ≤ R ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hPn1 2
      have hle : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (raisedKoszul (I := I) g₀ g₁)‖ ^ 2 ≤
          10 * R ^ 2 := by
        rw [h3a]
        nlinarith [h3b, hPn1sq]
      exact hle
    refine le_trans (Finset.sum_le_sum hbnd) (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

end RaisedKoszulSuccHelpers

end DifferentialGeometry.Analysis.Sobolev

end
