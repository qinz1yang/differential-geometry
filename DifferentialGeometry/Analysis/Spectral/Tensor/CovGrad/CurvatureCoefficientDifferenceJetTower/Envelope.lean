module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.TraceGrid
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.JetIntegral
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.AntidiagonalTupleGridIntegral

public section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg)

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Metric.Perturbation (gFibreOpBound metricCauchySchwarzBound)
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev (ccTensorBilinSymm ccTensorBilinSymm_contMDiff ccTensorBilinSymm_apply ccTensorBilinSymm_symm)
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction (smoothCcTensorBilinForm ccTensorBilin_apply ccTensorModel)
open DifferentialGeometry.Geometry.TensorField.Mixed (ccTensorMultilinear)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]


namespace Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower
end Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower

open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower

omit [I.Boundaryless] in
theorem riemannianFiberNormSq_iteratedCovGrad_riemannCoeff_metricFactorTelescope_diagonalProductGrid_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
                ricciOrderZeroRiemannMixedCoeff (I := I) (M := M) g₀ g₁)).toSection x) ≤
          C i * ∑ k ∈ Finset.range (i + 3),
            ∑ n ∈ Finset.range (k + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                ∏ m : Fin n,
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) := by
  classical
  obtain ⟨CC, hCC_nn, hCC⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_riemannCoeff_metricFactorTelescope_traceConversion_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨C1, hC1_nn, hC1⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_riemannLoweringDifference_diagonalProductGrid_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_riemannLoweredBackgroundDifference_diagonalProductGrid_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨cbg, hcbg_nn, hcbg⟩ := DifferentialGeometry.Analysis.Spectral.exists_riemannianFiberNormSq_iteratedCovGrad_bound (I := I) (M := M) g₀ 0 4
    (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)
  refine ⟨fun i => CC i * ∑ j ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (i + 1),
      (2 * cbg l + (2 * CA l + C1 l) * Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindowMulConst l j),
    fun i => mul_nonneg (hCC_nn i) (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
      add_nonneg (by have := hcbg_nn l; linarith)
        (mul_nonneg (by have := hCA_nn l; have := hC1_nn l; linarith)
          (tWindowMulConst_nonneg l j))), ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound i x
  set b : ℕ → ℝ := fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x) with hb_def
  have hb : ∀ j, 0 ≤ b j :=
    fun j => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x _
  have hP : ∀ l : ℕ,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
          (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁)).toSection x) ≤
      2 * cbg l + 2 * CA l * Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindow b l := by
    intro l
    have hsplit : riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁ =
        riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁ +
          riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀ := by
      rw [riemannLoweredBackgroundDifference, sub_add_cancel]
    have hsec : (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁)).toSection x =
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
          (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x +
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
          (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)).toSection x := by
      rw [hsplit, iteratedCovGrad_add, SmoothCcTensor.toSection_add]
      rfl
    rw [hsec]
    refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 0 (4 + l) x _ _) ?_
    have h1 : riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
          (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁)).toSection x) ≤
        CA l * Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindow b l := by
      have h := hCA g₁ T htie hδ_le hδ0 hbound l x
      rw [← tWindow_eq_tripleSum (I := I) (M := M) g₀ T x l] at h
      exact h
    have h2 := hcbg l x
    linarith
  have hQ : ∀ l : ℕ,
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
          (riemannLoweredCc (I := I) (M := M) g₀ g₁ g₁ -
            riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁)).toSection x) ≤
      C1 l * Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindow b l := by
    intro l
    have h := hC1 g₁ T htie hδ_le hδ0 hbound l x
    rw [← tWindow_eq_tripleSum (I := I) (M := M) g₀ T x l] at h
    exact h
  refine le_trans (hCC g₁ T htie hδ_le hδ0 hbound i x) ?_
  rw [← tWindow_eq_tripleSum (I := I) (M := M) g₀ T x i]
  have hjl : ∀ j ∈ Finset.range (i + 1),
      (∑ n ∈ Finset.range (j + 1),
        ∑ e ∈ Finset.Nat.antidiagonalTuple n j,
          ∏ m : Fin n, b (e m)) *
        (∑ l ∈ Finset.range (i + 1 - j),
          (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
                (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁)).toSection x) +
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
                (riemannLoweredCc (I := I) (M := M) g₀ g₁ g₁ -
                  riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁)).toSection x))) ≤
      (∑ l ∈ Finset.range (i + 1),
        (2 * cbg l + (2 * CA l + C1 l) * Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindowMulConst l j)) * Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindow b i := by
    intro j hj
    have hjle : j ≤ i := by
      have := Finset.mem_range.mp hj
      omega
    have hgrid_eq : (∑ n ∈ Finset.range (j + 1),
        ∑ e ∈ Finset.Nat.antidiagonalTuple n j, ∏ m : Fin n, b (e m)) =
        Combinatorics.compositionGrid b j := rfl
    rw [hgrid_eq, mul_comm (Combinatorics.compositionGrid b j)]
    rw [Finset.sum_mul]
    have hterm : ∀ l ∈ Finset.range (i + 1 - j),
        (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
              (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁)).toSection x) +
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
              (riemannLoweredCc (I := I) (M := M) g₀ g₁ g₁ -
                riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁)).toSection x)) *
          Combinatorics.compositionGrid b j ≤
        (2 * cbg l + (2 * CA l + C1 l) * Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindowMulConst l j) * Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindow b i := by
      intro l hl
      have hlle : l ≤ i - j := by
        have := Finset.mem_range.mp hl
        omega
      have hlj : l + j ≤ i := by omega
      have hgrid_nn : 0 ≤ Combinatorics.compositionGrid b j :=
        Combinatorics.compositionGrid_nonneg b hb j
      have hgrid_le : Combinatorics.compositionGrid b j ≤ Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindow b i :=
        antidiagonalTupleGrid_le_tWindow b hb (by omega)
      have hsum_le : (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
              (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁)).toSection x) +
          riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
              (riemannLoweredCc (I := I) (M := M) g₀ g₁ g₁ -
                riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁)).toSection x)) ≤
          2 * cbg l + (2 * CA l + C1 l) * Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindow b l := by
        have h1 := hP l
        have h2 := hQ l
        have hW_nn : 0 ≤ Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindow b l := tWindow_nonneg b hb l
        nlinarith [hCA_nn l, hC1_nn l]
      calc (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
                (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁)).toSection x) +
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
              ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
                (riemannLoweredCc (I := I) (M := M) g₀ g₁ g₁ -
                  riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁)).toSection x)) *
            Combinatorics.compositionGrid b j
          ≤ (2 * cbg l + (2 * CA l + C1 l) * Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindow b l) *
              Combinatorics.compositionGrid b j :=
            mul_le_mul_of_nonneg_right hsum_le hgrid_nn
        _ = 2 * cbg l * Combinatorics.compositionGrid b j +
              (2 * CA l + C1 l) * (Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindow b l * Combinatorics.compositionGrid b j) := by
            ring
        _ ≤ 2 * cbg l * Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindow b i +
              (2 * CA l + C1 l) * (Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindowMulConst l j * Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindow b (l + j)) := by
            have hmul := tWindow_mul_antidiagonalTupleGrid_le b hb l j
            have hnn1 : 0 ≤ 2 * cbg l := by have := hcbg_nn l; linarith
            have hnn2 : 0 ≤ 2 * CA l + C1 l := by
              have := hCA_nn l; have := hC1_nn l; linarith
            exact add_le_add (mul_le_mul_of_nonneg_left hgrid_le hnn1)
              (mul_le_mul_of_nonneg_left hmul hnn2)
        _ ≤ 2 * cbg l * Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindow b i +
              (2 * CA l + C1 l) * (Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindowMulConst l j * Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindow b i) := by
            have hnn2 : 0 ≤ 2 * CA l + C1 l := by
              have := hCA_nn l; have := hC1_nn l; linarith
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (tWindow_mono b hb hlj)
                (tWindowMulConst_nonneg l j)) hnn2)
        _ = (2 * cbg l + (2 * CA l + C1 l) * Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindowMulConst l j) * Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindow b i := by
            ring
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (tWindow_nonneg b hb i)
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (by omega)) ?_
    intro l _ _
    exact add_nonneg (by have := hcbg_nn l; linarith)
      (mul_nonneg (by have := hCA_nn l; have := hC1_nn l; linarith)
        (tWindowMulConst_nonneg l j))
  calc CC i * ∑ j ∈ Finset.range (i + 1),
        (∑ n ∈ Finset.range (j + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n j,
            ∏ m : Fin n, b (e m)) *
          ∑ l ∈ Finset.range (i + 1 - j),
            (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
                  (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁)).toSection x) +
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (4 + l) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 4 l
                  (riemannLoweredCc (I := I) (M := M) g₀ g₁ g₁ -
                    riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁)).toSection x))
      ≤ CC i * ∑ j ∈ Finset.range (i + 1),
          (∑ l ∈ Finset.range (i + 1),
            (2 * cbg l + (2 * CA l + C1 l) * Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindowMulConst l j)) * Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindow b i :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hjl) (hCC_nn i)
    _ = CC i * (∑ j ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (i + 1),
          (2 * cbg l + (2 * CA l + C1 l) * Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindowMulConst l j)) * Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindow b i := by
        rw [← Finset.sum_mul]
        ring

omit [I.Boundaryless] in
theorem exists_ricciOrderZeroRiemannCoeff_sub_covariant_jet_bound
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
                ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)).toSection x) ≤
          C i * ∑ k ∈ Finset.range (i + 3),
            ∑ n ∈ Finset.range (k + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                ∏ m : Fin n,
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) T).toSection x) := by
  classical
  obtain ⟨Ca, hCa_nn, hCa⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_riemannMixedCoeff_backgroundDifference_diagonalProductGrid_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨Cb, hCb_nn, hCb⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_riemannCoeff_metricFactorTelescope_diagonalProductGrid_le
      (I := I) (M := M) g₀ hδ₀
  refine ⟨fun i => 2 * Cb i + 2 * Ca i,
    fun i => by have := hCa_nn i; have := hCb_nn i; linarith, ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound i x
  have hb : ∀ j : ℕ, 0 ≤ riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x) :=
    fun j => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x _
  rw [← tWindow_eq_tripleSum (I := I) (M := M) g₀ T x i]
  have hsplit : ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
      ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ =
      (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
        ricciOrderZeroRiemannMixedCoeff (I := I) (M := M) g₀ g₁) +
      (ricciOrderZeroRiemannMixedCoeff (I := I) (M := M) g₀ g₁ -
        ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀) := by
    rw [sub_add_sub_cancel]
  have hsec : (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
      (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
        ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)).toSection x =
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
          ricciOrderZeroRiemannMixedCoeff (I := I) (M := M) g₀ g₁)).toSection x +
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (ricciOrderZeroRiemannMixedCoeff (I := I) (M := M) g₀ g₁ -
            ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)).toSection x := by
    rw [hsplit, iteratedCovGrad_add (I := I) g₀ 2 2 i _ _, SmoothCcTensor.toSection_add]
    rfl
  rw [hsec]
  refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x _ _) ?_
  have h1 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
          ricciOrderZeroRiemannMixedCoeff (I := I) (M := M) g₀ g₁)).toSection x) ≤
      Cb i * Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) i := by
    rw [tWindow_eq_tripleSum (I := I) (M := M) g₀ T x i]
    exact hCb g₁ T htie hδ_le hδ0 hbound i x
  have h2 : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroRiemannMixedCoeff (I := I) (M := M) g₀ g₁ -
          ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)).toSection x) ≤
      Ca i * Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) i := by
    rw [tWindow_eq_tripleSum (I := I) (M := M) g₀ T x i]
    exact hCa g₁ T htie hδ_le hδ0 hbound i x
  rw [show (2 * Cb i + 2 * Ca i) *
      Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) i =
      2 * (Cb i * Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) i) +
        2 * (Ca i * Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.tWindow (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) i) from by ring]
  linarith

theorem slotInsertEndoCc_ricEndoBackgroundDifferenceField_perOrder_l2_ballUniform
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a →
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
              (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))‖ ^ 2 ≤ K i := by
  obtain ⟨C, hC_nn, hgrid⟩ :=
    exists_ricEndoBackgroundDifferenceField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨Kg, hKg_nn, hKg⟩ :=
    curvDiffGrid_integral_ballUniform_window (I := I) (M := M) g₀ a ha_super hR
  refine ⟨fun i => C i * ∑ k ∈ Finset.range (i + 3), Kg k,
    fun i => mul_nonneg (hC_nn i) (Finset.sum_nonneg (fun k _ => hKg_nn k)), ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball i hi
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hδ0 : 0 ≤ δ := by
      obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, v ≠ 0 := by
        have : Nontrivial (TangentSpace I x₀) := by
          have hfr : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
            have heq : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E := rfl
            rw [heq]; exact Nat.pos_of_ne_zero (NeZero.ne _)
          exact Module.nontrivial_of_finrank_pos hfr
        exact exists_ne 0
      have hpos : 0 < g₀.inner x₀ v v := g₀.pos x₀ v hv
      have hbound := hδ x₀ v v
      have hsqrt_pos : 0 < Real.sqrt (g₀.inner x₀ v v) := Real.sqrt_pos.mpr hpos
      have habs_nn : 0 ≤ |ccTensorBilinSymm (I := I) g₀ P x₀ v v| := abs_nonneg _
      by_contra hδc
      have hδc' : δ < 0 := lt_of_not_ge hδc
      have hrhs_neg : δ * Real.sqrt (g₀.inner x₀ v v) * Real.sqrt (g₀.inner x₀ v v) < 0 := by
        have h1 : δ * Real.sqrt (g₀.inner x₀ v v) < 0 := mul_neg_of_neg_of_pos hδc' hsqrt_pos
        exact mul_neg_of_neg_of_pos h1 hsqrt_pos
      linarith [le_trans habs_nn hbound]
    have hkle : ∀ k ∈ Finset.range (i + 3), k ≤ a + 2 := by
      intro k hk
      rw [Finset.mem_range] at hk
      omega
    have hF_int : MeasureTheory.Integrable
        (fun x => C i * ∑ k ∈ Finset.range (i + 3),
          ∑ n ∈ Finset.range (k + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
        (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
      (MeasureTheory.integrable_finsetSum _
        (fun k hk => (hKg P hPball k (hkle k hk)).1)).const_mul (C i)
    have key := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 1 (1 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
          (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁)))
      (fun x => C i * ∑ k ∈ Finset.range (i + 3),
        ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
      hF_int
      (fun x => hgrid g₁ P htie hδ_le hδ0 hδ i x)
    refine le_trans key ?_
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ (fun k hk => (hKg P hPball k (hkle k hk)).1)]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun k hk => (hKg P hPball k (hkle k hk)).2)) (hC_nn i)
  · have hM' : IsEmpty M := not_nonempty_iff.mp hM
    have hz : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
          (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))‖ = 0 := by
      rw [SmoothCcTensor.norm_def, Integration.L2.Pairing.tensorL2Norm_def, Integration.L2.Pairing.tensorL2Inner,
        MeasureTheory.integral_of_isEmpty, Real.sqrt_zero]
    rw [hz]
    simpa using mul_nonneg (hC_nn i) (Finset.sum_nonneg (fun k _ => hKg_nn k))

theorem ricciOrderZeroRiemannCoeff_backgroundDifference_perOrder_l2_ballUniform
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a →
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
              ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2 ≤ K i := by
  obtain ⟨C, hC_nn, hgrid⟩ :=
    exists_ricciOrderZeroRiemannCoeff_sub_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨Kg, hKg_nn, hKg⟩ :=
    curvDiffGrid_integral_ballUniform_window (I := I) (M := M) g₀ a ha_super hR
  refine ⟨fun i => C i * ∑ k ∈ Finset.range (i + 3), Kg k,
    fun i => mul_nonneg (hC_nn i) (Finset.sum_nonneg (fun k _ => hKg_nn k)), ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball i hi
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hδ0 : 0 ≤ δ := by
      obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, v ≠ 0 := by
        have : Nontrivial (TangentSpace I x₀) := by
          have hfr : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
            have heq : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E := rfl
            rw [heq]; exact Nat.pos_of_ne_zero (NeZero.ne _)
          exact Module.nontrivial_of_finrank_pos hfr
        exact exists_ne 0
      have hpos : 0 < g₀.inner x₀ v v := g₀.pos x₀ v hv
      have hbound := hδ x₀ v v
      have hsqrt_pos : 0 < Real.sqrt (g₀.inner x₀ v v) := Real.sqrt_pos.mpr hpos
      have habs_nn : 0 ≤ |ccTensorBilinSymm (I := I) g₀ P x₀ v v| := abs_nonneg _
      by_contra hδc
      have hδc' : δ < 0 := lt_of_not_ge hδc
      have hrhs_neg : δ * Real.sqrt (g₀.inner x₀ v v) * Real.sqrt (g₀.inner x₀ v v) < 0 := by
        have h1 : δ * Real.sqrt (g₀.inner x₀ v v) < 0 := mul_neg_of_neg_of_pos hδc' hsqrt_pos
        exact mul_neg_of_neg_of_pos h1 hsqrt_pos
      linarith [le_trans habs_nn hbound]
    have hkle : ∀ k ∈ Finset.range (i + 3), k ≤ a + 2 := by
      intro k hk
      rw [Finset.mem_range] at hk
      omega
    have hF_int : MeasureTheory.Integrable
        (fun x => C i * ∑ k ∈ Finset.range (i + 3),
          ∑ n ∈ Finset.range (k + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
        (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
      (MeasureTheory.integrable_finsetSum _
        (fun k hk => (hKg P hPball k (hkle k hk)).1)).const_mul (C i)
    have key := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 2 (2 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
          ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀))
      (fun x => C i * ∑ k ∈ Finset.range (i + 3),
        ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
      hF_int
      (fun x => hgrid g₁ P htie hδ_le hδ0 hδ i x)
    refine le_trans key ?_
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ (fun k hk => (hKg P hPball k (hkle k hk)).1)]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun k hk => (hKg P hPball k (hkle k hk)).2)) (hC_nn i)
  · have hM' : IsEmpty M := not_nonempty_iff.mp hM
    have hz : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
          ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)‖ = 0 := by
      rw [SmoothCcTensor.norm_def, Integration.L2.Pairing.tensorL2Norm_def, Integration.L2.Pairing.tensorL2Inner,
        MeasureTheory.integral_of_isEmpty, Real.sqrt_zero]
    rw [hz]
    simpa using mul_nonneg (hC_nn i) (Finset.sum_nonneg (fun k _ => hKg_nn k))

theorem ricciOrderZeroCurvCoeff_backgroundDifference_perOrder_l2_ballUniform
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ), i ≤ a →
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁ -
              ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2 ≤ K i := by
  obtain ⟨K, hK_nn, hK⟩ :=
    slotInsertEndoCc_ricEndoBackgroundDifferenceField_perOrder_l2_ballUniform
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨fun i => 4 * (Module.finrank ℝ E : ℝ) * K i,
    fun i => mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (hK_nn i), ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball i hi
  have hKi := hK g₁ P hδ_le hδ htie hPball i hi
  have hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁ -
              ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)).toSection x) ≤
        4 * (Module.finrank ℝ E : ℝ) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
                (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))).toSection x) := by
    intro x
    have hsec : (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁ -
            ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)).toSection x =
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 1
              (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))).toSection x +
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
              (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
                (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 1
                  (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁)))
              (Equiv.swap (0 : Fin 2) 1))).toSection x := by
      rw [ricciOrderZeroCurvCoeff_backgroundDifference_decomp (I := I) (M := M) g₀ g₁,
        iteratedCovGrad_add (I := I) g₀ 2 2 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 1
            (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))
          (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 1
                (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁)))
            (Equiv.swap (0 : Fin 2) 1)),
        SmoothCcTensor.toSection_add]
      rfl
    rw [hsec]
    refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x _ _) ?_
    have hswap : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 1
                (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁)))
            (Equiv.swap (0 : Fin 2) 1))).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 1
              (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq (I := I) (M := M) g₀ 2 2
        (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1)
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 1
          (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁)) i x
    rw [hswap]
    have hendo : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 1
            (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))).toSection x) ≤
        (Module.finrank ℝ E : ℝ) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
                (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))).toSection x) := by
      have h := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) (M := M) g₀ 1
        (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁) i x
      rw [pow_one] at h
      exact h
    linarith [hendo]
  have hF_int : MeasureTheory.Integrable
      (fun x => 4 * (Module.finrank ℝ E : ℝ) *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
              (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))).toSection x))
      (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 1 (1 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
          (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁)))).const_mul _
  have key := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 2 (2 + i)
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
      (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁ -
        ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀))
    (fun x => 4 * (Module.finrank ℝ E : ℝ) *
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
            (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))).toSection x))
    hF_int hpt
  refine le_trans key ?_
  rw [MeasureTheory.integral_const_mul]
  rw [← Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ 1 (1 + i)
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
        (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁)))]
  rw [← SmoothCcTensor.norm_def]
  exact mul_le_mul_of_nonneg_left hKi (by positivity)


namespace Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower

lemma tame_sq_le_two_add (t u v c1 c2 : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (htri : t ≤ u + v) (h1 : u ^ 2 ≤ c1) (h2 : v ^ 2 ≤ c2) : t ^ 2 ≤ 2 * (c1 + c2) := by
  have huv : 0 ≤ u + v := by linarith
  nlinarith [mul_le_mul htri htri ht huv, sq_nonneg (u - v), h1, h2, hu, hv]

end Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem raisedKoszul_perOrder_l2_le_iteratedCovGrad_succ
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    (n : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (Tensor.CovGrad.ConnectionDifference.raisedKoszul (I := I) g₀ g₁)‖ ^ 2 ≤
      10 * ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (n + 1) T‖ ^ 2 := by
  have hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + n) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (Tensor.CovGrad.ConnectionDifference.raisedKoszul (I := I) g₀ g₁)).toSection x) ≤
        10 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (n + 1)) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (n + 1) T).toSection x) := by
    intro x
    exact DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.riemannianFiberNormSq_iteratedCovGrad_raisedKoszul_pointwise (I := I) (M := M) g₀ g₁ T htie n x
  have hF_int : MeasureTheory.Integrable
      (fun x => 10 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (n + 1)) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (n + 1) T).toSection x))
      (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 0 (2 + (n + 1))
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (n + 1) T)).const_mul _
  have key := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 1 (2 + n)
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 n (Tensor.CovGrad.ConnectionDifference.raisedKoszul (I := I) g₀ g₁))
    (fun x => 10 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (n + 1)) x
      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (n + 1) T).toSection x))
    hF_int hpt
  refine le_trans key ?_
  rw [MeasureTheory.integral_const_mul]
  rw [← Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ 0
    (2 + (n + 1)) (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (n + 1) T)]
  rw [← SmoothCcTensor.norm_def]

theorem slotInsertEndoCc_ricEndoBackgroundDifferenceField_perOrder_l2_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
                (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 3),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  obtain ⟨C, hC_nn, hgrid⟩ :=
    exists_ricEndoBackgroundDifferenceField_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨Kg, hKg_nn, hKg⟩ :=
    antidiagonalTupleGrid_integral_ballUniform_tameWindow (I := I) (M := M) g₀ a ha_super hR
  refine ⟨fun i => C i * ∑ k ∈ Finset.range (i + 3), Kg k,
    fun i => mul_nonneg (hC_nn i) (Finset.sum_nonneg (fun k _ => hKg_nn k)), ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball i
  have hwin_nn : 0 ≤ ∑ j ∈ Finset.range (i + 3),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hδ0 : 0 ≤ δ := by
      obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, v ≠ 0 := by
        have : Nontrivial (TangentSpace I x₀) := by
          have hfr : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
            have heq : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E := rfl
            rw [heq]; exact Nat.pos_of_ne_zero (NeZero.ne _)
          exact Module.nontrivial_of_finrank_pos hfr
        exact exists_ne 0
      have hpos : 0 < g₀.inner x₀ v v := g₀.pos x₀ v hv
      have hbound := hδ x₀ v v
      have hsqrt_pos : 0 < Real.sqrt (g₀.inner x₀ v v) := Real.sqrt_pos.mpr hpos
      have habs_nn : 0 ≤ |ccTensorBilinSymm (I := I) g₀ P x₀ v v| := abs_nonneg _
      by_contra hδc
      have hδc' : δ < 0 := lt_of_not_ge hδc
      have hrhs_neg : δ * Real.sqrt (g₀.inner x₀ v v) * Real.sqrt (g₀.inner x₀ v v) < 0 := by
        have h1 : δ * Real.sqrt (g₀.inner x₀ v v) < 0 := mul_neg_of_neg_of_pos hδc' hsqrt_pos
        exact mul_neg_of_neg_of_pos h1 hsqrt_pos
      linarith [le_trans habs_nn hbound]
    have hF_int : MeasureTheory.Integrable
        (fun x => C i * ∑ k ∈ Finset.range (i + 3),
          ∑ n ∈ Finset.range (k + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
        (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
      (MeasureTheory.integrable_finsetSum _
        (fun k hk => (hKg P hPball k).1)).const_mul (C i)
    have key := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 1 (1 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
          (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁)))
      (fun x => C i * ∑ k ∈ Finset.range (i + 3),
        ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
      hF_int
      (fun x => hgrid g₁ P htie hδ_le hδ0 hδ i x)
    refine le_trans key ?_
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ (fun k hk => (hKg P hPball k).1)]
    have hsum_le : ∑ k ∈ Finset.range (i + 3),
          (∫ x, ∑ n ∈ Finset.range (k + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                ∏ m : Fin n,
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
        (∑ k ∈ Finset.range (i + 3), Kg k) *
          (1 + ∑ j ∈ Finset.range (i + 3), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun k hk => ?_)
      refine le_trans (hKg P hPball k).2 ?_
      refine mul_le_mul_of_nonneg_left ?_ (hKg_nn k)
      have hsub : ∑ j ∈ Finset.range (k + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 ≤
          ∑ j ∈ Finset.range (i + 3), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono ?_) (fun j _ _ => sq_nonneg _)
        rw [Finset.mem_range] at hk
        omega
      linarith
    calc C i * ∑ k ∈ Finset.range (i + 3),
            (∫ x, ∑ n ∈ Finset.range (k + 1),
                ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                  ∏ m : Fin n,
                    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀))
        ≤ C i * ((∑ k ∈ Finset.range (i + 3), Kg k) *
            (1 + ∑ j ∈ Finset.range (i + 3), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (hC_nn i)
      _ = (C i * ∑ k ∈ Finset.range (i + 3), Kg k) *
            (1 + ∑ j ∈ Finset.range (i + 3), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
          ring
  · have hM' : IsEmpty M := not_nonempty_iff.mp hM
    have hz : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
          (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))‖ = 0 := by
      rw [SmoothCcTensor.norm_def, Integration.L2.Pairing.tensorL2Norm_def, Integration.L2.Pairing.tensorL2Inner,
        MeasureTheory.integral_of_isEmpty, Real.sqrt_zero]
    rw [hz]
    have hK_nn : 0 ≤ C i * ∑ k ∈ Finset.range (i + 3), Kg k :=
      mul_nonneg (hC_nn i) (Finset.sum_nonneg (fun k _ => hKg_nn k))
    nlinarith [hwin_nn, hK_nn]

theorem ricciOrderZeroRiemannCoeff_backgroundDifference_perOrder_l2_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
                ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 3),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  obtain ⟨C, hC_nn, hgrid⟩ :=
    exists_ricciOrderZeroRiemannCoeff_sub_covariant_jet_bound
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨Kg, hKg_nn, hKg⟩ :=
    antidiagonalTupleGrid_integral_ballUniform_tameWindow (I := I) (M := M) g₀ a ha_super hR
  refine ⟨fun i => C i * ∑ k ∈ Finset.range (i + 3), Kg k,
    fun i => mul_nonneg (hC_nn i) (Finset.sum_nonneg (fun k _ => hKg_nn k)), ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball i
  have hwin_nn : 0 ≤ ∑ j ∈ Finset.range (i + 3),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hM : Nonempty M
  · obtain ⟨x₀⟩ := hM
    have hδ0 : 0 ≤ δ := by
      obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, v ≠ 0 := by
        have : Nontrivial (TangentSpace I x₀) := by
          have hfr : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
            have heq : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E := rfl
            rw [heq]; exact Nat.pos_of_ne_zero (NeZero.ne _)
          exact Module.nontrivial_of_finrank_pos hfr
        exact exists_ne 0
      have hpos : 0 < g₀.inner x₀ v v := g₀.pos x₀ v hv
      have hbound := hδ x₀ v v
      have hsqrt_pos : 0 < Real.sqrt (g₀.inner x₀ v v) := Real.sqrt_pos.mpr hpos
      have habs_nn : 0 ≤ |ccTensorBilinSymm (I := I) g₀ P x₀ v v| := abs_nonneg _
      by_contra hδc
      have hδc' : δ < 0 := lt_of_not_ge hδc
      have hrhs_neg : δ * Real.sqrt (g₀.inner x₀ v v) * Real.sqrt (g₀.inner x₀ v v) < 0 := by
        have h1 : δ * Real.sqrt (g₀.inner x₀ v v) < 0 := mul_neg_of_neg_of_pos hδc' hsqrt_pos
        exact mul_neg_of_neg_of_pos h1 hsqrt_pos
      linarith [le_trans habs_nn hbound]
    have hF_int : MeasureTheory.Integrable
        (fun x => C i * ∑ k ∈ Finset.range (i + 3),
          ∑ n ∈ Finset.range (k + 1),
            ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
              ∏ m : Fin n,
                riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                  ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
        (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
      (MeasureTheory.integrable_finsetSum _
        (fun k hk => (hKg P hPball k).1)).const_mul (C i)
    have key := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 2 (2 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
          ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀))
      (fun x => C i * ∑ k ∈ Finset.range (i + 3),
        ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x))
      hF_int
      (fun x => hgrid g₁ P htie hδ_le hδ0 hδ i x)
    refine le_trans key ?_
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ (fun k hk => (hKg P hPball k).1)]
    have hsum_le : ∑ k ∈ Finset.range (i + 3),
          (∫ x, ∑ n ∈ Finset.range (k + 1),
              ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                ∏ m : Fin n,
                  riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                    ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
            ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤
        (∑ k ∈ Finset.range (i + 3), Kg k) *
          (1 + ∑ j ∈ Finset.range (i + 3), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun k hk => ?_)
      refine le_trans (hKg P hPball k).2 ?_
      refine mul_le_mul_of_nonneg_left ?_ (hKg_nn k)
      have hsub : ∑ j ∈ Finset.range (k + 1), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 ≤
          ∑ j ∈ Finset.range (i + 3), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono ?_) (fun j _ _ => sq_nonneg _)
        rw [Finset.mem_range] at hk
        omega
      linarith
    calc C i * ∑ k ∈ Finset.range (i + 3),
            (∫ x, ∑ n ∈ Finset.range (k + 1),
                ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
                  ∏ m : Fin n,
                    riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                      ((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x)
              ∂(riemannianVolumeMeasure (I := I) (M := M) g₀))
        ≤ C i * ((∑ k ∈ Finset.range (i + 3), Kg k) *
            (1 + ∑ j ∈ Finset.range (i + 3), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (hC_nn i)
      _ = (C i * ∑ k ∈ Finset.range (i + 3), Kg k) *
            (1 + ∑ j ∈ Finset.range (i + 3), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
          ring
  · have hM' : IsEmpty M := not_nonempty_iff.mp hM
    have hz : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
          ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)‖ = 0 := by
      rw [SmoothCcTensor.norm_def, Integration.L2.Pairing.tensorL2Norm_def, Integration.L2.Pairing.tensorL2Inner,
        MeasureTheory.integral_of_isEmpty, Real.sqrt_zero]
    rw [hz]
    have hK_nn : 0 ≤ C i * ∑ k ∈ Finset.range (i + 3), Kg k :=
      mul_nonneg (hC_nn i) (Finset.sum_nonneg (fun k _ => hKg_nn k))
    nlinarith [hwin_nn, hK_nn]

theorem ricciOrderZeroCurvCoeff_backgroundDifference_perOrder_l2_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁ -
                ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 3),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  obtain ⟨K, hK_nn, hK⟩ :=
    slotInsertEndoCc_ricEndoBackgroundDifferenceField_perOrder_l2_tameEnvelope
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨fun i => 4 * (Module.finrank ℝ E : ℝ) * K i,
    fun i => mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (hK_nn i), ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball i
  have hKi := hK g₁ P hδ_le hδ htie hPball i
  have hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁ -
              ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)).toSection x) ≤
        4 * (Module.finrank ℝ E : ℝ) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
                (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))).toSection x) := by
    intro x
    have hsec : (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁ -
            ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)).toSection x =
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 1
              (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))).toSection x +
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
              (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
                (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 1
                  (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁)))
              (Equiv.swap (0 : Fin 2) 1))).toSection x := by
      rw [ricciOrderZeroCurvCoeff_backgroundDifference_decomp (I := I) (M := M) g₀ g₁,
        iteratedCovGrad_add (I := I) g₀ 2 2 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 1
            (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))
          (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 1
                (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁)))
            (Equiv.swap (0 : Fin 2) 1)),
        SmoothCcTensor.toSection_add]
      rfl
    rw [hsec]
    refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 2 (2 + i) x _ _) ?_
    have hswap : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
            (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 2 (Equiv.swap (0 : Fin 2) 1)
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 1
                (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁)))
            (Equiv.swap (0 : Fin 2) 1))).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 1
              (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))).toSection x) :=
      riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq (I := I) (M := M) g₀ 2 2
        (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1)
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 1
          (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁)) i x
    rw [hswap]
    have hendo : riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 1
            (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))).toSection x) ≤
        (Module.finrank ℝ E : ℝ) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
            ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
                (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))).toSection x) := by
      have h := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo (I := I) (M := M) g₀ 1
        (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁) i x
      rw [pow_one] at h
      exact h
    linarith [hendo]
  have hF_int : MeasureTheory.Integrable
      (fun x => 4 * (Module.finrank ℝ E : ℝ) *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
              (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))).toSection x))
      (riemannianVolumeMeasure (I := I) (M := M) g₀) :=
    (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g₀ 1 (1 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
          (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁)))).const_mul _
  have key := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs (I := I) (M := M) g₀ 2 (2 + i)
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
      (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁ -
        ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀))
    (fun x => 4 * (Module.finrank ℝ E : ℝ) *
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
            (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))).toSection x))
    hF_int hpt
  refine le_trans key ?_
  rw [MeasureTheory.integral_const_mul]
  rw [← Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g₀ 1 (1 + i)
    (CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
        (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁)))]
  rw [← SmoothCcTensor.norm_def]
  calc 4 * (Module.finrank ℝ E : ℝ) *
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g₀ 0
              (ricEndoBackgroundDifferenceField (I := I) (M := M) g₀ g₁))‖ ^ 2
      ≤ 4 * (Module.finrank ℝ E : ℝ) *
          (K i * (1 + ∑ j ∈ Finset.range (i + 3),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left hKi ?_
        exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
    _ = 4 * (Module.finrank ℝ E : ℝ) * K i *
          (1 + ∑ j ∈ Finset.range (i + 3),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by ring

theorem ricciOrderZeroBaseCoeff_backgroundDifference_perOrder_l2_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              ((ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
                  ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁) -
                (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ -
                  ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀))‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 3),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  obtain ⟨KR, hKR_nn, hKR⟩ :=
    ricciOrderZeroRiemannCoeff_backgroundDifference_perOrder_l2_tameEnvelope
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  obtain ⟨KC, hKC_nn, hKC⟩ :=
    ricciOrderZeroCurvCoeff_backgroundDifference_perOrder_l2_tameEnvelope
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨fun i => 2 * (KR i + KC i), fun i => by linarith [hKR_nn i, hKC_nn i], ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball i
  have hwin_nn : 0 ≤ ∑ j ∈ Finset.range (i + 3),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hR2 := hKR g₁ P hδ_le hδ htie hPball i
  have hC2 := hKC g₁ P hδ_le hδ htie hPball i
  have hre : (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
        ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁) -
      (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ -
        ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀) =
      (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
        ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀) -
      (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁ -
        ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀) := by
    abel
  rw [hre, iteratedCovGrad_sub (I := I) g₀ 2 2 i
    (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
      ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)
    (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁ -
      ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)]
  have hkey := tame_sq_le_two_add
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
          ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)
      - CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁ -
          ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)‖
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
          ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀)‖
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁ -
          ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)‖
    (KR i * (1 + ∑ j ∈ Finset.range (i + 3), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2))
    (KC i * (1 + ∑ j ∈ Finset.range (i + 3), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2))
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_sub_le _ _) hR2 hC2
  refine le_trans hkey (le_of_eq ?_)
  ring

theorem ricciOrderZeroBaseCoeff_perOrder_l2_tameEnvelope
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (_hδ : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w),
        (∀ j : ℕ, j ≤ a + 2 → ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ≤ R) →
        ∀ (i : ℕ),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
              (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
                ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁)‖ ^ 2 ≤
            K i * (1 + ∑ j ∈ Finset.range (i + 3),
              ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
  obtain ⟨KD, hKD_nn, hKD⟩ :=
    ricciOrderZeroBaseCoeff_backgroundDifference_perOrder_l2_tameEnvelope
      (I := I) (M := M) g₀ a ha_super hR hδ₀
  refine ⟨fun i => 2 * (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
      (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ -
        ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2 + KD i),
    fun i => by
      linarith [hKD_nn i, sq_nonneg ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ -
          ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)‖], ?_⟩
  intro g₁ P δ hδ_le hδ htie hPball i
  have hwin_nn : 0 ≤ ∑ j ∈ Finset.range (i + 3),
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hD := hKD g₁ P hδ_le hδ htie hPball i
  have hsplit : ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
      ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁ =
      (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ -
        ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀) +
      ((ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
          ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁) -
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ -
          ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)) := by
    abel
  rw [hsplit, iteratedCovGrad_add (I := I) g₀ 2 2 i
    (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ -
      ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)
    ((ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
        ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁) -
      (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ -
        ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀))]
  have hbg_le : ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
      (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ -
        ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2 ≤
      ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ -
          ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2 *
        (1 + ∑ j ∈ Finset.range (i + 3), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) := by
    have hbg_nn : 0 ≤ ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ -
          ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2 := sq_nonneg _
    nlinarith [hbg_nn, hwin_nn]
  have hkey := tame_sq_le_two_add
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ -
          ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)
      + CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        ((ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
            ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁) -
          (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ -
            ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀))‖
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ -
          ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)‖
    ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        ((ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₁ -
            ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁) -
          (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ -
            ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀))‖
    (‖CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciOrderZeroRiemannCoeff (I := I) (M := M) g₀ g₀ -
          ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₀)‖ ^ 2 *
      (1 + ∑ j ∈ Finset.range (i + 3), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2))
    (KD i * (1 + ∑ j ∈ Finset.range (i + 3), ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2))
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_add_le _ _) hbg_le hD
  refine le_trans hkey (le_of_eq ?_)
  ring

end Spectral
end Analysis
end DifferentialGeometry

end
