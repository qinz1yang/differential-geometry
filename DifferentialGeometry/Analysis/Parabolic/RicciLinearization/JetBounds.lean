module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.LieCorrection.OperatorDecompositions
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.LieCorrection.TraceDiagonalGrid
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.CovariantJetCancellation
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.Grid.H3Integral
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.OperatorFieldCompositionSobolevBounds

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.RicciFlow

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.CovariantJetCancellation
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem sum_iteratedCovGrad_norm_sq_two_smul
    (g : SmoothRiemannianMetric I M) (r s n : ℕ)
    (W : SmoothCcTensor g r s) :
    (∑ j ∈ Finset.range n,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j ((2 : ℝ) • W)‖ ^ 2) =
      4 * ∑ j ∈ Finset.range n,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j W‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [iteratedCovGrad_smul, norm_smul, Real.norm_eq_abs, mul_pow]
  norm_num

private theorem sq_sum_four_le (x y z w : ℝ) :
    (x + y + z + w) ^ 2 ≤ 4 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (x - w),
    sq_nonneg (y - z), sq_nonneg (y - w), sq_nonneg (z - w)]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem jet_sum2
    (g : SmoothRiemannianMetric I M) (r s n : ℕ)
    (W Z : SmoothCcTensor g r s) (A B : ℝ)
    (hW : (∑ j ∈ Finset.range n,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j W‖ ^ 2) ≤ A ^ 2)
    (hZ : (∑ j ∈ Finset.range n,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j Z‖ ^ 2) ≤ B ^ 2) :
    (∑ j ∈ Finset.range n,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j (W + Z)‖ ^ 2) ≤
      2 * (A ^ 2 + B ^ 2) := by
  have hterm : ∀ j ∈ Finset.range n,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j (W + Z)‖ ^ 2 ≤
        2 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j W‖ ^ 2 +
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j Z‖ ^ 2) := by
    intro j hj
    rw [iteratedCovGrad_add]
    have htri := norm_add_le
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j W)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j Z)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith only [hsq, sq_nonneg
      (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j W‖ -
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j Z‖)]
  calc
    _ ≤ ∑ j ∈ Finset.range n,
        2 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j W‖ ^ 2 +
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j Z‖ ^ 2) :=
      Finset.sum_le_sum hterm
    _ = 2 * ((∑ j ∈ Finset.range n,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j W‖ ^ 2) +
        (∑ j ∈ Finset.range n,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j Z‖ ^ 2)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * (A ^ 2 + B ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hW hZ) (by norm_num)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem jet_add4
    (g : SmoothRiemannianMetric I M) (r s n : ℕ)
    (A B C D : SmoothCcTensor g r s) (a b c d : ℝ)
    (hA : (∑ j ∈ Finset.range n,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2) ≤ a ^ 2)
    (hB : (∑ j ∈ Finset.range n,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ ^ 2) ≤ b ^ 2)
    (hC : (∑ j ∈ Finset.range n,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j C‖ ^ 2) ≤ c ^ 2)
    (hD : (∑ j ∈ Finset.range n,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j D‖ ^ 2) ≤ d ^ 2) :
    (∑ j ∈ Finset.range n,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j
        ((-2 : ℝ) • A + ((B + C) + D))‖ ^ 2) ≤
      4 * (4 * a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  classical
  have hper : ∀ j : ℕ,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j
        ((-2 : ℝ) • A + ((B + C) + D))‖ ^ 2 ≤
      4 * (4 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2 +
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ ^ 2 +
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j C‖ ^ 2 +
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j D‖ ^ 2) := by
    intro j
    let XA := DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j A
    let XB := DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j B
    let XC := DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j C
    let XD := DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j D
    have hgrad : DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j
        ((-2 : ℝ) • A + ((B + C) + D)) =
        (-2 : ℝ) • XA + ((XB + XC) + XD) := by
      rw [iteratedCovGrad_add, iteratedCovGrad_smul,
        iteratedCovGrad_add, iteratedCovGrad_add]
    rw [hgrad]
    let x : ℝ := 2 * ‖XA‖
    let y : ℝ := ‖XB‖
    let z : ℝ := ‖XC‖
    let w : ℝ := ‖XD‖
    have hx : 0 ≤ x := mul_nonneg (by norm_num) (norm_nonneg _)
    have hy : 0 ≤ y := norm_nonneg _
    have hz : 0 ≤ z := norm_nonneg _
    have hw : 0 ≤ w := norm_nonneg _
    have htri0 := norm_add_le ((-2 : ℝ) • XA) ((XB + XC) + XD)
    have htri1 := norm_add_le (XB + XC) XD
    have htri2 := norm_add_le XB XC
    have hsmul : ‖(-2 : ℝ) • XA‖ = x := by
      simp only [x, norm_smul, Real.norm_eq_abs]
      norm_num
    have htri : ‖(-2 : ℝ) • XA + ((XB + XC) + XD)‖ ≤ x + y + z + w := by
      rw [hsmul] at htri0
      dsimp only [y, z, w] at htri0 htri1 htri2 ⊢
      linarith
    have hsq : ‖(-2 : ℝ) • XA + ((XB + XC) + XD)‖ ^ 2 ≤
        (x + y + z + w) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact hsq.trans ((sq_sum_four_le x y z w).trans_eq (by
      simp only [x, y, z, w, XA, XB, XC, XD]
      ring))
  calc
    (∑ j ∈ Finset.range n,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j
          ((-2 : ℝ) • A + ((B + C) + D))‖ ^ 2)
        ≤ ∑ j ∈ Finset.range n,
          4 * (4 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2 +
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ ^ 2 +
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j C‖ ^ 2 +
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j D‖ ^ 2) :=
      Finset.sum_le_sum fun j _ => hper j
    _ = 4 * (4 * (∑ j ∈ Finset.range n,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2) +
        (∑ j ∈ Finset.range n,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ ^ 2) +
        (∑ j ∈ Finset.range n,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j C‖ ^ 2) +
        (∑ j ∈ Finset.range n,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j D‖ ^ 2)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 4 * (4 * a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
      gcongr

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem jet_add5
    (g : SmoothRiemannianMetric I M) (r s n : ℕ)
    (A B C D F : SmoothCcTensor g r s) (a b c d f : ℝ)
    (hA : (∑ j ∈ Finset.range n,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2) ≤ a ^ 2)
    (hB : (∑ j ∈ Finset.range n,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ ^ 2) ≤ b ^ 2)
    (hC : (∑ j ∈ Finset.range n,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j C‖ ^ 2) ≤ c ^ 2)
    (hD : (∑ j ∈ Finset.range n,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j D‖ ^ 2) ≤ d ^ 2)
    (hF : (∑ j ∈ Finset.range n,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j F‖ ^ 2) ≤ f ^ 2) :
    (∑ j ∈ Finset.range n,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j
        (A + ((((B + C) + D) + F)))‖ ^ 2) ≤
      5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + f ^ 2) := by
  classical
  have hper : ∀ j : ℕ,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j
        (A + ((((B + C) + D) + F)))‖ ^ 2 ≤
      5 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2 +
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ ^ 2 +
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j C‖ ^ 2 +
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j D‖ ^ 2 +
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j F‖ ^ 2) := by
    intro j
    rw [iteratedCovGrad_add, iteratedCovGrad_add, iteratedCovGrad_add,
      iteratedCovGrad_add]
    let x : ℝ := ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j A‖
    let y : ℝ := ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j B‖
    let z : ℝ := ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j C‖
    let w : ℝ := ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j D‖
    let u : ℝ := ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j F‖
    have htri :
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j A +
          (((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j B +
            DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j C) +
            DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j D) +
            DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j F)‖ ≤ x + y + z + w + u := by
      calc
        _ ≤ ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ +
            ‖((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j B +
              DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j C) +
              DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j D) +
              DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j F‖ := norm_add_le _ _
        _ ≤ ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ +
            (‖(DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j B +
              DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j C) +
              DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j D‖ +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j F‖) :=
            by
              gcongr
              exact norm_add_le _ _
        _ ≤ ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ +
            ((‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j B +
              DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j C‖ +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j D‖) +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j F‖) :=
            by
              gcongr
              exact norm_add_le _ _
        _ ≤ ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ +
            (((‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j C‖) +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j D‖) +
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j F‖) :=
            by
              gcongr
              exact norm_add_le _ _
        _ = x + y + z + w + u := by simp only [x, y, z, w, u]; ring
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact hsq.trans ((Analysis.sq_sum_five_le x y z w u).trans_eq
      (by simp only [x, y, z, w, u]))
  calc
    _ ≤ ∑ j ∈ Finset.range n,
        5 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2 +
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ ^ 2 +
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j C‖ ^ 2 +
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j D‖ ^ 2 +
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j F‖ ^ 2) :=
      Finset.sum_le_sum fun j _ => hper j
    _ = 5 * ((∑ j ∈ Finset.range n,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2) +
        (∑ j ∈ Finset.range n,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ ^ 2) +
        (∑ j ∈ Finset.range n,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j C‖ ^ 2) +
        (∑ j ∈ Finset.range n,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j D‖ ^ 2) +
        (∑ j ∈ Finset.range n,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j F‖ ^ 2)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + f ^ 2) := by
      gcongr

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem jet_add2
    (g : SmoothRiemannianMetric I M) (r s n : ℕ)
    (A B : SmoothCcTensor g r s) (a b : ℝ)
    (hA : (∑ j ∈ Finset.range n,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2) ≤ a ^ 2)
    (hB : (∑ j ∈ Finset.range n,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ ^ 2) ≤ b ^ 2) :
    (∑ j ∈ Finset.range n,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j ((-2 : ℝ) • A + B)‖ ^ 2) ≤
      2 * (4 * a ^ 2 + b ^ 2) := by
  classical
  have hper : ∀ j : ℕ,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j ((-2 : ℝ) • A + B)‖ ^ 2 ≤
        2 * (4 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2 +
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ ^ 2) := by
    intro j
    rw [iteratedCovGrad_add, iteratedCovGrad_smul]
    have htri := norm_add_le ((-2 : ℝ) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j A)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j B)
    have htri' : ‖(-2 : ℝ) • DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j A +
        DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ ≤
        2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ +
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ := by
      simpa [norm_smul, Real.norm_eq_abs] using htri
    have hsquare := pow_le_pow_left₀ (norm_nonneg _) htri' 2
    nlinarith [hsquare,
      sq_nonneg (2 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ -
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j B‖)]
  calc
    _ ≤ ∑ j ∈ Finset.range n,
        2 * (4 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2 +
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ ^ 2) :=
      Finset.sum_le_sum fun j _ => hper j
    _ = 2 * (4 * (∑ j ∈ Finset.range n,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j A‖ ^ 2) +
        (∑ j ∈ Finset.range n,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j B‖ ^ 2)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * (4 * a ^ 2 + b ^ 2) := by gcongr

omit [BoundarylessManifold I M] in
theorem ccOperatorFieldComp_covariantJet_bound_of_h1_h2
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (p r c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g r c) (W : SmoothCcTensor g p r) (A B : ℝ),
        0 ≤ A → 0 ≤ B →
        (∑ j ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r c j Φ‖ ^ 2) ≤ A ^ 2 →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r j W‖ ^ 2) ≤ B ^ 2 →
        (∑ j ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p c j
            (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)‖ ^ 2) ≤
          (C * A * B) ^ 2 := by
  obtain ⟨C, hC, happ⟩ := exists_sobolev_norm_comp_le_of_h1_h2 (I := I) (M := M) hDim g p r c
  refine ⟨C, hC, ?_⟩
  intro Φ W A B hA hB hΦ hW
  have hnorm := happ Φ W A B hA hB hΦ hW
  have hsquare := pow_le_pow_left₀
    (norm_nonneg (⟨DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W⟩ :
      Tensor.Variational.SmoothCcTensorH1 g p c)) hnorm 2
  rw [h1_norm_sq_jet (I := I) (M := M) g p c
    (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)] at hsquare
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero, DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_succ]
  simpa only [Nat.add_zero] using hsquare

omit [BoundarylessManifold I M] in
theorem ccOperatorFieldComp_covariantJet_bound_of_h2_h1
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (p r c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g r c) (W : SmoothCcTensor g p r) (A B : ℝ),
        0 ≤ A → 0 ≤ B →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r c j Φ‖ ^ 2) ≤ A ^ 2 →
        (∑ j ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p r j W‖ ^ 2) ≤ B ^ 2 →
        (∑ j ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g p c j
            (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)‖ ^ 2) ≤
          (C * A * B) ^ 2 := by
  obtain ⟨C, hC, happ⟩ := exists_sobolev_norm_comp_le_of_h2_h1 (I := I) (M := M) hDim g p r c
  refine ⟨C, hC, ?_⟩
  intro Φ W A B hA hB hΦ hW
  have hnorm := happ Φ W A B hA hB hΦ hW
  have hsquare := pow_le_pow_left₀
    (norm_nonneg (⟨DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W⟩ :
      Tensor.Variational.SmoothCcTensorH1 g p c)) hnorm 2
  rw [h1_norm_sq_jet (I := I) (M := M) g p c
    (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g p r c Φ W)] at hsquare
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero, DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_succ]
  simpa only [Nat.add_zero] using hsquare

theorem convex_h3_jet (g₀ : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2) (R : ℝ), 0 ≤ R →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T‖ ≤ R →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T'‖ ≤ R →
        ∀ s : ℝ, s ∈ Set.Icc (0 : ℝ) 1 →
          (∑ j ∈ Finset.range 4,
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
              (convexPerturbation (I := I) g₀ T T' s)‖ ^ 2) ≤
            (C * R) ^ 2 := by
  classical
  obtain ⟨C, hC, hjet⟩ := TensorHilbert.CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) g₀ 2 3
  refine ⟨C, hC, ?_⟩
  intro T T' R hR hT hT' s hs
  have hs0 : (0 : ℝ) ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have h1ms : (0 : ℝ) ≤ 1 - s := by linarith
  have hpath :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ)
          (convexPerturbation (I := I) g₀ T T' s)‖ ≤ R := by
    rw [show convexPerturbation (I := I) g₀ T T' s =
        (1 - s) • T' + s • T from rfl,
      TensorHilbert.CovariantJet.ccTensorToHs_add, TensorHilbert.CovariantJet.ccTensorToHs_smul, TensorHilbert.CovariantJet.ccTensorToHs_smul]
    calc
      ‖(1 - s) • TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T' +
          s • TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T‖
          ≤ ‖(1 - s) • TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T'‖ +
            ‖s • TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T‖ :=
            norm_add_le _ _
      _ = (1 - s) * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T'‖ +
            s * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1ms, abs_of_nonneg hs0]
      _ ≤ (1 - s) * R + s * R :=
        add_le_add (mul_le_mul_of_nonneg_left hT' h1ms)
          (mul_le_mul_of_nonneg_left hT hs0)
      _ = R := by ring
  have hsum : (∑ j ∈ Finset.range 4,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
        (convexPerturbation (I := I) g₀ T T' s)‖) ≤ C * R := by
    exact (hjet (convexPerturbation (I := I) g₀ T T' s)).trans
      (mul_le_mul_of_nonneg_left hpath hC)
  exact (Finset.sum_sq_le_sq_sum_of_nonneg
    (fun j _ => norm_nonneg
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
        (convexPerturbation (I := I) g₀ T T' s)))).trans
    (pow_le_pow_left₀
      (Finset.sum_nonneg fun j _ => norm_nonneg
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
          (convexPerturbation (I := I) g₀ T T' s)))
      hsum 2)

def lowJetGrid (g : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g 0 2) (k : ℕ) (x : M) : ℝ :=
  ∑ n ∈ Finset.range (k + 1),
    ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
      ∏ m : Fin n,
        riemannianFiberNormSq (I := I) (M := M) g 0 (2 + e m) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 (e m) P).toSection x)

omit [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem grid_h1_le
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (P : SmoothCcTensor g 0 2)
    (K C : ℕ → ℝ)
    (hgrid : ∀ k : ℕ, k ≤ 3 →
      MeasureTheory.Integrable (lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ K k)
    (hC : ∀ i, 0 ≤ C i)
    (Φ : SmoothCcTensor g r s)
    (hΦ : ∀ (i : ℕ), i < 2 → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
        C i * ∑ k ∈ Finset.range (i + 3),
          lowJetGrid (I := I) (M := M) g P k x) :
    (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤
      ∑ i ∈ Finset.range 2,
        C i * ∑ k ∈ Finset.range (i + 3), K k := by
  classical
  apply Finset.sum_le_sum
  intro i hi
  have hi2 : i < 2 := Finset.mem_range.mp hi
  have hsumInt : MeasureTheory.Integrable
      (fun x => ∑ k ∈ Finset.range (i + 3),
        lowJetGrid (I := I) (M := M) g P k x)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    apply MeasureTheory.integrable_finsetSum
    intro k hk
    exact (hgrid k (by have := Finset.mem_range.mp hk; omega)).1
  have hscaled : MeasureTheory.Integrable
      (fun x => C i * ∑ k ∈ Finset.range (i + 3),
        lowJetGrid (I := I) (M := M) g P k x)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    hsumInt.const_mul (C i)
  have hnorm := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g r (s + i)
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ)
    (fun x => C i * ∑ k ∈ Finset.range (i + 3),
      lowJetGrid (I := I) (M := M) g P k x)
    hscaled (hΦ i hi2)
  refine hnorm.trans ?_
  rw [MeasureTheory.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hC i)
  rw [MeasureTheory.integral_finsetSum _
    (fun k hk => (hgrid k (by have := Finset.mem_range.mp hk; omega)).1)]
  exact Finset.sum_le_sum fun k hk =>
    (hgrid k (by have := Finset.mem_range.mp hk; omega)).2

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem h1_of_grid
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (C : ℕ → ℝ)
    (hC : ∀ i, 0 ≤ C i) :
    ∃ B : ℝ → ℝ,
      (∀ A : ℝ, 0 ≤ A → 0 ≤ B A) ∧
      ∀ (P : SmoothCcTensor g 0 2) (Φ : SmoothCcTensor g r s)
        (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 4,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∀ (i : ℕ), i < 2 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
            C i * ∑ k ∈ Finset.range (i + 3),
              lowJetGrid (I := I) (M := M) g P k x) →
        (∑ i ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤ (B A) ^ 2 := by
  classical
  obtain ⟨K, hK, hgrid⟩ := h3_grid_int (I := I) (M := M) hDim g
  let Q : ℝ → ℝ := fun A => ∑ i ∈ Finset.range 2,
    C i * ∑ k ∈ Finset.range (i + 3), K A k
  let B : ℝ → ℝ := fun A => Real.sqrt (Q A)
  have hQ : ∀ A : ℝ, 0 ≤ A → 0 ≤ Q A := by
    intro A hA
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hC i)
      (Finset.sum_nonneg fun k _ => hK A hA k)
  refine ⟨B, fun A _ => Real.sqrt_nonneg _, ?_⟩
  intro P Φ A hA hP hΦ
  have hgr : ∀ k : ℕ, k ≤ 3 →
      MeasureTheory.Integrable (lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ K A k := by
    intro k hk
    have hlow : lowJetGrid (I := I) (M := M) g P k =
        fun x => ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g 0 (2 + e m) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 (e m) P).toSection x) := by
      rfl
    rw [hlow]
    exact hgrid P A hA hP k hk
  have hle := grid_h1_le (I := I) (M := M) g P (K A) C
    hgr hC Φ hΦ
  change _ ≤ (B A) ^ 2
  rw [show (B A) ^ 2 = Q A by
    simp only [B, Real.sq_sqrt (hQ A hA)]]
  exact hle

omit [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem grid_h2_low
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (P : SmoothCcTensor g 0 2)
    (K C : ℕ → ℝ)
    (hgrid : ∀ k : ℕ, k ≤ 2 →
      MeasureTheory.Integrable (lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ K k)
    (hC : ∀ i, 0 ≤ C i)
    (Φ : SmoothCcTensor g r s)
    (hΦ : ∀ (i : ℕ), i < 3 → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
        C i * ∑ k ∈ Finset.range (i + 1),
          lowJetGrid (I := I) (M := M) g P k x) :
    (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤
      ∑ i ∈ Finset.range 3,
        C i * ∑ k ∈ Finset.range (i + 1), K k := by
  classical
  apply Finset.sum_le_sum
  intro i hi
  have hi3 : i < 3 := Finset.mem_range.mp hi
  have hsumInt : MeasureTheory.Integrable
      (fun x => ∑ k ∈ Finset.range (i + 1),
        lowJetGrid (I := I) (M := M) g P k x)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    apply MeasureTheory.integrable_finsetSum
    intro k hk
    exact (hgrid k (by have := Finset.mem_range.mp hk; omega)).1
  have hscaled : MeasureTheory.Integrable
      (fun x => C i * ∑ k ∈ Finset.range (i + 1),
        lowJetGrid (I := I) (M := M) g P k x)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    hsumInt.const_mul (C i)
  have hnorm := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g r (s + i)
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ)
    (fun x => C i * ∑ k ∈ Finset.range (i + 1),
      lowJetGrid (I := I) (M := M) g P k x)
    hscaled (hΦ i hi3)
  refine hnorm.trans ?_
  rw [MeasureTheory.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hC i)
  rw [MeasureTheory.integral_finsetSum _
    (fun k hk => (hgrid k (by have := Finset.mem_range.mp hk; omega)).1)]
  exact Finset.sum_le_sum fun k hk =>
    (hgrid k (by have := Finset.mem_range.mp hk; omega)).2

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem h2_of_grid_low
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (C : ℕ → ℝ)
    (hC : ∀ i, 0 ≤ C i) :
    ∃ B : ℝ → ℝ,
      (∀ A : ℝ, 0 ≤ A → 0 ≤ B A) ∧
      ∀ (P : SmoothCcTensor g 0 2) (Φ : SmoothCcTensor g r s)
        (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∀ (i : ℕ), i < 3 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
            C i * ∑ k ∈ Finset.range (i + 1),
              lowJetGrid (I := I) (M := M) g P k x) →
        (∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤ (B A) ^ 2 := by
  classical
  obtain ⟨K, hK, hgrid⟩ := h2_grid_int (I := I) (M := M) hDim g
  let Q : ℝ → ℝ := fun A => ∑ i ∈ Finset.range 3,
    C i * ∑ k ∈ Finset.range (i + 1), K A k
  let B : ℝ → ℝ := fun A => Real.sqrt (Q A)
  have hQ : ∀ A : ℝ, 0 ≤ A → 0 ≤ Q A := by
    intro A hA
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hC i)
      (Finset.sum_nonneg fun k _ => hK A hA k)
  refine ⟨B, fun A _ => Real.sqrt_nonneg _, ?_⟩
  intro P Φ A hA hP hΦ
  have hgr : ∀ k : ℕ, k ≤ 2 →
      MeasureTheory.Integrable (lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ K A k := by
    intro k hk
    have hlow : lowJetGrid (I := I) (M := M) g P k =
        fun x => ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g 0 (2 + e m) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 (e m) P).toSection x) := by
      rfl
    rw [hlow]
    exact hgrid P A hA hP k hk
  have hle := grid_h2_low (I := I) (M := M) g P (K A) C
    hgr hC Φ hΦ
  change _ ≤ (B A) ^ 2
  rw [show (B A) ^ 2 = Q A by
    simp only [B, Real.sq_sqrt (hQ A hA)]]
  exact hle

omit [NeZero (Module.finrank ℝ E)]
  [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem grid_h2_le
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (P : SmoothCcTensor g 0 2)
    (K C : ℕ → ℝ)
    (hgrid : ∀ k : ℕ, k ≤ 3 →
      MeasureTheory.Integrable (lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ K k)
    (hC : ∀ i, 0 ≤ C i)
    (Φ : SmoothCcTensor g r s)
    (hΦ : ∀ (i : ℕ), i < 3 → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
        C i * ∑ k ∈ Finset.range (i + 2),
          lowJetGrid (I := I) (M := M) g P k x) :
    (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤
      ∑ i ∈ Finset.range 3,
        C i * ∑ k ∈ Finset.range (i + 2), K k := by
  classical
  apply Finset.sum_le_sum
  intro i hi
  have hi3 : i < 3 := Finset.mem_range.mp hi
  have hsumInt : MeasureTheory.Integrable
      (fun x => ∑ k ∈ Finset.range (i + 2),
        lowJetGrid (I := I) (M := M) g P k x)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    apply MeasureTheory.integrable_finsetSum
    intro k hk
    exact (hgrid k (by have := Finset.mem_range.mp hk; omega)).1
  have hscaled : MeasureTheory.Integrable
      (fun x => C i * ∑ k ∈ Finset.range (i + 2),
        lowJetGrid (I := I) (M := M) g P k x)
      (riemannianVolumeMeasure (I := I) (M := M) g) :=
    hsumInt.const_mul (C i)
  have hnorm := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g r (s + i)
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ)
    (fun x => C i * ∑ k ∈ Finset.range (i + 2),
      lowJetGrid (I := I) (M := M) g P k x)
    hscaled (hΦ i hi3)
  refine hnorm.trans ?_
  rw [MeasureTheory.integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hC i)
  rw [MeasureTheory.integral_finsetSum _
    (fun k hk => (hgrid k (by have := Finset.mem_range.mp hk; omega)).1)]
  exact Finset.sum_le_sum fun k hk =>
    (hgrid k (by have := Finset.mem_range.mp hk; omega)).2

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem h2_of_grid
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (C : ℕ → ℝ)
    (hC : ∀ i, 0 ≤ C i) :
    ∃ B : ℝ → ℝ,
      (∀ A : ℝ, 0 ≤ A → 0 ≤ B A) ∧
      ∀ (P : SmoothCcTensor g 0 2) (Φ : SmoothCcTensor g r s)
        (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 4,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∀ (i : ℕ), i < 3 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
            C i * ∑ k ∈ Finset.range (i + 2),
              lowJetGrid (I := I) (M := M) g P k x) →
        (∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤ (B A) ^ 2 := by
  classical
  obtain ⟨K, hK, hgrid⟩ := h3_grid_int (I := I) (M := M) hDim g
  let Q : ℝ → ℝ := fun A => ∑ i ∈ Finset.range 3,
    C i * ∑ k ∈ Finset.range (i + 2), K A k
  let B : ℝ → ℝ := fun A => Real.sqrt (Q A)
  have hQ : ∀ A : ℝ, 0 ≤ A → 0 ≤ Q A := by
    intro A hA
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hC i)
      (Finset.sum_nonneg fun k _ => hK A hA k)
  refine ⟨B, fun A _ => Real.sqrt_nonneg _, ?_⟩
  intro P Φ A hA hP hΦ
  have hgr : ∀ k : ℕ, k ≤ 3 →
      MeasureTheory.Integrable (lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ K A k := by
    intro k hk
    have hlow : lowJetGrid (I := I) (M := M) g P k =
        fun x => ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g 0 (2 + e m) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 (e m) P).toSection x) := by
      rfl
    rw [hlow]
    exact hgrid P A hA hP k hk
  have hle := grid_h2_le (I := I) (M := M) g P (K A) C
    hgr hC Φ hΦ
  change _ ≤ (B A) ^ 2
  rw [show (B A) ^ 2 = Q A by
    simp only [B, Real.sq_sqrt (hQ A hA)]]
  exact hle

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem h2_grid_tame
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (C : ℕ → ℝ)
    (hC : ∀ i, 0 ≤ C i) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (P : SmoothCcTensor g 0 2) (Φ : SmoothCcTensor g r s)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 3 P‖ ≤ A →
        (∀ (i : ℕ), i < 3 → ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x) ≤
            C i * ∑ k ∈ Finset.range (i + 2),
              lowJetGrid (I := I) (M := M) g P k x) →
        (∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤
          (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨K0, hK0, hgrid0⟩ := h2_grid_int (I := I) (M := M) hDim g
  obtain ⟨K3, hK3, hgrid3⟩ := h3_top_grid_int (I := I) (M := M) hDim g
  let L : ℝ → ℕ → ℝ := fun R i =>
    ∑ k ∈ Finset.range (i + 2), if k = 3 then 0 else K0 R k
  let T : ℝ → ℕ → ℝ := fun R i =>
    ∑ k ∈ Finset.range (i + 2), if k = 3 then K3 R else 0
  let Q0 : ℝ → ℝ := fun R =>
    ∑ i ∈ Finset.range 3, C i * L R i
  let Q1 : ℝ → ℝ := fun R =>
    ∑ i ∈ Finset.range 3, C i * T R i
  let B0 : ℝ → ℝ := fun R => Real.sqrt (Q0 R)
  let B1 : ℝ → ℝ := fun R => Real.sqrt (Q1 R)
  have hL : ∀ R : ℝ, 0 ≤ R → ∀ i, 0 ≤ L R i := by
    intro R hR i
    exact Finset.sum_nonneg fun k _ => by
      by_cases hk : k = 3
      · simp only [hk, ite_eq_left]
        exact le_rfl
      · simp only [ite_eq_right hk]
        exact hK0 R hR k
  have hT : ∀ R : ℝ, 0 ≤ R → ∀ i, 0 ≤ T R i := by
    intro R hR i
    exact Finset.sum_nonneg fun k _ => by
      by_cases hk : k = 3
      · simp only [hk, ite_eq_left]
        exact hK3 R hR
      · simp only [ite_eq_right hk]
        exact le_rfl
  have hQ0 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q0 R := by
    intro R hR
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hC i) (hL R hR i)
  have hQ1 : ∀ R : ℝ, 0 ≤ R → 0 ≤ Q1 R := by
    intro R hR
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hC i) (hT R hR i)
  refine ⟨B0, B1, fun R _ => Real.sqrt_nonneg _,
    fun R _ => Real.sqrt_nonneg _, ?_⟩
  intro P Φ R A hR hA hP2 htop hΦ
  let Km : ℕ → ℝ := fun k => if k = 3 then K3 R * A ^ 2 else K0 R k
  have hKm : ∀ k, 0 ≤ Km k := by
    intro k
    by_cases hk : k = 3
    · simp only [Km, hk, ite_eq_left]
      exact mul_nonneg (hK3 R hR) (sq_nonneg A)
    · simp only [Km, ite_eq_right hk]
      exact hK0 R hR k
  have hgr : ∀ k : ℕ, k ≤ 3 →
      MeasureTheory.Integrable (lowJetGrid (I := I) (M := M) g P k)
        (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      (∫ x, lowJetGrid (I := I) (M := M) g P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) ≤ Km k := by
    intro k hk
    have hlow : lowJetGrid (I := I) (M := M) g P k =
        fun x => ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g 0 (2 + e m) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 (e m) P).toSection x) := by
      rfl
    rw [hlow]
    by_cases hk3 : k = 3
    · subst k
      simpa only [Km, ite_eq_left, Nat.reduceAdd] using
        hgrid3 P R A hR hA hP2 htop
    · have hk2 : k ≤ 2 := by omega
      simpa only [Km, ite_eq_right hk3] using
        hgrid0 P R hR hP2 k hk2
  have hle := grid_h2_le (I := I) (M := M) g P Km C
    hgr hC Φ hΦ
  have hsplit : ∀ i : ℕ,
      (∑ k ∈ Finset.range (i + 2), Km k) = L R i + T R i * A ^ 2 := by
    intro i
    simp only [L, T]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = 3
    · simp only [Km, hk, ite_eq_left]
      ring
    · simp only [Km, ite_eq_right hk]
      ring
  have hQeq :
      (∑ i ∈ Finset.range 3,
        C i * ∑ k ∈ Finset.range (i + 2), Km k) =
        Q0 R + Q1 R * A ^ 2 := by
    calc
      _ = ∑ i ∈ Finset.range 3,
          (C i * L R i + (C i * T R i) * A ^ 2) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hsplit i]
            ring
      _ = (∑ i ∈ Finset.range 3, C i * L R i) +
          ∑ i ∈ Finset.range 3, (C i * T R i) * A ^ 2 := by
            rw [Finset.sum_add_distrib]
      _ = Q0 R + Q1 R * A ^ 2 := by
            simp only [Q0, Q1, Finset.sum_mul]
  rw [hQeq] at hle
  calc
    _ ≤ Q0 R + Q1 R * A ^ 2 := hle
    _ = (B0 R) ^ 2 + (B1 R * A) ^ 2 := by
      simp only [B0, B1, mul_pow, Real.sq_sqrt (hQ0 R hR),
        Real.sq_sqrt (hQ1 R hR)]
    _ ≤ (B0 R + B1 R * A) ^ 2 := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg (Q0 R))
        (mul_nonneg (Real.sqrt_nonneg (Q1 R)) hA)]

omit [I.Boundaryless] in
theorem slotIter_l2
    (g : SmoothRiemannianMetric I M) (r s w i : ℕ)
    (Φ : SmoothCcTensor g r s) :
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (r + w) (s + w) i
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g r s w Φ)‖ ^ 2 ≤
      (Module.finrank ℝ E : ℝ) ^ w *
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2 := by
  let F : M → ℝ := fun x => (Module.finrank ℝ E : ℝ) ^ w *
    riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x)
  have hF : MeasureTheory.Integrable F
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    dsimp only [F]
    exact (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g r (s + i)
      (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ)).const_mul _
  have hsq := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g (r + w) ((s + w) + i)
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (r + w) (s + w) i
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g r s w Φ))
    F hF (fun x => lieCorrectionZero_riemannianFiberNormSq_iteratedCovGrad_slotExtendIter_le (I := I) (M := M) g r s w Φ i x)
  have hint : (∫ x,
      riemannianFiberNormSq (I := I) (M := M) g r (s + i) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ).toSection x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2 := by
    rw [SmoothCcTensor.norm_def,
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g r (s + i)]
  dsimp only [F] at hsq
  rw [MeasureTheory.integral_const_mul, hint] at hsq
  exact hsq

omit [I.Boundaryless] in
theorem slotIter_h2
    (g : SmoothRiemannianMetric I M) (r s w : ℕ)
    (Φ : SmoothCcTensor g r s) :
    (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (r + w) (s + w) i
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g r s w Φ)‖ ^ 2) ≤
      (Module.finrank ℝ E : ℝ) ^ w *
        ∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2 := by
  calc
    _ ≤ ∑ i ∈ Finset.range 3, (Module.finrank ℝ E : ℝ) ^ w *
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => slotIter_l2 (I := I) (M := M) g r s w i Φ
    _ = _ := by rw [Finset.mul_sum]

omit [I.Boundaryless] in
theorem slotIter_h1
    (g : SmoothRiemannianMetric I M) (r s w : ℕ)
    (Φ : SmoothCcTensor g r s) :
    (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (r + w) (s + w) i
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g r s w Φ)‖ ^ 2) ≤
      (Module.finrank ℝ E : ℝ) ^ w *
        ∑ i ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2 := by
  calc
    _ ≤ ∑ i ∈ Finset.range 2, (Module.finrank ℝ E : ℝ) ^ w *
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => slotIter_l2 (I := I) (M := M) g r s w i Φ
    _ = _ := by rw [Finset.mul_sum]

omit [I.Boundaryless] in
theorem slotIter_h2b
    (g : SmoothRiemannianMetric I M) (r s w : ℕ)
    (Φ : SmoothCcTensor g r s) (A : ℝ)
    (hΦ : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤ A ^ 2) :
    (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (r + w) (s + w) i
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g r s w Φ)‖ ^ 2) ≤
      (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ w) * A) ^ 2 := by
  have hf : 0 ≤ (Module.finrank ℝ E : ℝ) ^ w :=
    pow_nonneg (Nat.cast_nonneg _) _
  calc
    _ ≤ (Module.finrank ℝ E : ℝ) ^ w *
        ∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2 :=
      slotIter_h2 (I := I) (M := M) g r s w Φ
    _ ≤ (Module.finrank ℝ E : ℝ) ^ w * A ^ 2 :=
      mul_le_mul_of_nonneg_left hΦ hf
    _ = (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ w) * A) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hf]

omit [I.Boundaryless] in
theorem slotIter_h1b
    (g : SmoothRiemannianMetric I M) (r s w : ℕ)
    (Φ : SmoothCcTensor g r s) (A : ℝ)
    (hΦ : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2) ≤ A ^ 2) :
    (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g (r + w) (s + w) i
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g r s w Φ)‖ ^ 2) ≤
      (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ w) * A) ^ 2 := by
  have hf : 0 ≤ (Module.finrank ℝ E : ℝ) ^ w :=
    pow_nonneg (Nat.cast_nonneg _) _
  calc
    _ ≤ (Module.finrank ℝ E : ℝ) ^ w *
        ∑ i ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s i Φ‖ ^ 2 :=
      slotIter_h1 (I := I) (M := M) g r s w Φ
    _ ≤ (Module.finrank ℝ E : ℝ) ^ w * A ^ 2 :=
      mul_le_mul_of_nonneg_left hΦ hf
    _ = (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ w) * A) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hf]

theorem trace_h2
    (p : ℕ) (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ A : ℝ, 0 ≤ A → 0 ≤ B A) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (σ : Equiv.Perm (Fin (p + 2))) (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ (p + 2) p i
            (lieCorrectionZeroTr (I := I) (M := M) g₀ g₁ p σ)‖ ^ 2) ≤ (B A) ^ 2 := by
  classical
  obtain ⟨C, hC, hpt⟩ :=
    lieCorrectionZeroTr_pointwise_antidiagonalGrid_le (I := I) (M := M) p g₀ hδ₀
  obtain ⟨B, hB_nn, hB⟩ := h2_of_grid_low (I := I) (M := M)
    (r := p + 2) (s := p) hDim g₀ C hC
  refine ⟨B, hB_nn, ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound σ A hA hP
  refine hB P (lieCorrectionZeroTr (I := I) (M := M) g₀ g₁ p σ) A hA hP ?_
  intro i hi x
  simpa only [lowJetGrid, Combinatorics.compositionGrid] using
    hpt g₁ P htie hδ_le hδ_nonneg hbound σ i x

theorem trace2_h2
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ A : ℝ, 0 ≤ A → 0 ≤ B A) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (σ : Equiv.Perm (Fin 4)) (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
            (lieCorrectionZeroTr (I := I) (M := M) g₀ g₁ 2 σ)‖ ^ 2) ≤ (B A) ^ 2 := by
  simpa only [Nat.reduceAdd] using trace_h2 (I := I) (M := M) 2 hDim g₀ hδ₀

theorem connLow_h2
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ A : ℝ, 0 ≤ A → 0 ≤ B A) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 4,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2) ≤ (B A) ^ 2 := by
  classical
  obtain ⟨C, hC, hpt⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_tgrid
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨B, hB_nn, hB⟩ := h2_of_grid (I := I) (M := M)
    (r := 0) (s := 3) hDim g₀ C hC
  refine ⟨B, hB_nn, ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound A hA hP
  refine hB P (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) A hA hP ?_
  intro i hi x
  rw [metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g₀ g₁ i x]
  simpa only [lowJetGrid, Combinatorics.compositionGrid] using
    hpt g₁ P htie hδ_le hδ_nonneg hbound i x

theorem connLow_tame
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B0 B1 : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B0 R) ∧
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B1 R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        (∑ j ∈ Finset.range 4,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
            (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁)‖ ^ 2) ≤
          (B0 R + B1 R * A) ^ 2 := by
  classical
  obtain ⟨C, hC, hpt⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_tgrid
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨B0, B1, hB0, hB1, hB⟩ := h2_grid_tame (I := I) (M := M)
    (r := 0) (s := 3) hDim g₀ C hC
  refine ⟨B0, B1, hB0, hB1, ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 hP3
  have hsingle : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ^ 2 ≤ A ^ 2 := by
    have hmem : 3 ∈ Finset.range 4 := by norm_num
    exact (Finset.single_le_sum
      (f := fun j : ℕ => ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2)
      (fun j _ => sq_nonneg _) hmem).trans hP3
  have htop : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 3 P‖ ≤ A := by
    nlinarith [norm_nonneg (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 3 P)]
  refine hB P (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ g₁) R A hR hA hP2 htop ?_
  intro i hi x
  rw [metricLoweredConnectionDifferenceCoefficient_fiber_norm_sq_eq (I := I) (M := M) g₀ g₁ i x]
  simpa only [lowJetGrid, Combinatorics.compositionGrid] using
    hpt g₁ P htie hδ_le hδ_nonneg hbound i x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem kappaSelf_h1
    (g₀ g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w +
        ccTensorBilinSymm (I := I) g₀ P y v w)
    (R : ℝ)
    (hP : (∑ j ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2) :
    (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
        (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2) ≤ (4 * R) ^ 2 := by
  classical
  rw [lieCorrectionZeroKappa_self_eq_koszulCovecCc (I := I) (M := M) g₀ g₁ P htie]
  have hterm : ∀ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (finRotate 3).symm
          (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ P))‖ ^ 2 ≤
        10 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) P‖ ^ 2 := by
    intro i hi
    have hperm :
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (finRotate 3).symm
            (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ P))‖ ^ 2 =
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
            (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ P)‖ ^ 2 := by
      rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
        Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
        Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x =>
        Tensor.CovGrad.RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
          (I := I) (M := M) g₀ (finRotate 3).symm
          (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ P) i x)
    rw [hperm]
    exact koszul_l2_succ (I := I) (M := M) g₀ P i
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum hP ⊢
  nlinarith [sq_nonneg ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 P‖,
    sq_nonneg ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 P‖,
    sq_nonneg ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 P‖]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem kappaSelf_h2
    (g₀ g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w +
        ccTensorBilinSymm (I := I) g₀ P y v w)
    (A : ℝ)
    (hP : (∑ j ∈ Finset.range 4,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2) :
    (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
        (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2) ≤ (4 * A) ^ 2 := by
  classical
  rw [lieCorrectionZeroKappa_self_eq_koszulCovecCc (I := I) (M := M) g₀ g₁ P htie]
  have hterm : ∀ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (finRotate 3).symm
          (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ P))‖ ^ 2 ≤
        10 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (i + 1) P‖ ^ 2 := by
    intro i hi
    have hperm :
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (finRotate 3).symm
            (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ P))‖ ^ 2 =
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
            (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ P)‖ ^ 2 := by
      rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
        Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
        Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x =>
        Tensor.CovGrad.RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
          (I := I) (M := M) g₀ (finRotate 3).symm
          (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g₀ P) i x)
    rw [hperm]
    exact koszul_l2_succ (I := I) (M := M) g₀ P i
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum hP ⊢
  nlinarith [sq_nonneg ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 0 P‖,
    sq_nonneg ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 P‖,
    sq_nonneg ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 P‖,
    sq_nonneg ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 3 P‖]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem symm_grad3_sub
    (g : SmoothRiemannianMetric I M) (T U : SmoothCcTensor g 0 2) :
    ccTensor02SymmCovGrad3 (I := I) (M := M) g (T - U) =
      ccTensor02SymmCovGrad3 (I := I) (M := M) g T -
        ccTensor02SymmCovGrad3 (I := I) (M := M) g U := by
  rw [ccTensor02SymmCovGrad3_def, ccTensor02SymmCovGrad3_def, ccTensor02SymmCovGrad3_def,
    DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_sub,
    DifferentialGeometry.Analysis.Spectral.covGrad_sub]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem koszul_covec_sub
    (g : SmoothRiemannianMetric I M) (T U : SmoothCcTensor g 0 2) :
    DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g (T - U) =
      DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g T - DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g U := by
  unfold DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc
  rw [symm_grad3_sub g T U]
  rw [domDomCongrSection_sub, domDomCongrSection_sub,
    domDomCongrSection_sub]
  module

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem kappa_self_pair_h2
    (g gT gU : SmoothRiemannianMetric I M)
    (T U : SmoothCcTensor g 0 2)
    (hTtie : ∀ (x : M) (u v : TangentSpace I x),
      gT.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g T x u v)
    (hUtie : ∀ (x : M) (u v : TangentSpace I x),
      gU.inner x u v =
        g.inner x u v + ccTensorBilinSymm (I := I) g U x u v) :
    (∑ i ∈ Finset.range 3,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 3 i
          (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gT g -
            TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gU g)‖ ^ 2) ≤
      10 * (∑ j ∈ Finset.range 4,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j (T - U)‖ ^ 2) := by
  have hsub :
      TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gT g -
          TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g gU g =
        Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3).symm
          (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g (T - U)) := by
    rw [lieCorrectionZeroKappa_self_eq_koszulCovecCc (I := I) (M := M) g gT T hTtie,
      lieCorrectionZeroKappa_self_eq_koszulCovecCc (I := I) (M := M) g gU U hUtie,
      ← domDomCongrSection_sub, ← koszul_covec_sub g T U]
  rw [hsub]
  have hterm : ∀ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 3 i
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3).symm
          (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g (T - U)))‖ ^ 2 ≤
        10 * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 (i + 1) (T - U)‖ ^ 2 := by
    intro i _hi
    have hperm :
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 3 i
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (finRotate 3).symm
            (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g (T - U)))‖ ^ 2 =
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 3 i
            (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g (T - U))‖ ^ 2 := by
      rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
        Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
        Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
      exact MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall fun x =>
          Tensor.CovGrad.RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
            (I := I) (M := M) g (finRotate 3).symm
            (DifferentialGeometry.Geometry.Operator.Tensor.koszulCovecCc (I := I) g (T - U)) i x)
    rw [hperm]
    exact koszul_l2_succ (I := I) (M := M) g (T - U) i
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.reduceAdd] at hsum ⊢
  nlinarith [sq_nonneg ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 0 (T - U)‖,
    sq_nonneg ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 (T - U)‖,
    sq_nonneg ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 (T - U)‖,
    sq_nonneg ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 3 (T - U)‖]

theorem pbLow_h2
    (hDim : Module.finrank ℝ E = 3)
    (g₀ gB : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ A : ℝ, 0 ≤ A → 0 ≤ B A) ∧
      ∀ (P : SmoothCcTensor g₀ 0 2) (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
            (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₀ gB)‖ ^ 2) ≤ (B A) ^ 2 := by
  classical
  obtain ⟨C, hC, hprod⟩ := operator_field_composition_h2_h2_to_h2_bound
    (I := I) (M := M) hDim g₀ 1 1 2
  let SF : ℝ := ∑ j ∈ Finset.range 3,
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j
      (lieCorrectionZeroFixCd (I := I) (M := M) g₀ gB)‖ ^ 2
  have hSF : 0 ≤ SF := Finset.sum_nonneg fun j _ => sq_nonneg _
  let AF : ℝ := Real.sqrt SF
  have hAF : 0 ≤ AF := Real.sqrt_nonneg _
  have hAFsq : SF = AF ^ 2 := by
    simp only [AF, Real.sq_sqrt hSF]
  let B : ℝ → ℝ := fun A => C * AF * A
  refine ⟨B, fun A hA => mul_nonneg (mul_nonneg hC hAF) hA, ?_⟩
  intro P A hA hP
  let W : SmoothCcTensor g₀ 1 1 :=
    DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)
  have hWterm : ∀ j ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 j W‖ ^ 2 ≤
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
    intro j hj
    have hraise :
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 j W‖ ^ 2 =
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)‖ ^ 2 := by
      rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
        Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
        Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
        simpa only [W] using
          (riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq
            (I := I) (M := M) g₀ 0
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P) j x))
    rw [hraise]
    have hs := Geometry.Connection.norm_iteratedCovGrad_ccTensor02Symm_le
      (I := I) (M := M) g₀ P j
    nlinarith [norm_nonneg (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)),
      norm_nonneg (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P)]
  have hW : (∑ j ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 j W‖ ^ 2) ≤ A ^ 2 := by
    exact (Finset.sum_le_sum hWterm).trans hP
  have hout := hprod (lieCorrectionZeroFixCd (I := I) (M := M) g₀ gB) W AF A
    hAF hA (by simpa only [SF] using hAFsq.le) hW
  have heq : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
        (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₀ gB)‖ ^ 2) =
      ∑ i ∈ Finset.range 3,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i
          (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2
            (lieCorrectionZeroFixCd (I := I) (M := M) g₀ gB) W)‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simpa only [W] using
      lieCorrectionZero_normSq_iteratedCovGrad_pbLow_eq (I := I) (M := M) g₀ P g₀ gB
        (lieCorrectionZeroFixCd (I := I) (M := M) g₀ gB) (fun _ => rfl) i
  rw [heq]
  simpa only [B] using hout

theorem pbLow_h2_mul
    (hDim : Module.finrank ℝ E = 3)
    (g₀ gB : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (P : SmoothCcTensor g₀ 0 2) (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
            (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₀ gB)‖ ^ 2) ≤
          (C * A) ^ 2 := by
  classical
  obtain ⟨Ca, hCa, hprod⟩ := operator_field_composition_h2_h2_to_h2_bound
    (I := I) (M := M) hDim g₀ 1 1 2
  let SF : ℝ := ∑ j ∈ Finset.range 3,
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 j
      (lieCorrectionZeroFixCd (I := I) (M := M) g₀ gB)‖ ^ 2
  have hSF : 0 ≤ SF := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let AF : ℝ := Real.sqrt SF
  have hAF : 0 ≤ AF := Real.sqrt_nonneg _
  have hAFsq : SF = AF ^ 2 := by
    simp only [AF, Real.sq_sqrt hSF]
  let C : ℝ := Ca * AF
  refine ⟨C, mul_nonneg hCa hAF, ?_⟩
  intro P A hA hP
  let W : SmoothCcTensor g₀ 1 1 :=
    DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g₀ 0
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)
  have hWterm : ∀ j ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 j W‖ ^ 2 ≤
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2 := by
    intro j _hj
    have hraise :
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 j W‖ ^ 2 =
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)‖ ^ 2 := by
      rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
        Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
        Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
        simpa only [W] using
          (riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq
            (I := I) (M := M) g₀ 0
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P) j x))
    rw [hraise]
    have hs := Geometry.Connection.norm_iteratedCovGrad_ccTensor02Symm_le
      (I := I) (M := M) g₀ P j
    nlinarith [norm_nonneg (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j
      (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ P)),
      norm_nonneg (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P)]
  have hW : (∑ j ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 1 j W‖ ^ 2) ≤ A ^ 2 :=
    (Finset.sum_le_sum hWterm).trans hP
  have hout := hprod (lieCorrectionZeroFixCd (I := I) (M := M) g₀ gB) W AF A
    hAF hA (by simpa only [SF] using hAFsq.le) hW
  have heq : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
        (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₀ gB)‖ ^ 2) =
      ∑ i ∈ Finset.range 3,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 2 i
          (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 2
            (lieCorrectionZeroFixCd (I := I) (M := M) g₀ gB) W)‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _hi
    simpa only [W] using
      lieCorrectionZero_normSq_iteratedCovGrad_pbLow_eq (I := I) (M := M) g₀ P g₀ gB
        (lieCorrectionZeroFixCd (I := I) (M := M) g₀ gB) (fun _ => rfl) i
  rw [heq]
  simpa only [C] using hout

theorem kappaBackground_h1
    (hDim : Module.finrank ℝ E = 3)
    (g₀ gB : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → 0 ≤ B R) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        (R : ℝ), 0 ≤ R →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        (∑ i ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
            (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB)‖ ^ 2) ≤ (B R) ^ 2 := by
  classical
  obtain ⟨BP, hBP_nn, hBP⟩ := pbLow_h2 (I := I) (M := M) hDim g₀ gB
  let SF : ℝ := ∑ i ∈ Finset.range 2,
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
      (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gB)‖ ^ 2
  have hSF : 0 ≤ SF := Finset.sum_nonneg fun i _ => sq_nonneg _
  let Q : ℝ → ℝ := fun R => 3 * (16 * R ^ 2 + SF + (BP R) ^ 2)
  have hQ : ∀ R : ℝ, 0 ≤ Q R := by
    intro R
    exact mul_nonneg (by norm_num) (add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg R)) hSF)
      (sq_nonneg (BP R)))
  let B : ℝ → ℝ := fun R => Real.sqrt (Q R)
  refine ⟨B, fun R hR => Real.sqrt_nonneg _, ?_⟩
  intro g₁ P htie R hR hP
  have hself := kappaSelf_h1 (I := I) (M := M) g₀ g₁ P htie R hP
  have hpb3 := hBP P R hR hP
  have hpb : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
        (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₀ gB)‖ ^ 2) ≤ (BP R) ^ 2 := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (by omega))
      (fun i _ _ => sq_nonneg _)).trans hpb3
  have hterm : ∀ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
        (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB)‖ ^ 2 ≤
        3 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
              (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2 +
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
              (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gB)‖ ^ 2 +
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
              (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₀ gB)‖ ^ 2) := by
    intro i hi
    rw [lieCorrectionZeroKappa_eq_self_sub_connectionDifferenceLowered_add_pbLow
      (I := I) (M := M) g₀ g₁ gB P htie,
      iteratedCovGrad_add, iteratedCovGrad_sub]
    let X := DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
      (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀)
    let Y := DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
      (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gB)
    let Z := DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
      (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₀ gB)
    have htri : ‖X - Y + Z‖ ≤ ‖X‖ + ‖Y‖ + ‖Z‖ :=
      (norm_add_le (X - Y) Z).trans (add_le_add (norm_sub_le X Y) le_rfl)
    nlinarith [norm_nonneg X, norm_nonneg Y, norm_nonneg Z,
      norm_nonneg (X - Y + Z), sq_nonneg (‖X‖ - ‖Y‖),
      sq_nonneg (‖X‖ - ‖Z‖), sq_nonneg (‖Y‖ - ‖Z‖)]
  have hsum := Finset.sum_le_sum hterm
  have hfactor :
      (∑ i ∈ Finset.range 2,
        3 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
              (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2 +
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
              (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gB)‖ ^ 2 +
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
              (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₀ gB)‖ ^ 2)) =
        3 * ((∑ i ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
            (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2) + SF +
          (∑ i ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
            (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₀ gB)‖ ^ 2)) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, SF]
  rw [hfactor] at hsum
  have hagg : 3 * ((∑ i ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
            (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2) + SF +
        (∑ i ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
            (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₀ gB)‖ ^ 2)) ≤ Q R := by
    dsimp only [Q]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    nlinarith
  refine hsum.trans (hagg.trans ?_)
  change Q R ≤ (B R) ^ 2
  rw [show (B R) ^ 2 = Q R by simp only [B, Real.sq_sqrt (hQ R)]]

theorem kappaBackground_tame
    (hDim : Module.finrank ℝ E = 3)
    (g₀ gB : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → ∀ A : ℝ, 0 ≤ A → 0 ≤ B R A) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        (∑ j ∈ Finset.range 4,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
            (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB)‖ ^ 2) ≤ (B R A) ^ 2 := by
  classical
  obtain ⟨BP, hBP_nn, hBP⟩ := pbLow_h2 (I := I) (M := M) hDim g₀ gB
  let SF : ℝ := ∑ i ∈ Finset.range 3,
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
      (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gB)‖ ^ 2
  have hSF : 0 ≤ SF := Finset.sum_nonneg fun i _ => sq_nonneg _
  let Q : ℝ → ℝ → ℝ := fun R A => 3 * (16 * A ^ 2 + SF + (BP R) ^ 2)
  have hQ : ∀ R A : ℝ, 0 ≤ Q R A := by
    intro R A
    exact mul_nonneg (by norm_num) (add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg A)) hSF)
      (sq_nonneg (BP R)))
  let B : ℝ → ℝ → ℝ := fun R A => Real.sqrt (Q R A)
  refine ⟨B, fun R hR A hA => Real.sqrt_nonneg _, ?_⟩
  intro g₁ P htie R A hR hA hP2 hP3
  have hself := kappaSelf_h2 (I := I) (M := M) g₀ g₁ P htie A hP3
  have hpb := hBP P R hR hP2
  have hterm : ∀ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
        (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB)‖ ^ 2 ≤
        3 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
              (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2 +
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
              (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gB)‖ ^ 2 +
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
              (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₀ gB)‖ ^ 2) := by
    intro i hi
    rw [lieCorrectionZeroKappa_eq_self_sub_connectionDifferenceLowered_add_pbLow
      (I := I) (M := M) g₀ g₁ gB P htie,
      iteratedCovGrad_add, iteratedCovGrad_sub]
    let X := DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
      (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀)
    let Y := DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
      (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gB)
    let Z := DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
      (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₀ gB)
    have htri : ‖X - Y + Z‖ ≤ ‖X‖ + ‖Y‖ + ‖Z‖ :=
      (norm_add_le (X - Y) Z).trans (add_le_add (norm_sub_le X Y) le_rfl)
    nlinarith [norm_nonneg X, norm_nonneg Y, norm_nonneg Z,
      norm_nonneg (X - Y + Z), sq_nonneg (‖X‖ - ‖Y‖),
      sq_nonneg (‖X‖ - ‖Z‖), sq_nonneg (‖Y‖ - ‖Z‖)]
  have hsum := Finset.sum_le_sum hterm
  have hfactor :
      (∑ i ∈ Finset.range 3,
        3 * (‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
              (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2 +
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
              (metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gB)‖ ^ 2 +
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
              (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₀ gB)‖ ^ 2)) =
        3 * ((∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
            (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2) + SF +
          (∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
            (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₀ gB)‖ ^ 2)) := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, SF]
  rw [hfactor] at hsum
  have hagg : 3 * ((∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
            (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2) + SF +
        (∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
            (lieCorrectionZeroPbLow (I := I) (M := M) g₀ P g₀ gB)‖ ^ 2)) ≤ Q R A := by
    dsimp only [Q]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    nlinarith
  refine hsum.trans (hagg.trans ?_)
  change Q R A ≤ (B R A) ^ 2
  rw [show (B R A) ^ 2 = Q R A by simp only [B, Real.sq_sqrt (hQ R A)]]

theorem kappaBackground_h2
    (hDim : Module.finrank ℝ E = 3)
    (g₀ gB : SmoothRiemannianMetric I M) :
    ∃ B : ℝ → ℝ,
      (∀ A : ℝ, 0 ≤ A → 0 ≤ B A) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 4,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i
            (TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB)‖ ^ 2) ≤ (B A) ^ 2 := by
  obtain ⟨Bt, hBt_nn, hBt⟩ := kappaBackground_tame (I := I) (M := M) hDim g₀ gB
  let B : ℝ → ℝ := fun A => Bt A A
  refine ⟨B, fun A hA => hBt_nn A hA A hA, ?_⟩
  intro g₁ P htie A hA hP
  have hP2 : (∑ j ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (by omega))
      (fun j _ _ => sq_nonneg _)).trans hP
  simpa only [B] using hBt g₁ P htie A A hA hA hP2 hP

theorem linearizedRicciConnectionDifferenceOrder0CoeffField_h1_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ A : ℝ, 0 ≤ A → 0 ≤ B A) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 4,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField
              (I := I) (M := M) g₀ g₁)‖ ^ 2) ≤ (B A) ^ 2 := by
  classical
  obtain ⟨C, hC, hpt⟩ :=
    CovariantJetDecomposition.CorrectionFields.riemannianFiberNormSq_iteratedCovGrad_linearizedRicciConnectionDifferenceOrder0Coeff_diagGrid_le
      (I := I) (M := M) g₀ hδ₀
  obtain ⟨K, hK, hgrid⟩ := h3_grid_int (I := I) (M := M) hDim g₀
  let Q : ℝ → ℝ := fun A => ∑ i ∈ Finset.range 2,
    C i * ∑ k ∈ Finset.range (i + 3), K A k
  let B : ℝ → ℝ := fun A => Real.sqrt (Q A)
  have hQ : ∀ A : ℝ, 0 ≤ A → 0 ≤ Q A := by
    intro A hA
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hC i)
      (Finset.sum_nonneg fun k _ => hK A hA k)
  refine ⟨B, fun A hA => Real.sqrt_nonneg _, ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound A hA hP
  have hgr : ∀ k : ℕ, k ≤ 3 →
      MeasureTheory.Integrable (lowJetGrid (I := I) (M := M) g₀ P k)
        (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
      (∫ x, lowJetGrid (I := I) (M := M) g₀ P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤ K A k := by
    intro k hk
    have hlow : lowJetGrid (I := I) (M := M) g₀ P k =
        fun x => ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x) := by
      rfl
    rw [hlow]
    exact hgrid P A hA hP k hk
  have hle := grid_h1_le (I := I) (M := M) g₀ P (K A) C
    hgr hC
    (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁)
    (fun i _ x => hpt g₁ P htie hδ_le hδ_nonneg hbound i x)
  change _ ≤ (B A) ^ 2
  rw [show (B A) ^ 2 = Q A by
    simp only [B, Real.sq_sqrt (hQ A hA)]]
  exact hle

theorem exists_deTurckLieConnectionDifferenceDerivativeCoefficient_covariantJetNormSq_one_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ A : ℝ, 0 ≤ A → 0 ≤ B A) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 4,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2) ≤
          (B A) ^ 2 := by
  classical
  obtain ⟨C, hC, hpt⟩ :=
    deTurckLieConnectionDifferenceDerivCoeffField_covariant_pointwise_bound
      (I := I) (M := M) g₀ g_bg hδ₀
  obtain ⟨K, hK, hgrid⟩ := h3_grid_int (I := I) (M := M) hDim g₀
  let Q : ℝ → ℝ := fun A => ∑ i ∈ Finset.range 2,
    C i * ∑ k ∈ Finset.range (i + 3), K A k
  let B : ℝ → ℝ := fun A => Real.sqrt (Q A)
  have hQ : ∀ A : ℝ, 0 ≤ A → 0 ≤ Q A := by
    intro A hA
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hC i)
      (Finset.sum_nonneg fun k _ => hK A hA k)
  refine ⟨B, fun A hA => Real.sqrt_nonneg _, ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound A hA hP
  have hgr : ∀ k : ℕ, k ≤ 3 →
      MeasureTheory.Integrable (lowJetGrid (I := I) (M := M) g₀ P k)
        (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
      (∫ x, lowJetGrid (I := I) (M := M) g₀ P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤ K A k := by
    intro k hk
    have hlow : lowJetGrid (I := I) (M := M) g₀ P k =
        fun x => ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x) := by
      rfl
    rw [hlow]
    exact hgrid P A hA hP k hk
  have hle := grid_h1_le (I := I) (M := M) g₀ P (K A) C
    hgr hC
    (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg)
    (fun i _ x => hpt g₁ P htie hδ_le hδ_nonneg hbound i x)
  change _ ≤ (B A) ^ 2
  rw [show (B A) ^ 2 = Q A by
    simp only [B, Real.sq_sqrt (hQ A hA)]]
  exact hle

theorem exists_deTurckLieCovariantDerivativeInsertion_backgroundDifference_covariantJetNormSq_one_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ A : ℝ, 0 ≤ A → 0 ≤ B A) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 4,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg -
              deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2) ≤
          (B A) ^ 2 := by
  classical
  obtain ⟨C, hC, hpt⟩ :=
    PalatiniDecomposition.palatiniEndoTermDiff_pointwise_gridWindow (I := I) (M := M) g₀ g_bg hδ₀
  obtain ⟨K, hK, hgrid⟩ := h3_grid_int (I := I) (M := M) hDim g₀
  let Q : ℝ → ℝ := fun A => ∑ i ∈ Finset.range 2,
    C i * ∑ k ∈ Finset.range (i + 3), K A k
  let B : ℝ → ℝ := fun A => Real.sqrt (Q A)
  have hQ : ∀ A : ℝ, 0 ≤ A → 0 ≤ Q A := by
    intro A hA
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hC i)
      (Finset.sum_nonneg fun k _ => hK A hA k)
  refine ⟨B, fun A _ => Real.sqrt_nonneg _, ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound A hA hP
  have hgr : ∀ k : ℕ, k ≤ 3 →
      MeasureTheory.Integrable (lowJetGrid (I := I) (M := M) g₀ P k)
        (riemannianVolumeMeasure (I := I) (M := M) g₀) ∧
      (∫ x, lowJetGrid (I := I) (M := M) g₀ P k x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g₀)) ≤ K A k := by
    intro k hk
    have hlow : lowJetGrid (I := I) (M := M) g₀ P k =
        fun x => ∑ n ∈ Finset.range (k + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n k,
            ∏ m : Fin n,
              riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + e m) x
                ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 (e m) P).toSection x) := by
      rfl
    rw [hlow]
    exact hgrid P A hA hP k hk
  have hpt' : ∀ (i : ℕ) (x : M),
      riemannianFiberNormSq (I := I) (M := M) g₀ 2 (2 + i) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg -
              deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g₀)).toSection x) ≤
        C i * ∑ k ∈ Finset.range (i + 3),
          lowJetGrid (I := I) (M := M) g₀ P k x := by
    intro i x
    let b : ℕ → ℝ := fun l' =>
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l') x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 l' P).toSection x)
    have hb : ∀ l', 0 ≤ b l' := fun l' =>
      riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l') x _
    have hwin := Sobolev.antidiagonalTupleGridWindow_mono b hb
      (show i + 2 ≤ i + 3 by omega)
    have hwin' :
        Sobolev.antidiagonalTupleGridWindow b (i + 2) ≤
          ∑ k ∈ Finset.range (i + 3),
            lowJetGrid (I := I) (M := M) g₀ P k x := by
      simpa only [b, Sobolev.antidiagonalTupleGridWindow,
        Combinatorics.compositionGrid, lowJetGrid] using hwin
    exact (hpt g₁ P htie hδ_le hδ_nonneg hbound i x).trans
      (mul_le_mul_of_nonneg_left hwin' (hC i))
  have hle := grid_h1_le (I := I) (M := M) g₀ P (K A) C
    hgr hC
    (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg -
      deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g₀)
    (fun i _ x => hpt' i x)
  change _ ≤ (B A) ^ 2
  rw [show (B A) ^ 2 = Q A by
    simp only [B, Real.sq_sqrt (hQ A hA)]]
  exact hle

theorem lieCorrectionZeroRiemann_h1_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ,
      (∀ A : ℝ, 0 ≤ A → 0 ≤ B A) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (A : ℝ), 0 ≤ A →
        (∑ j ∈ Finset.range 4,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (lieCorrectionZeroRiemann (I := I) (M := M) g₀ g₁)‖ ^ 2) ≤ (B A) ^ 2 := by
  classical
  obtain ⟨Bt, hBt, htrace⟩ :=
    trace2_h2 (I := I) (M := M) hDim g₀ hδ₀
  obtain ⟨Cp, hCp, happ⟩ :=
    operator_field_composition_h2_h2_to_h2_bound (I := I) (M := M) hDim g₀ 2 4 2
  let Fr : ℝ := ∑ j ∈ Finset.range 3,
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 4 j
      (lieCorrectionZeroRiemRestField (I := I) (M := M) g₀)‖ ^ 2
  let Br : ℝ := Real.sqrt Fr
  let B : ℝ → ℝ := fun A => Cp * Bt A * Br
  have hFr : 0 ≤ Fr := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hBr : 0 ≤ Br := Real.sqrt_nonneg _
  have hRf : (∑ j ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 4 j
        (lieCorrectionZeroRiemRestField (I := I) (M := M) g₀)‖ ^ 2) ≤ Br ^ 2 := by
    rw [show Br ^ 2 = Fr by simp only [Br, Real.sq_sqrt hFr]]
  refine ⟨B, fun A hA => by
    dsimp only [B]
    exact mul_nonneg (mul_nonneg hCp (hBt A hA)) hBr, ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound A hA hP
  have hP3 : (∑ j ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (by omega))
      (fun i _ _ => sq_nonneg _)).trans hP
  have hTr : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i
        (lieCorrectionZeroTr (I := I) (M := M) g₀ g₁ 2 TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks)‖ ^ 2) ≤
      (Bt A) ^ 2 :=
    htrace g₁ P htie hδ_le hδ_nonneg hbound
      TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks A hA hP3
  have hApp := happ
    (lieCorrectionZeroTr (I := I) (M := M) g₀ g₁ 2 TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks)
    (lieCorrectionZeroRiemRestField (I := I) (M := M) g₀)
    (Bt A) Br (hBt A hA) hBr hTr hRf
  have hAppJet : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
          (lieCorrectionZeroTr (I := I) (M := M) g₀ g₁ 2 TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks)
          (lieCorrectionZeroRiemRestField (I := I) (M := M) g₀))‖ ^ 2) ≤
      (B A) ^ 2 := by
    calc
      _ ≤ ∑ i ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2
              (lieCorrectionZeroTr (I := I) (M := M) g₀ g₁ 2 TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks)
              (lieCorrectionZeroRiemRestField (I := I) (M := M) g₀))‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr (by omega))
          (fun i _ _ => sq_nonneg _)
      _ ≤ (Cp * Bt A * Br) ^ 2 := hApp
      _ = (B A) ^ 2 := by rfl
  rw [lieCorrectionZeroRiemann_eq_field (I := I) (M := M) g₀ g₁]
  simpa only [lieCorrectionZeroRiemannField, iteratedCovGrad_smul, norm_smul,
    Real.norm_eq_abs, abs_neg, abs_one, one_mul] using hAppJet

theorem lieCorrectionZeroVectorBundleField_h1_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → ∀ A : ℝ, 0 ≤ A → 0 ≤ B R A) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        (∑ j ∈ Finset.range 4,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (lieCorrectionZeroVectorBundleField (I := I) (M := M) g₀ g₁)‖ ^ 2) ≤ (B R A) ^ 2 := by
  classical
  obtain ⟨Bt1, hBt1, htr1⟩ := trace_h2 (I := I) (M := M) 1 hDim g₀ hδ₀
  obtain ⟨Bt2, hBt2, htr2⟩ := trace_h2 (I := I) (M := M) 2 hDim g₀ hδ₀
  obtain ⟨Cv, hCv, hvprod⟩ := operator_field_composition_h2_h2_to_h2_bound
    (I := I) (M := M) hDim g₀ 0 3 1
  obtain ⟨Ci, hCi, hiprod⟩ := operator_field_composition_h2_h2_to_h2_bound
    (I := I) (M := M) hDim g₀ 2 3 1
  obtain ⟨Cn, hCn, hnprod⟩ := ccOperatorFieldComp_covariantJet_bound_of_h1_h2
    (I := I) (M := M) hDim g₀ 2 1 4
  obtain ⟨Co, hCo, hoprod⟩ := ccOperatorFieldComp_covariantJet_bound_of_h2_h1
    (I := I) (M := M) hDim g₀ 2 4 2
  let sf : ℕ → ℝ := fun w => Real.sqrt ((Module.finrank ℝ E : ℝ) ^ w)
  let Vb : ℝ → ℝ → ℝ := fun R A => Cv * Bt1 R * (4 * A)
  let Ib : ℝ → ℝ → ℝ := fun R A => Ci * Bt1 R * (sf 2 * Vb R A)
  let Nb : ℝ → ℝ → ℝ := fun R A => Cn * (sf 1 * (4 * R)) * Ib R A
  let Ob : ℝ → ℝ → ℝ := fun R A => Co * Bt2 R * Nb R A
  let B : ℝ → ℝ → ℝ := fun R A => 2 * Ob R A
  have hsf : ∀ w : ℕ, 0 ≤ sf w := fun w => Real.sqrt_nonneg _
  have hVb : ∀ R : ℝ, 0 ≤ R → ∀ A : ℝ, 0 ≤ A → 0 ≤ Vb R A := by
    intro R hR A hA
    exact mul_nonneg (mul_nonneg hCv (hBt1 R hR))
      (mul_nonneg (by norm_num) hA)
  have hIb : ∀ R : ℝ, 0 ≤ R → ∀ A : ℝ, 0 ≤ A → 0 ≤ Ib R A := by
    intro R hR A hA
    exact mul_nonneg (mul_nonneg hCi (hBt1 R hR))
      (mul_nonneg (hsf 2) (hVb R hR A hA))
  have hNb : ∀ R : ℝ, 0 ≤ R → ∀ A : ℝ, 0 ≤ A → 0 ≤ Nb R A := by
    intro R hR A hA
    exact mul_nonneg (mul_nonneg hCn
      (mul_nonneg (hsf 1) (mul_nonneg (by norm_num) hR)))
      (hIb R hR A hA)
  have hOb : ∀ R : ℝ, 0 ≤ R → ∀ A : ℝ, 0 ≤ A → 0 ≤ Ob R A := by
    intro R hR A hA
    exact mul_nonneg (mul_nonneg hCo (hBt2 R hR)) (hNb R hR A hA)
  refine ⟨B, fun R hR A hA => mul_nonneg (by norm_num) (hOb R hR A hA), ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 hP3
  let T1 : SmoothCcTensor g₀ 3 1 :=
    lieCorrectionZeroTr (I := I) (M := M) g₀ g₁ 1 (Equiv.refl _)
  let T1i : SmoothCcTensor g₀ 3 1 :=
    lieCorrectionZeroTr (I := I) (M := M) g₀ g₁ 1 lieCorrectionZeroIVPerm
  let T2 : SmoothCcTensor g₀ 4 2 :=
    lieCorrectionZeroTr (I := I) (M := M) g₀ g₁ 2 Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation
  let K : SmoothCcTensor g₀ 0 3 :=
    TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀
  let Vf : SmoothCcTensor g₀ 0 1 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 1 T1 K
  let Vs : SmoothCcTensor g₀ 2 3 :=
    Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 1 2 Vf
  let Iv : SmoothCcTensor g₀ 2 1 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 1 T1i Vs
  let Ks : SmoothCcTensor g₀ 1 4 :=
    Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 1 K
  let Inn : SmoothCcTensor g₀ 2 4 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 1 4 Ks Iv
  let Out : SmoothCcTensor g₀ 2 2 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2 T2 Inn
  have hT1 : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i T1‖ ^ 2) ≤ (Bt1 R) ^ 2 := by
    simpa only [T1] using htr1 g₁ P htie hδ_le hδ_nonneg hbound
      (Equiv.refl _) R hR hP2
  have hT1i : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 1 i T1i‖ ^ 2) ≤ (Bt1 R) ^ 2 := by
    simpa only [T1i] using htr1 g₁ P htie hδ_le hδ_nonneg hbound
      lieCorrectionZeroIVPerm R hR hP2
  have hT2 : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i T2‖ ^ 2) ≤ (Bt2 R) ^ 2 := by
    simpa only [T2] using htr2 g₁ P htie hδ_le hδ_nonneg hbound
      Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation R hR hP2
  have hK2 : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i K‖ ^ 2) ≤ (4 * A) ^ 2 := by
    simpa only [K] using kappaSelf_h2
      (I := I) (M := M) g₀ g₁ P htie A hP3
  have hK1 : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i K‖ ^ 2) ≤ (4 * R) ^ 2 := by
    simpa only [K] using kappaSelf_h1
      (I := I) (M := M) g₀ g₁ P htie R hP2
  have hVf : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 1 i Vf‖ ^ 2) ≤ (Vb R A) ^ 2 := by
    simpa only [Vf, Vb] using hvprod T1 K (Bt1 R) (4 * A)
      (hBt1 R hR) (mul_nonneg (by norm_num) hA) hT1 hK2
  have hVs : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 3 i Vs‖ ^ 2) ≤
        (sf 2 * Vb R A) ^ 2 := by
    simpa only [Vs, sf] using slotIter_h2b
      (I := I) (M := M) g₀ 0 1 2 Vf (Vb R A) hVf
  have hIv : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 1 i Iv‖ ^ 2) ≤ (Ib R A) ^ 2 := by
    simpa only [Iv, Ib] using hiprod T1i Vs (Bt1 R) (sf 2 * Vb R A)
      (hBt1 R hR) (mul_nonneg (hsf 2) (hVb R hR A hA)) hT1i hVs
  have hKs : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 1 4 i Ks‖ ^ 2) ≤
        (sf 1 * (4 * R)) ^ 2 := by
    simpa only [Ks, sf] using slotIter_h1b
      (I := I) (M := M) g₀ 0 3 1 K (4 * R) hK1
  have hInn : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 4 i Inn‖ ^ 2) ≤ (Nb R A) ^ 2 := by
    simpa only [Inn, Nb] using hnprod Ks Iv (sf 1 * (4 * R)) (Ib R A)
      (mul_nonneg (hsf 1) (mul_nonneg (by norm_num) hR))
      (hIb R hR A hA) hKs hIv
  have hOut : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i Out‖ ^ 2) ≤ (Ob R A) ^ 2 := by
    simpa only [Out, Ob] using hoprod T2 Inn (Bt2 R) (Nb R A)
      (hBt2 R hR) (hNb R hR A hA) hT2 hInn
  have hVf_field : Vf =
      lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ g₀ := by
    dsimp only [Vf, T1, K]
    rfl
  have hVs_field : Vs =
      Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 1 2
        (lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ g₀) := by
    dsimp only [Vs]
    rw [hVf_field]
  have hT1i_field : T1i =
      DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 1
        (cometricDoubleTraceSmoothCcTensor (I := I) (M := M) g₀ g₁ 1)
        lieCorrectionZeroIVPerm := by
    rfl
  have hIv_field : Iv =
      lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ g₀ := by
    dsimp only [Iv, lieCorrectionZeroIVField]
    rw [hT1i_field, hVs_field]
  have hInn_field : Inn =
      DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 1 4 Ks
        (lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ g₀) := by
    dsimp only [Inn]
    rw [hIv_field]
  have hOut_field : Out =
      DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2 T2
        (DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 1 4 Ks
          (lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ g₀)) := by
    dsimp only [Out]
    rw [hInn_field]
  have hfield :
      lieCorrectionZeroVectorBundleField (I := I) (M := M) g₀ g₁ =
        (2 : ℝ) • Out := by
    rw [hOut_field]
    dsimp only [T2, Ks, lieCorrectionZeroVectorBundleField]
  have htwo := sum_iteratedCovGrad_norm_sq_two_smul (I := I) (M := M) g₀ 2 2 2 Out
  rw [hfield, htwo]
  change 4 * (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i Out‖ ^ 2) ≤ (B R A) ^ 2
  calc
    _ ≤ 4 * (Ob R A) ^ 2 := mul_le_mul_of_nonneg_left hOut (by norm_num)
    _ = (B R A) ^ 2 := by dsimp only [B]; ring

theorem lieCorrectionZeroMixedConnectionField_h1_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ gB : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → ∀ A : ℝ, 0 ≤ A → 0 ≤ B R A) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        (∑ j ∈ Finset.range 4,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (lieCorrectionZeroMixedConnectionField (I := I) (M := M) g₀ g₁ gB)‖ ^ 2) ≤
          (B R A) ^ 2 := by
  classical
  have hscale : ∀ x : ℝ,
      4 * (2 * (x ^ 2 + x ^ 2)) = (4 * x) ^ 2 := by
    intro x
    ring
  obtain ⟨Bt2, hBt2, htr2⟩ := trace_h2 (I := I) (M := M) 2 hDim g₀ hδ₀
  obtain ⟨Bt3, hBt3, htr3⟩ := trace_h2 (I := I) (M := M) 3 hDim g₀ hδ₀
  obtain ⟨Bt4, hBt4, htr4⟩ := trace_h2 (I := I) (M := M) 4 hDim g₀ hδ₀
  obtain ⟨BK, hBK, hkbg⟩ := kappaBackground_h1 (I := I) (M := M) hDim g₀ gB
  obtain ⟨Cq, hCq, hqprod⟩ := operator_field_composition_h2_h2_to_h2_bound
    (I := I) (M := M) hDim g₀ 2 5 3
  obtain ⟨Cn, hCn, hnprod⟩ := ccOperatorFieldComp_covariantJet_bound_of_h1_h2
    (I := I) (M := M) hDim g₀ 2 3 6
  obtain ⟨Cm, hCm, hmprod⟩ := ccOperatorFieldComp_covariantJet_bound_of_h2_h1
    (I := I) (M := M) hDim g₀ 2 6 4
  obtain ⟨Co, hCo, hoprod⟩ := ccOperatorFieldComp_covariantJet_bound_of_h2_h1
    (I := I) (M := M) hDim g₀ 2 4 2
  let sf : ℕ → ℝ := fun w => Real.sqrt ((Module.finrank ℝ E : ℝ) ^ w)
  let Qb : ℝ → ℝ → ℝ := fun R A => Cq * Bt3 R * (sf 2 * (4 * A))
  let Nb : ℝ → ℝ → ℝ := fun R A => Cn * (sf 3 * BK R) * Qb R A
  let Mb : ℝ → ℝ → ℝ := fun R A => Cm * Bt4 R * Nb R A
  let Ob : ℝ → ℝ → ℝ := fun R A => Co * Bt2 R * Mb R A
  let B : ℝ → ℝ → ℝ := fun R A => 4 * Ob R A
  have hsf : ∀ w : ℕ, 0 ≤ sf w := fun w => Real.sqrt_nonneg _
  have hQb : ∀ R : ℝ, 0 ≤ R → ∀ A : ℝ, 0 ≤ A → 0 ≤ Qb R A := by
    intro R hR A hA
    exact mul_nonneg (mul_nonneg hCq (hBt3 R hR))
      (mul_nonneg (hsf 2) (mul_nonneg (by norm_num) hA))
  have hNb : ∀ R : ℝ, 0 ≤ R → ∀ A : ℝ, 0 ≤ A → 0 ≤ Nb R A := by
    intro R hR A hA
    exact mul_nonneg (mul_nonneg hCn (mul_nonneg (hsf 3) (hBK R hR)))
      (hQb R hR A hA)
  have hMb : ∀ R : ℝ, 0 ≤ R → ∀ A : ℝ, 0 ≤ A → 0 ≤ Mb R A := by
    intro R hR A hA
    exact mul_nonneg (mul_nonneg hCm (hBt4 R hR)) (hNb R hR A hA)
  have hOb : ∀ R : ℝ, 0 ≤ R → ∀ A : ℝ, 0 ≤ A → 0 ≤ Ob R A := by
    intro R hR A hA
    exact mul_nonneg (mul_nonneg hCo (hBt2 R hR)) (hMb R hR A hA)
  refine ⟨B, fun R hR A hA => mul_nonneg (by norm_num) (hOb R hR A hA), ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 hP3
  let T2a : SmoothCcTensor g₀ 4 2 :=
    lieCorrectionZeroTr (I := I) (M := M) g₀ g₁ 2 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
  let T2b : SmoothCcTensor g₀ 4 2 :=
    lieCorrectionZeroTr (I := I) (M := M) g₀ g₁ 2
      (Analysis.Sobolev.lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne)
  let T3 : SmoothCcTensor g₀ 5 3 :=
    lieCorrectionZeroTr (I := I) (M := M) g₀ g₁ 3 Intrinsic.DeTurckCoefficients.LieCorrection.Zero.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour
  let T4 : SmoothCcTensor g₀ 6 4 :=
    lieCorrectionZeroTr (I := I) (M := M) g₀ g₁ 4 Intrinsic.DeTurckCoefficients.LieCorrection.Zero.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne
  let K0 : SmoothCcTensor g₀ 0 3 :=
    TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ g₀
  let KB : SmoothCcTensor g₀ 0 3 :=
    TensorHilbert.DeTurckLie.FirstOrderTerm.lieCorrectionZeroKappa (I := I) (M := M) g₀ g₁ gB
  let K0s : SmoothCcTensor g₀ 2 5 :=
    Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 2 K0
  let Q : SmoothCcTensor g₀ 2 3 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 5 3 T3 K0s
  let KBs : SmoothCcTensor g₀ 3 6 :=
    Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 3 3 KB
  let N : SmoothCcTensor g₀ 2 6 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 6 KBs Q
  let Mid : SmoothCcTensor g₀ 2 4 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 4 T4 N
  let Oa : SmoothCcTensor g₀ 2 2 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2 T2a Mid
  let Ob' : SmoothCcTensor g₀ 2 2 :=
    DifferentialGeometry.Geometry.Connection.OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 4 2 T2b Mid
  have hT2a : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i T2a‖ ^ 2) ≤ (Bt2 R) ^ 2 := by
    exact htr2 g₁ P htie hδ_le hδ_nonneg hbound
      lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne R hR hP2
  have hT2b : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 4 2 i T2b‖ ^ 2) ≤ (Bt2 R) ^ 2 := by
    exact htr2 g₁ P htie hδ_le hδ_nonneg hbound
      (Analysis.Sobolev.lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation * lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) R hR hP2
  have hT3 : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 5 3 i T3‖ ^ 2) ≤ (Bt3 R) ^ 2 := by
    exact htr3 g₁ P htie hδ_le hδ_nonneg hbound
      Intrinsic.DeTurckCoefficients.LieCorrection.Zero.lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour R hR hP2
  have hT4 : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 6 4 i T4‖ ^ 2) ≤ (Bt4 R) ^ 2 := by
    exact htr4 g₁ P htie hδ_le hδ_nonneg hbound
      Intrinsic.DeTurckCoefficients.LieCorrection.Zero.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne R hR hP2
  have hK0 : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i K0‖ ^ 2) ≤ (4 * A) ^ 2 := by
    exact kappaSelf_h2
      (I := I) (M := M) g₀ g₁ P htie A hP3
  have hKB : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 3 i KB‖ ^ 2) ≤ (BK R) ^ 2 := by
    exact hkbg g₁ P htie R hR hP2
  have hK0s : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 5 i K0s‖ ^ 2) ≤
        (sf 2 * (4 * A)) ^ 2 := by
    exact slotIter_h2b
      (I := I) (M := M) g₀ 0 3 2 K0 (4 * A) hK0
  have hQ : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 3 i Q‖ ^ 2) ≤ (Qb R A) ^ 2 := by
    exact hqprod T3 K0s (Bt3 R) (sf 2 * (4 * A))
      (hBt3 R hR) (mul_nonneg (hsf 2) (mul_nonneg (by norm_num) hA)) hT3 hK0s
  have hKBs : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 6 i KBs‖ ^ 2) ≤
        (sf 3 * BK R) ^ 2 := by
    exact slotIter_h1b
      (I := I) (M := M) g₀ 0 3 3 KB (BK R) hKB
  have hN : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 6 i N‖ ^ 2) ≤ (Nb R A) ^ 2 := by
    exact hnprod KBs Q (sf 3 * BK R) (Qb R A)
      (mul_nonneg (hsf 3) (hBK R hR)) (hQb R hR A hA) hKBs hQ
  have hMid : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 4 i Mid‖ ^ 2) ≤ (Mb R A) ^ 2 := by
    exact hmprod T4 N (Bt4 R) (Nb R A)
      (hBt4 R hR) (hNb R hR A hA) hT4 hN
  have hOa : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i Oa‖ ^ 2) ≤ (Ob R A) ^ 2 := by
    exact hoprod T2a Mid (Bt2 R) (Mb R A)
      (hBt2 R hR) (hMb R hR A hA) hT2a hMid
  have hOb' : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i Ob'‖ ^ 2) ≤ (Ob R A) ^ 2 := by
    exact hoprod T2b Mid (Bt2 R) (Mb R A)
      (hBt2 R hR) (hMb R hR A hA) hT2b hMid
  have hQ_field : Q =
      lieCorrectionZeroMixedConnectionInnerField (I := I) (M := M) g₀ g₁ := by
    rfl
  have hN_field : N =
      lieCorrectionZeroMixedConnectionLiftedField (I := I) (M := M) g₀ g₁ gB := by
    dsimp only [N, KBs, lieCorrectionZeroMixedConnectionLiftedField]
    rw [hQ_field]
  have hMid_field : Mid =
      lieCorrectionZeroMixedConnectionOuterField (I := I) (M := M) g₀ g₁ gB := by
    dsimp only [Mid, T4, lieCorrectionZeroMixedConnectionOuterField]
    rw [hN_field]
  have hOa_field : Oa =
      lieCorrectionZeroMixedConnectionHalfField (I := I) (M := M) g₀ g₁ gB
        lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne := by
    dsimp only [Oa, T2a, lieCorrectionZeroMixedConnectionHalfField]
    rw [hMid_field]
  have hOb'_field : Ob' =
      lieCorrectionZeroMixedConnectionHalfField (I := I) (M := M) g₀ g₁ gB
        (Analysis.Sobolev.lieCorrectionZeroMixedConnectionTraceOutputSwapPermutation *
          lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne) := by
    dsimp only [Ob', T2b, lieCorrectionZeroMixedConnectionHalfField]
    rw [hMid_field]
  have hfield :
      lieCorrectionZeroMixedConnectionField (I := I) (M := M) g₀ g₁ gB =
        (2 : ℝ) • (Oa + Ob') := by
    dsimp only [lieCorrectionZeroMixedConnectionField]
    rw [hOa_field, hOb'_field]
  have hsum := jet_sum2 (I := I) (M := M) g₀ 2 2 2 Oa Ob'
    (Ob R A) (Ob R A) hOa hOb'
  have htwo := sum_iteratedCovGrad_norm_sq_two_smul (I := I) (M := M) g₀ 2 2 2 (Oa + Ob')
  calc
    _ = 4 * (∑ i ∈ Finset.range 2,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i (Oa + Ob')‖ ^ 2) :=
      (congrArg (fun W : SmoothCcTensor g₀ 2 2 =>
        ∑ i ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i W‖ ^ 2) hfield).trans htwo
    _ ≤ 4 * (2 * ((Ob R A) ^ 2 + (Ob R A) ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = (B R A) ^ 2 := hscale (Ob R A)

theorem lieCorrectionZeroVectorBundle_h1_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → ∀ A : ℝ, 0 ≤ A → 0 ≤ B R A) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        (∑ j ∈ Finset.range 4,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (lieCorrectionZeroVectorBundle (I := I) (M := M) g₀ g₁)‖ ^ 2) ≤ (B R A) ^ 2 := by
  obtain ⟨B, hB, hform⟩ := lieCorrectionZeroVectorBundleField_h1_bound (I := I) (M := M) hDim g₀ hδ₀
  refine ⟨B, hB, ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 hP3
  rw [lieCorrectionZeroVectorBundle_eq_field (I := I) (M := M) g₀ g₁]
  exact hform g₁ P htie hδ_le hδ_nonneg hbound R A hR hA hP2 hP3

theorem lieCorrectionZeroMixedConnection_h1_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ gB : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ B : ℝ → ℝ → ℝ,
      (∀ R : ℝ, 0 ≤ R → ∀ A : ℝ, 0 ≤ A → 0 ≤ B R A) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w +
            ccTensorBilinSymm (I := I) g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ_nonneg : 0 ≤ δ)
        (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ P) δ)
        (R A : ℝ), 0 ≤ R → 0 ≤ A →
        (∑ j ∈ Finset.range 3,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ R ^ 2 →
        (∑ j ∈ Finset.range 4,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ A ^ 2 →
        (∑ i ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (lieCorrectionZeroMixedConnection (I := I) (M := M) g₀ g₁ gB)‖ ^ 2) ≤
          (B R A) ^ 2 := by
  obtain ⟨B, hB, hform⟩ := lieCorrectionZeroMixedConnectionField_h1_bound (I := I) (M := M) hDim g₀ gB hδ₀
  refine ⟨B, hB, ?_⟩
  intro g₁ P htie δ hδ_le hδ_nonneg hbound R A hR hA hP2 hP3
  rw [lieCorrectionZeroMixedConnection_eq_lieCorrectionZeroMixedConnectionField (I := I) (M := M) g₀ g₁ gB]
  exact hform g₁ P htie hδ_le hδ_nonneg hbound R A hR hA hP2 hP3

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem deTurckLieLowerOrderTail_split
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg +
        lieCorrectionZeroField (I := I) (M := M) g₀ g₁ g_bg =
      (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg -
          deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g₀) +
        (lieCorrectionZeroField (I := I) (M := M) g₀ g₁ g_bg +
          deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g₀) := by
  abel

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem deTurckLieLowerOrderTail_decomposition
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg +
        lieCorrectionZeroField (I := I) (M := M) g₀ g₁ g_bg =
      (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg -
          deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g₀) +
        ((((lieCorrectionZeroInsertion (I := I) (M := M) g₀ g₁ g_bg -
              lieCorrectionZeroInsertion (I := I) (M := M) g₀ g₁ g₀) +
            lieCorrectionZeroVectorBundle (I := I) (M := M) g₀ g₁) +
          lieCorrectionZeroMixedConnection (I := I) (M := M) g₀ g₁ g_bg) +
        lieCorrectionZeroRiemann (I := I) (M := M) g₀ g₁) := by
  rw [deTurckLieLowerOrderTail_split (I := I) (M := M) g₀ g₁ g_bg,
    tail_base_split (I := I) (M := M) g₀ g₁ g_bg]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem deTurckLieLowerOrderTail_h1_bound_of_component_bounds
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (Bd Bi Bv Ba Br : ℝ)
    (hD : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg -
          deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2) ≤ Bd ^ 2)
    (hI : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (lieCorrectionZeroInsertion (I := I) (M := M) g₀ g₁ g_bg -
          lieCorrectionZeroInsertion (I := I) (M := M) g₀ g₁ g₀)‖ ^ 2) ≤ Bi ^ 2)
    (hV : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (lieCorrectionZeroVectorBundle (I := I) (M := M) g₀ g₁)‖ ^ 2) ≤ Bv ^ 2)
    (hA : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (lieCorrectionZeroMixedConnection (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2) ≤ Ba ^ 2)
    (hR : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (lieCorrectionZeroRiemann (I := I) (M := M) g₀ g₁)‖ ^ 2) ≤ Br ^ 2) :
    (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg +
          lieCorrectionZeroField (I := I) (M := M) g₀ g₁ g_bg)‖ ^ 2) ≤
      (Real.sqrt (5 *
        (Bd ^ 2 + Bi ^ 2 + Bv ^ 2 + Ba ^ 2 + Br ^ 2))) ^ 2 := by
  let Df : SmoothCcTensor g₀ 2 2 :=
    deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg -
      deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g₀
  let Ins : SmoothCcTensor g₀ 2 2 :=
    lieCorrectionZeroInsertion (I := I) (M := M) g₀ g₁ g_bg -
      lieCorrectionZeroInsertion (I := I) (M := M) g₀ g₁ g₀
  let VB : SmoothCcTensor g₀ 2 2 := lieCorrectionZeroVectorBundle (I := I) (M := M) g₀ g₁
  let AM : SmoothCcTensor g₀ 2 2 := lieCorrectionZeroMixedConnection (I := I) (M := M) g₀ g₁ g_bg
  let RF : SmoothCcTensor g₀ 2 2 := lieCorrectionZeroRiemann (I := I) (M := M) g₀ g₁
  have hsum := jet_add5 (I := I) (M := M) g₀ 2 2 2 Df Ins VB AM RF
    Bd Bi Bv Ba Br (by simpa only [Df] using hD) (by simpa only [Ins] using hI)
    (by simpa only [VB] using hV) (by simpa only [AM] using hA)
    (by simpa only [RF] using hR)
  have htail :
      deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg +
          lieCorrectionZeroField (I := I) (M := M) g₀ g₁ g_bg =
        Df + ((((Ins + VB) + AM) + RF)) := by
    simpa only [Df, Ins, VB, AM, RF] using
      deTurckLieLowerOrderTail_decomposition (I := I) (M := M) g₀ g₁ g_bg
  have hinside : 0 ≤ 5 *
      (Bd ^ 2 + Bi ^ 2 + Bv ^ 2 + Ba ^ 2 + Br ^ 2) := by positivity
  rw [htail, Real.sq_sqrt hinside]
  exact hsum

theorem exists_rhs_zero_coefficient_sobolev_one_bound
    (hDim : Module.finrank ℝ E = 3)
    (g₀ g_bg : SmoothRiemannianMetric I M)
    {δ₀ : ℝ} (hδ₀_nonneg : 0 ≤ δ₀) (hδ₀_lt : δ₀ < 1) :
    ∃ C : ℝ, ∃ BR BD : ℝ → ℝ,
      0 ≤ C ∧ (∀ A : ℝ, 0 ≤ A → 0 ≤ BR A) ∧
        (∀ A : ℝ, 0 ≤ A → 0 ≤ BD A) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ₀)
        (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T') δ₀)
        (R : ℝ), 0 ≤ R →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T‖ ≤ R →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) T'‖ ≤ R →
        ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
        ∀ (Lt : ℝ),
        (∑ i ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg +
              lieCorrectionZeroField (I := I) (M := M) g₀
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)‖ ^ 2) ≤ Lt ^ 2 →
        (∑ i ∈ Finset.range 2,
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
            (ricciDeTurckRemainderZeroOrderCoefficient (I := I) (M := M) g₀ g_bg T T' hδ hδ' s)‖ ^ 2) ≤
          (Real.sqrt (4 *
            (4 * (BR (C * R)) ^ 2 + (BD (C * R)) ^ 2 + Lt ^ 2))) ^ 2 := by
  classical
  obtain ⟨C, hC, hpath⟩ := convex_h3_jet (I := I) (M := M) g₀
  obtain ⟨BR, hBR, hric⟩ := linearizedRicciConnectionDifferenceOrder0CoeffField_h1_bound (I := I) (M := M) hDim g₀ hδ₀_lt
  obtain ⟨BD, hBD, hdla⟩ := exists_deTurckLieConnectionDifferenceDerivativeCoefficient_covariantJetNormSq_one_bound (I := I) (M := M) hDim g₀ g_bg hδ₀_lt
  refine ⟨C, BR, BD, hC, hBR, hBD, ?_⟩
  intro T T' hδ hδ' R hR hT hT' s hs Lt hLt
  let P : SmoothCcTensor g₀ 0 2 := convexPerturbation (I := I) g₀ T T' s
  let g₁ : SmoothRiemannianMetric I M := metricPerturbationPath (I := I) g₀ T T' hδ hδ' s
  have hPjet : (∑ j ∈ Finset.range 4,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 j P‖ ^ 2) ≤ (C * R) ^ 2 := by
    simpa only [P] using hpath T T' R hR hT hT' s hs
  have hPbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ P) δ₀ := by
    have h := convexPerturbation_gFibreOpBound
      (I := I) (M := M) g₀ T T' hδ hδ' hs.1 hs.2
    have hscalar : (1 - s) * δ₀ + s * δ₀ = δ₀ := by ring
    rw [hscalar] at h
    simpa only [P] using h
  have htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w +
        ccTensorBilinSymm (I := I) g₀ P y v w := by
    intro y v w
    simpa only [g₁, P] using metricPerturbationPath_inner_of_mem
      (I := I) g₀ T T' hδ hδ'
        (Icc_subset_metricPerturbationPathDomain hδ₀_lt hδ₀_lt hs) y v w
  have hCR : 0 ≤ C * R := mul_nonneg hC hR
  let Ric : SmoothCcTensor g₀ 2 2 :=
    ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁
  let DLa : SmoothCcTensor g₀ 2 2 :=
    deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀ g₁ g_bg
  let Tail : SmoothCcTensor g₀ 2 2 :=
    deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀ g₁ g_bg +
      lieCorrectionZeroField (I := I) (M := M) g₀ g₁ g_bg
  have hRic : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i Ric‖ ^ 2) ≤ (BR (C * R)) ^ 2 := by
    simpa only [Ric] using hric g₁ P htie (δ := δ₀) le_rfl hδ₀_nonneg hPbound
      (C * R) hCR hPjet
  have hDLa : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i DLa‖ ^ 2) ≤ (BD (C * R)) ^ 2 := by
    simpa only [DLa] using hdla g₁ P htie (δ := δ₀) le_rfl hδ₀_nonneg hPbound
      (C * R) hCR hPjet
  have hTail : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i Tail‖ ^ 2) ≤ Lt ^ 2 := by
    simpa only [Tail, g₁] using hLt
  have hzero : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (0 : SmoothCcTensor g₀ 2 2)‖ ^ 2) ≤ (0 : ℝ) ^ 2 := by
    have hz : ∀ i : ℕ,
        DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i (0 : SmoothCcTensor g₀ 2 2) = 0 := by
      intro i
      induction i with
      | zero => rfl
      | succ i hi => rw [DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_succ, hi, DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad_zero]
    simp only [hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero]
    exact le_rfl
  have hsum := jet_add4 (I := I) (M := M) g₀ 2 2 2 Ric DLa Tail
    (0 : SmoothCcTensor g₀ 2 2) (BR (C * R)) (BD (C * R)) Lt 0
    hRic hDLa hTail hzero
  have hinside : 0 ≤ 4 *
      (4 * (BR (C * R)) ^ 2 + (BD (C * R)) ^ 2 + Lt ^ 2) := by
    positivity
  have hrhs : ricciDeTurckRemainderZeroOrderCoefficient (I := I) (M := M) g₀ g_bg T T' hδ hδ' s =
      (-2 : ℝ) • Ric + ((DLa + Tail) + (0 : SmoothCcTensor g₀ 2 2)) := by
    simp only [ricciDeTurckRemainderZeroOrderCoefficient, ConnectionDifference.linearizedRicciConnectionDifferenceOrder0Coeff,
      Ric, DLa, Tail, g₁, add_zero]
    rw [← deTurckLieConnectionDifferenceDerivCoeffField_add_deTurckLieCovariantDerivativeInsertionField]
    abel
  rw [hrhs, Real.sq_sqrt hinside]
  simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using hsum

omit [I.Boundaryless] in
theorem ricciDeTurckRemainderZeroOrderCoefficient_h1_bound_of_component_bounds
    (g₀ g_bg : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ δ' : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ T') δ')
    (s Br Bd Bt : ℝ)
    (hRic : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))‖ ^ 2) ≤ Br ^ 2)
    (hDLa : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)‖ ^ 2) ≤ Bd ^ 2)
    (hTail : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg +
          lieCorrectionZeroField (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)‖ ^ 2) ≤ Bt ^ 2) :
    (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (ricciDeTurckRemainderZeroOrderCoefficient (I := I) (M := M) g₀ g_bg T T' hδ hδ' s)‖ ^ 2) ≤
      (Real.sqrt (4 * (4 * Br ^ 2 + Bd ^ 2 + Bt ^ 2))) ^ 2 := by
  let Ric : SmoothCcTensor g₀ 2 2 :=
    ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
  let DLa : SmoothCcTensor g₀ 2 2 :=
    deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg
  let Tail : SmoothCcTensor g₀ 2 2 :=
    deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg +
      lieCorrectionZeroField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg
  have hzero : (∑ i ∈ Finset.range 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i
        (0 : SmoothCcTensor g₀ 2 2)‖ ^ 2) ≤ (0 : ℝ) ^ 2 := by
    have hz : ∀ i : ℕ,
        DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 2 2 i (0 : SmoothCcTensor g₀ 2 2) = 0 := by
      intro i
      induction i with
      | zero => rfl
      | succ i hi => rw [DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_succ, hi, DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad_zero]
    simp only [hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero]
    exact le_rfl
  have hsum := jet_add4 (I := I) (M := M) g₀ 2 2 2 Ric DLa Tail
    (0 : SmoothCcTensor g₀ 2 2) Br Bd Bt 0
    (by simpa only [Ric] using hRic) (by simpa only [DLa] using hDLa)
    (by simpa only [Tail] using hTail) hzero
  have hinside : 0 ≤ 4 * (4 * Br ^ 2 + Bd ^ 2 + Bt ^ 2) := by
    positivity
  have hrhs : ricciDeTurckRemainderZeroOrderCoefficient (I := I) (M := M) g₀ g_bg T T' hδ hδ' s =
      (-2 : ℝ) • Ric + ((DLa + Tail) + (0 : SmoothCcTensor g₀ 2 2)) := by
    simp only [ricciDeTurckRemainderZeroOrderCoefficient, ConnectionDifference.linearizedRicciConnectionDifferenceOrder0Coeff,
      Ric, DLa, Tail, add_zero]
    rw [← deTurckLieConnectionDifferenceDerivCoeffField_add_deTurckLieCovariantDerivativeInsertionField]
    abel
  rw [hrhs, Real.sq_sqrt hinside]
  simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero] using hsum

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem rhs_one_coefficient_sobolev_two_bound
    (g₀ g_bg : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ}
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ T') δ')
    (s : ℝ) (Ar Al : ℝ)
    (hRic : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
        (ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))‖ ^ 2) ≤ Ar ^ 2)
    (hLie : (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
        (CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)‖ ^ 2) ≤ Al ^ 2) :
    (∑ i ∈ Finset.range 3,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g₀ 3 2 i
        (ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g₀ g_bg T T' hδ hδ' s)‖ ^ 2) ≤
      (Real.sqrt (2 * (4 * Ar ^ 2 + Al ^ 2))) ^ 2 := by
  have hsum := jet_add2 (I := I) (M := M) g₀ 3 2 3
    (ConnectionDifference.linearizedRicciConnectionDifferenceOrder1CoeffField (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
    (CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
    Ar Al hRic hLie
  have hinside : 0 ≤ 2 * (4 * Ar ^ 2 + Al ^ 2) := by positivity
  simpa only [ricciDeTurckRemainderFirstOrderCoefficient, ConnectionDifference.linearizedRicciConnectionDifferenceOrder1Coeff,
    Real.sq_sqrt hinside] using hsum

end DifferentialGeometry.Analysis.Parabolic.RicciLinearization

end
