module

public import DifferentialGeometry.Analysis.Integration.L2.Tensor.InverseMetricSlotCoefficient
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Algebra.IteratedApplication
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Order.OrderClosed

public section


open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

theorem sqrt_finset_sum_sq_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∑ i ∈ s, f i ^ 2) ≤ ∑ i ∈ s, f i := by
  have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hf
  have hsq : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
    have hterm : ∀ i ∈ s, f i ^ 2 ≤ f i * ∑ j ∈ s, f j := by
      intro i hi
      have hle : f i ≤ ∑ j ∈ s, f j := Finset.single_le_sum hf hi
      calc f i ^ 2 = f i * f i := sq (f i) ▸ rfl
        _ ≤ f i * ∑ j ∈ s, f j := mul_le_mul_of_nonneg_left hle (hf i hi)
    calc ∑ i ∈ s, f i ^ 2 ≤ ∑ i ∈ s, f i * ∑ j ∈ s, f j := Finset.sum_le_sum hterm
      _ = (∑ i ∈ s, f i) ^ 2 := by rw [← Finset.sum_mul, sq]
  calc Real.sqrt (∑ i ∈ s, f i ^ 2) ≤ Real.sqrt ((∑ i ∈ s, f i) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = ∑ i ∈ s, f i := Real.sqrt_sq hsum_nn

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem exists_homTensorRSFieldApply_iteratedCovGrad_l2_window_bound
    (g : SmoothRiemannianMetric I M) (r m c : ℕ)
    (Q : DifferentialGeometry.Geometry.Operator.TensorHom.HomTensorRSField (E := E) (M := M) r m c I) :
    ∃ cc : ℕ → ℝ, (∀ k, 0 ≤ cc k) ∧
      ∀ (W : SmoothCcTensor g r m) (k : ℕ),
        ‖CovariantGradient.iteratedCovGrad g r c k (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g r m c Q W)‖ ≤
          cc k * ∑ i ∈ Finset.range (k + 1), ‖CovariantGradient.iteratedCovGrad g r m i W‖ := by
  classical
  obtain ⟨cp, hcp_nn, hcp⟩ :=
    Calculus.CovariantDerivative.exists_homTensorRSFieldApply_iteratedCovGrad_window_bound (I := I) (M := M) g r m c Q
  refine ⟨fun k => Real.sqrt (cp k), fun k => Real.sqrt_nonneg _, fun W k => ?_⟩
  set Z : SmoothCcTensor g r (c + k) :=
    CovariantGradient.iteratedCovGrad g r c k (DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g r m c Q W) with hZ_def
  have hZsq : ‖Z‖ ^ 2 =
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g r (c + k) x (Z.toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [SmoothCcTensor.norm_def (I := I) (M := M) Z]
    exact Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M)
      g r (c + k) Z
  have hWi_sq : ∀ i : ℕ,
      ‖CovariantGradient.iteratedCovGrad g r m i W‖ ^ 2 =
        ∫ x, riemannianFiberNormSq (I := I) (M := M) g r (m + i) x
          ((CovariantGradient.iteratedCovGrad g r m i W).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    intro i
    rw [SmoothCcTensor.norm_def (I := I) (M := M) (CovariantGradient.iteratedCovGrad g r m i W)]
    exact Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M)
      g r (m + i) (CovariantGradient.iteratedCovGrad g r m i W)
  have hint_rhs : MeasureTheory.Integrable
      (fun x => cp k * ∑ i ∈ Finset.range (k + 1),
        riemannianFiberNormSq (I := I) (M := M) g r (m + i) x
          ((CovariantGradient.iteratedCovGrad g r m i W).toSection x))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    refine MeasureTheory.Integrable.const_mul ?_ (cp k)
    refine MeasureTheory.integrable_finsetSum _ (fun i _ => ?_)
    exact Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g r (m + i)
      (CovariantGradient.iteratedCovGrad g r m i W)
  have hmono : ‖Z‖ ^ 2 ≤ cp k * ∑ i ∈ Finset.range (k + 1),
      ‖CovariantGradient.iteratedCovGrad g r m i W‖ ^ 2 := by
    rw [hZsq]
    have hle := MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun x =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g r (c + k) x (Z.toSection x)))
      hint_rhs
      (Filter.Eventually.of_forall (fun x => hcp W k x))
    refine le_trans hle (le_of_eq ?_)
    rw [MeasureTheory.integral_const_mul]
    congr 1
    rw [MeasureTheory.integral_finsetSum]
    · exact Finset.sum_congr rfl (fun i _ => (hWi_sq i).symm)
    · intro i _
      exact Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g r (m + i)
        (CovariantGradient.iteratedCovGrad g r m i W)
  have hZ_nn : 0 ≤ ‖Z‖ := norm_nonneg _
  have hstep : ‖Z‖ ≤ Real.sqrt (cp k * ∑ i ∈ Finset.range (k + 1),
      ‖CovariantGradient.iteratedCovGrad g r m i W‖ ^ 2) := by
    rw [← Real.sqrt_sq hZ_nn]
    exact Real.sqrt_le_sqrt hmono
  refine le_trans hstep ?_
  rw [Real.sqrt_mul (hcp_nn k)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact sqrt_finset_sum_sq_le_sum (Finset.range (k + 1))
    (fun i => ‖CovariantGradient.iteratedCovGrad g r m i W‖) (fun i _ => norm_nonneg _)

section NormedOperatorFieldApplication

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem exists_operatorFieldComposition_l2_norm_le (g : SmoothRiemannianMetric I M) (b c : ℕ)
    (Φ : SmoothCcTensor g b c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : SmoothCcTensor g 0 b,
      ‖OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 b c Φ V‖ ≤ C * ‖V‖ := by
  classical
  obtain ⟨Cop, hCop_nn, hCop⟩ :=
    OperatorField.exists_uniform_riemannianFiberNormSq_operatorFieldComposition_le (I := I) (M := M) g 0 b c Φ
  refine ⟨Real.sqrt Cop, Real.sqrt_nonneg _, fun V => ?_⟩
  set Z : SmoothCcTensor g 0 c := OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 b c Φ V with hZ_def
  have hZL2 : ‖Z‖ ^ 2 =
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g 0 c x (Z.toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [SmoothCcTensor.norm_def (I := I) (M := M) Z]
    exact Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g 0 c Z
  have hVL2 : ‖V‖ ^ 2 =
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g 0 b x (V.toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [SmoothCcTensor.norm_def (I := I) (M := M) V]
    exact Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs (I := I) (M := M) g 0 b V
  have hZsq_le : ‖Z‖ ^ 2 ≤ Cop * ‖V‖ ^ 2 := by
    rw [hZL2, hVL2]
    have hg_int : MeasureTheory.Integrable
        (fun x => Cop * riemannianFiberNormSq (I := I) (M := M) g 0 b x (V.toSection x))
        (riemannianVolumeMeasure (I := I) (M := M) g) :=
      (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection (I := I) (M := M) g 0 b V).const_mul Cop
    have hmono := MeasureTheory.integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun x =>
        riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 c x (Z.toSection x)))
      hg_int
      (Filter.Eventually.of_forall (fun x => hCop V x))
    rw [MeasureTheory.integral_const_mul] at hmono
    linarith
  have hZnn : 0 ≤ ‖Z‖ := norm_nonneg _
  have hVnn : 0 ≤ ‖V‖ := norm_nonneg _
  rw [← Real.sqrt_sq hZnn]
  calc Real.sqrt (‖Z‖ ^ 2) ≤ Real.sqrt (Cop * ‖V‖ ^ 2) := Real.sqrt_le_sqrt hZsq_le
    _ = Real.sqrt Cop * ‖V‖ := by rw [Real.sqrt_mul hCop_nn, Real.sqrt_sq hVnn]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem exists_operatorFieldApplication_iteratedCovGrad_l2_window_bound (g : SmoothRiemannianMetric I M)
    (b c : ℕ) (Φ : SmoothCcTensor g b c) :
    ∃ cc : ℕ → ℝ, (∀ k, 0 ≤ cc k) ∧
      ∀ (W : SmoothCcTensor g 0 b) (k : ℕ),
        ‖CovariantGradient.iteratedCovGrad g 0 c k (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g b c Φ W)‖ ≤
          cc k * ∑ i ∈ Finset.range (k + 1), ‖CovariantGradient.iteratedCovGrad g 0 b i W‖ := by
  classical
  choose CC hCC_nn hCC using fun (k i : ℕ) =>
    exists_operatorFieldComposition_l2_norm_le (I := I) (M := M) g (b + i) (c + k)
      (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ k i)
  refine ⟨fun k => ∑ i ∈ Finset.range (k + 1), CC k i,
    fun k => Finset.sum_nonneg (fun i _ => hCC_nn k i), fun W k => ?_⟩
  rw [iteratedCovGrad_operatorFieldApply_eq (I := I) (M := M) g b c Φ W k]
  refine le_trans (norm_sum_le _ _) ?_
  have hterm : ∀ i ∈ Finset.range (k + 1),
      ‖OperatorField.ccOperatorFieldComp (I := I) (M := M) g 0 (b + i) (c + k)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g b c Φ k i)
          (CovariantGradient.iteratedCovGrad (I := I) g 0 b i W)‖ ≤
        CC k i * ∑ j ∈ Finset.range (k + 1), ‖CovariantGradient.iteratedCovGrad g 0 b j W‖ := by
    intro i hi
    refine le_trans (hCC k i (CovariantGradient.iteratedCovGrad (I := I) g 0 b i W)) ?_
    refine mul_le_mul_of_nonneg_left ?_ (hCC_nn k i)
    exact Finset.single_le_sum
      (f := fun j => ‖CovariantGradient.iteratedCovGrad g 0 b j W‖)
      (fun j _ => norm_nonneg _) hi
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.sum_mul]

end NormedOperatorFieldApplication

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem exists_homTensorRSFieldApply_norm_le (g : SmoothRiemannianMetric I M) (r m c : ℕ)
    (Q : DifferentialGeometry.Geometry.Operator.TensorHom.HomTensorRSField (E := E) (M := M) r m c I) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ W : SmoothCcTensor g r m,
        ‖DifferentialGeometry.Geometry.Operator.TensorHom.homTensorRSFieldApply (I := I) (M := M) g r m c Q W‖ ≤ C * ‖W‖ := by
  classical
  obtain ⟨cc, hcc_nn, hcc⟩ :=
    exists_homTensorRSFieldApply_iteratedCovGrad_l2_window_bound (I := I) (M := M) g r m c Q
  refine ⟨cc 0, hcc_nn 0, fun W => ?_⟩
  have h := hcc W 0
  simpa only [zero_add, Finset.sum_range_one, CovariantGradient.iteratedCovGrad_zero] using h

end Sobolev
end Analysis
end DifferentialGeometry

end
