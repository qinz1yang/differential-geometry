module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CometricTraceSelf
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.UniformInverseMetricDifferenceSlotCoefficientBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.UniformProduct
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.TopOrder.CurvatureBounds

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm
  (riemannianFiberNormSq riemannianFiberNormSq_nonneg riemannianFiberNormSq_sub_le)
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Volume
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem endo_slot_succ_eq
    (g : SmoothRiemannianMetric I M) (q : ℕ)
    (P : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g (q + 1) P =
      Tensor.reindexCoefficientInputSlots (I := I) (M := M) g (q + 2) (q + 2)
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g (q + 2) (q + 2)
          (Equiv.swap (0 : Fin (q + 2)) 1)
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g (q + 1) (q + 1)
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g q P)))
        (Equiv.swap (0 : Fin (q + 2)) 1) := by
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    TopOrder.slotInsertEndoCc_succ_eq_reindex_slotExtend (I := I) (M := M) g q P

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem riemannianFiberNormSq_iteratedCovGrad_endoSlotZeroCcTensor_succ_le
    (g : SmoothRiemannianMetric I M) (q i : ℕ)
    (P : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g (q + 2) (q + 2 + i) x
        ((CovariantGradient.iteratedCovGrad (I := I) g (q + 2) (q + 2) i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g (q + 1) P)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) *
        riemannianFiberNormSq (I := I) (M := M) g (q + 1) (q + 1 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g (q + 1) (q + 1) i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g q P)).toSection x) := by
  have hA :
      riemannianFiberNormSq (I := I) (M := M) g (q + 2) (q + 2 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g (q + 2) (q + 2) i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g (q + 1) P)).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g (q + 2) (q + 2 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g (q + 2) (q + 2) i
            (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g (q + 1) (q + 1)
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g q P))).toSection x) := by
    rw [endo_slot_succ_eq (I := I) (M := M) g q P]
    exact riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq (I := I) (M := M) g
      (q + 2) (q + 2) (Equiv.swap (0 : Fin (q + 2)) 1)
      (Equiv.swap (0 : Fin (q + 2)) 1)
      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g (q + 1) (q + 1)
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g q P)) i x
  rw [hA]
  exact riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g (q + 1) (q + 1)
    (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g q P) i x

omit [I.Boundaryless] in
private theorem endo_slot_succ_sq
    (g : SmoothRiemannianMetric I M) (q i : ℕ)
    (P : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g (q + 2) (q + 2) i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g (q + 1) P)‖ ^ 2 ≤
      (Module.finrank ℝ E : ℝ) *
        ‖CovariantGradient.iteratedCovGrad (I := I) g (q + 1) (q + 1) i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g q P)‖ ^ 2 := by
  classical
  let F : M → ℝ := fun x => (Module.finrank ℝ E : ℝ) *
    riemannianFiberNormSq (I := I) (M := M) g (q + 1) (q + 1 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g (q + 1) (q + 1) i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g q P)).toSection x)
  have hFint : Integrable F (riemannianVolumeMeasure (I := I) (M := M) g) := by
    dsimp only [F]
    exact (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g (q + 1) (q + 1 + i)
        (CovariantGradient.iteratedCovGrad (I := I) g (q + 1) (q + 1) i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g q P))).const_mul _
  have hsq := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g (q + 2) (q + 2 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g (q + 2) (q + 2) i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g (q + 1) P)) F hFint
      (riemannianFiberNormSq_iteratedCovGrad_endoSlotZeroCcTensor_succ_le (I := I) (M := M) g q i P)
  have hint :
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g (q + 1) (q + 1 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g (q + 1) (q + 1) i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g q P)).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        ‖CovariantGradient.iteratedCovGrad (I := I) g (q + 1) (q + 1) i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g q P)‖ ^ 2 := by
    rw [SmoothCcTensor.norm_def,
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g (q + 1) (q + 1 + i)]
  dsimp only [F] at hsq
  rw [MeasureTheory.integral_const_mul, hint] at hsq
  exact hsq

omit [I.Boundaryless] in
theorem sum_iteratedCovGrad_endoSlotZeroCcTensor_succ_le
    (g : SmoothRiemannianMetric I M) (q n : ℕ)
    (P : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    (∑ j ∈ Finset.range n,
      ‖CovariantGradient.iteratedCovGrad (I := I) g (q + 2) (q + 2) j
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g (q + 1) P)‖ ^ 2) ≤
      (Module.finrank ℝ E : ℝ) *
        ∑ j ∈ Finset.range n,
          ‖CovariantGradient.iteratedCovGrad (I := I) g (q + 1) (q + 1) j
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g q P)‖ ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ =>
    endo_slot_succ_sq (I := I) (M := M) g q j P

omit [I.Boundaryless] in
private theorem endo_slot_three_jet
    (g : SmoothRiemannianMetric I M)
    (P : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (n : ℕ) :
    (∑ j ∈ Finset.range n,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 4 4 j
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 3 P)‖ ^ 2) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        ∑ j ∈ Finset.range n,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 P)‖ ^ 2 := by
  have hfr : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ (Module.finrank ℝ E : ℝ) *
        ∑ j ∈ Finset.range n,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 3 3 j
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 2 P)‖ ^ 2 :=
      sum_iteratedCovGrad_endoSlotZeroCcTensor_succ_le (I := I) (M := M) g 2 n P
    _ ≤ (Module.finrank ℝ E : ℝ) *
        ((Module.finrank ℝ E : ℝ) *
          ∑ j ∈ Finset.range n,
            ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 P)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (sum_iteratedCovGrad_endoSlotZeroCcTensor_succ_le (I := I) (M := M) g 1 n P) hfr
    _ = _ := by ring

omit [I.Boundaryless] in
private theorem endo_slot_five_jet
    (g : SmoothRiemannianMetric I M)
    (P : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))
    (n : ℕ) :
    (∑ j ∈ Finset.range n,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 6 6 j
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 5 P)‖ ^ 2) ≤
      (Module.finrank ℝ E : ℝ) ^ 4 *
        ∑ j ∈ Finset.range n,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 P)‖ ^ 2 := by
  have hfr : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
  calc
    _ ≤ (Module.finrank ℝ E : ℝ) *
        ∑ j ∈ Finset.range n,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 5 5 j
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 4 P)‖ ^ 2 :=
      sum_iteratedCovGrad_endoSlotZeroCcTensor_succ_le (I := I) (M := M) g 4 n P
    _ ≤ (Module.finrank ℝ E : ℝ) *
        ((Module.finrank ℝ E : ℝ) *
          ∑ j ∈ Finset.range n,
            ‖CovariantGradient.iteratedCovGrad (I := I) g 4 4 j
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 3 P)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (sum_iteratedCovGrad_endoSlotZeroCcTensor_succ_le (I := I) (M := M) g 3 n P) hfr
    _ = (Module.finrank ℝ E : ℝ) ^ 2 *
        ∑ j ∈ Finset.range n,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 4 4 j
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 3 P)‖ ^ 2 := by
      ring
    _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 *
        ((Module.finrank ℝ E : ℝ) ^ 2 *
          ∑ j ∈ Finset.range n,
            ‖CovariantGradient.iteratedCovGrad (I := I) g 2 2 j
              (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 P)‖ ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (endo_slot_three_jet (I := I) (M := M) g P n) (sq_nonneg _)
    _ = _ := by ring

omit [BoundarylessManifold I M] [I.Boundaryless] in
private theorem double_trace_jet_four
    (g : SmoothRiemannianMetric I M) (p : ℕ) :
    (∑ j ∈ Finset.range 4,
      ‖CovariantGradient.iteratedCovGrad (I := I) g (p + 2) p j
        (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g p)‖ ^ 2) ≤
      (Module.finrank ℝ E : ℝ) ^ (p + 6) *
        ((riemannianVolumeMeasure (I := I) (M := M) g) Set.univ).toReal := by
  have h0 : ‖CovariantGradient.iteratedCovGrad (I := I) g (p + 2) p 0
      (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g p)‖ ^ 2 ≤
      (Module.finrank ℝ E : ℝ) ^ (p + 6) *
        ((riemannianVolumeMeasure (I := I) (M := M) g) Set.univ).toReal := by
    rw [CovariantGradient.iteratedCovGrad_zero]
    exact Integration.L2.Tensor.norm_le_of_pointwise_fiberNormSq_bound_rs (I := I) (M := M) g (p + 2) p
      (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g p)
      ((Module.finrank ℝ E : ℝ) ^ (p + 6))
      (fun x => cometricTrace_riemannianFiberNormSq_p (I := I) (M := M) p g x)
  have hsucc : ∀ m : ℕ, ‖CovariantGradient.iteratedCovGrad (I := I) g (p + 2) p (m + 1)
      (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g p)‖ = 0 := by
    intro m
    rw [Tensor.CovGrad.ConnectionDifference.RaisedKoszul.iteratedCovGrad_eq_zero_of_covGrad_eq_zero (I := I) (M := M) g (p + 2) p
      (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g p)
      (DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField_covGrad_eq_zero (I := I) g p) m]
    exact norm_zero
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hsucc 0, hsucc 1, hsucc 2]
  norm_num
  simpa only [CovariantGradient.iteratedCovGrad_zero] using h0

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem riemannianFiberNormSq_iteratedCovGrad_endoSlotZeroCcTensor_metricComparisonEndomorphismField_le
    (g gm : SmoothRiemannianMetric I M)
    (P : SmoothCcTensor g 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      gm.inner y v w = g.inner y v w +
        ccTensorBilinSymm (I := I) g P y v w)
    {delta : ℝ} (hdelta_le : delta ≤ 1 / 3) (hdelta0 : 0 ≤ delta)
    (hP : DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) delta)
    (q : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g (q + 1) (q + 1) x
        ((Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g q
          (metricComparisonEndomorphismField (I := I) (M := M) g gm)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ q *
        ((Module.finrank ℝ E : ℝ) ^ 2 *
          (1 / (1 - (1 / 3 : ℝ))) ^ 2) := by
  have hsharp := Tensor.CovGrad.ConnectionDifference.riemannianFiberNormSq_sharpFlatEndoCc_le_of_lt_one
    (I := I) (M := M) g (δ₀ := (1 : ℝ) / 3)
    (by norm_num) gm P htie hdelta_le hdelta0 hP x
  have hslot := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo
    (I := I) (M := M) g q
      (metricComparisonEndomorphismField (I := I) (M := M) g gm) 0 x
  simp only [CovariantGradient.iteratedCovGrad_zero, Nat.add_zero] at hslot
  rw [show Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 0
      (metricComparisonEndomorphismField (I := I) (M := M) g gm) =
        Tensor.CovGrad.ConnectionDifference.sharpFlatEndoCc (I := I) g gm from
      (sharpFlatEndoCc_eq_slotInsert_fullRaised (I := I) (M := M) g gm).symm] at hslot
  exact hslot.trans (mul_le_mul_of_nonneg_left hsharp (by positivity))

theorem exists_uniform_pureTrace_metricComparisonEndomorphismField_bound
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ rho Cp Cj : ℝ, 0 < rho ∧ 0 ≤ Cp ∧ 0 ≤ Cj ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (P : SmoothCcTensor g 0 2) (gm : SmoothRiemannianMetric I M)
          {delta : ℝ}, delta ≤ 1 / 3 → 0 ≤ delta →
          DifferentialGeometry.Geometry.Metric.Perturbation.gFibreOpBound (I := I) (M := M) g
            (ccTensorBilinSymm (I := I) g P) delta →
          ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) P‖ ≤ rho →
          (∀ (y : M) (v w : TangentSpace I y),
            gm.inner y v w = g.inner y v w +
              ccTensorBilinSymm (I := I) g P y v w) →
          let N := ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) P‖
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g 4 2 x
              ((pureTrace (I := I) (M := M) g gm 2).toSection x) ≤ Cp ^ 2) ∧
          (∑ j ∈ Finset.range 4,
            ‖CovariantGradient.iteratedCovGrad (I := I) g 4 2 j
              (pureTrace (I := I) (M := M) g gm 2)‖ ^ 2) ≤
                (Cj * (1 + N)) ^ 2 ∧
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g 6 4 x
              ((pureTrace (I := I) (M := M) g gm 4).toSection x) ≤ Cp ^ 2) ∧
          (∑ j ∈ Finset.range 4,
            ‖CovariantGradient.iteratedCovGrad (I := I) g 6 4 j
              (pureTrace (I := I) (M := M) g gm 4)‖ ^ 2) ≤
                (Cj * (1 + N)) ^ 2 := by
  classical
  obtain ⟨rho, Cf, hrho, hCf, hfull⟩ :=
    exists_uniform_slotInsertEndoCc_metricComparisonEndomorphismField_bound (I := I) (M := M) hDim gBase hΛ
  obtain ⟨Ca2, hCa2, happ2⟩ :=
    operatorFieldComposition_h3_sup_uniform_bound (I := I) (M := M) gBase Λ 4 4 2
  obtain ⟨Ca4, hCa4, happ4⟩ :=
    operatorFieldComposition_h3_sup_uniform_bound (I := I) (M := M) gBase Λ 6 6 4
  let n : ℝ := Module.finrank ℝ E
  let vol : ℝ := volCompareC (E := E) Λ *
    ((riemannianVolumeMeasure (I := I) (M := M) gBase) Set.univ).toReal
  let D2 : ℝ := n ^ 8
  let D4 : ℝ := n ^ 10
  let W3 : ℝ := n ^ 3 * (n ^ 2 * (1 / (1 - (1 / 3 : ℝ))) ^ 2)
  let W5 : ℝ := n ^ 5 * (n ^ 2 * (1 / (1 - (1 / 3 : ℝ))) ^ 2)
  let Kp : ℝ := max (D2 * W3) (D4 * W5)
  let K2 : ℝ := Ca2 * (W3 * (D2 * vol) + D2 * (n ^ 2 * Cf ^ 2))
  let K4 : ℝ := Ca4 * (W5 * (D4 * vol) + D4 * (n ^ 4 * Cf ^ 2))
  let Kj : ℝ := max K2 K4
  have hn : 0 ≤ n := by dsimp only [n]; positivity
  have hvol : 0 ≤ vol := by dsimp only [vol, volCompareC]; positivity
  have hD2 : 0 ≤ D2 := by dsimp only [D2]; positivity
  have hD4 : 0 ≤ D4 := by dsimp only [D4]; positivity
  have hW3 : 0 ≤ W3 := by dsimp only [W3]; positivity
  have hW5 : 0 ≤ W5 := by dsimp only [W5]; positivity
  have hKp : 0 ≤ Kp := le_trans (mul_nonneg hD2 hW3) (le_max_left _ _)
  have hK2 : 0 ≤ K2 := by dsimp only [K2]; positivity
  have hK4 : 0 ≤ K4 := by dsimp only [K4]; positivity
  have hKj : 0 ≤ Kj := le_trans hK2 (le_max_left _ _)
  refine ⟨rho, Real.sqrt Kp, Real.sqrt Kj, hrho,
    Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_⟩
  intro g hEq hjet P gm delta hdelta_le hdelta0 hP hP2 htie
  let N : ℝ := ‖CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) P‖
  have hN : 0 ≤ N := norm_nonneg _
  obtain ⟨hfullPt, hfullJet⟩ := hfull g hEq hjet P gm hP2 htie
  let F := metricComparisonEndomorphismField (I := I) (M := M) g gm
  let S3 : SmoothCcTensor g 4 4 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 3 F
  let S5 : SmoothCcTensor g 6 6 :=
    Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 5 F
  let Tr2 : SmoothCcTensor g 4 2 :=
    DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g 2
  let Tr4 : SmoothCcTensor g 6 4 :=
    DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g 4
  have hvolg :
      ((riemannianVolumeMeasure (I := I) (M := M) g) Set.univ).toReal ≤ vol := by
    simpa only [vol] using
      (volumeReal_cross (I := I) (M := M) gBase g hEq).1
  have hTr2pt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 4 2 x
          (Tr2.toSection x) ≤ D2 := by
    intro x
    simpa only [Tr2, D2, n] using
      cometricTrace_riemannianFiberNormSq_p (I := I) (M := M) 2 g x
  have hTr4pt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 6 4 x
          (Tr4.toSection x) ≤ D4 := by
    intro x
    simpa only [Tr4, D4, n] using
      cometricTrace_riemannianFiberNormSq_p (I := I) (M := M) 4 g x
  have hTr2jet : (∑ j ∈ Finset.range 4,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 4 2 j Tr2‖ ^ 2) ≤ D2 * vol := by
    refine (double_trace_jet_four (I := I) (M := M) g 2).trans ?_
    exact mul_le_mul_of_nonneg_left hvolg hD2
  have hTr4jet : (∑ j ∈ Finset.range 4,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 6 4 j Tr4‖ ^ 2) ≤ D4 * vol := by
    refine (double_trace_jet_four (I := I) (M := M) g 4).trans ?_
    exact mul_le_mul_of_nonneg_left hvolg hD4
  have hS3pt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 4 4 x
          (S3.toSection x) ≤ W3 := by
    intro x
    simpa only [S3, F, W3, n] using
      riemannianFiberNormSq_iteratedCovGrad_endoSlotZeroCcTensor_metricComparisonEndomorphismField_le (I := I) (M := M) g gm P htie
        hdelta_le hdelta0 hP 3 x
  have hS5pt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 6 6 x
          (S5.toSection x) ≤ W5 := by
    intro x
    simpa only [S5, F, W5, n] using
      riemannianFiberNormSq_iteratedCovGrad_endoSlotZeroCcTensor_metricComparisonEndomorphismField_le (I := I) (M := M) g gm P htie
        hdelta_le hdelta0 hP 5 x
  have hS3jet : (∑ j ∈ Finset.range 4,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 4 4 j S3‖ ^ 2) ≤
        n ^ 2 * (Cf * (1 + N)) ^ 2 := by
    refine (endo_slot_three_jet (I := I) (M := M) g F 4).trans ?_
    exact mul_le_mul_of_nonneg_left (by simpa only [F, N] using hfullJet)
      (sq_nonneg n)
  have hS5jet : (∑ j ∈ Finset.range 4,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 6 6 j S5‖ ^ 2) ≤
        n ^ 4 * (Cf * (1 + N)) ^ 2 := by
    refine (endo_slot_five_jet (I := I) (M := M) g F 4).trans ?_
    exact mul_le_mul_of_nonneg_left (by simpa only [F, N] using hfullJet)
      (by positivity)
  have hcomp2 (x : M) :
      riemannianFiberNormSq (I := I) (M := M) g 4 2 x
          ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g 4 4 2 Tr2 S3).toSection x) ≤
        riemannianFiberNormSq (I := I) (M := M) g 4 2 x (Tr2.toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g 4 4 x (S3.toSection x) := by
    simpa only [OperatorField.operatorFieldComposition_toSection] using
      OperatorField.riemannianFiberNormSq_compRS_le_mul
        (I := I) (M := M) g 4 4 2 x (Tr2.toSection x) (S3.toSection x)
  have hcomp4 (x : M) :
      riemannianFiberNormSq (I := I) (M := M) g 6 4 x
          ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g 6 6 4 Tr4 S5).toSection x) ≤
        riemannianFiberNormSq (I := I) (M := M) g 6 4 x (Tr4.toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g 6 6 x (S5.toSection x) := by
    simpa only [OperatorField.operatorFieldComposition_toSection] using
      OperatorField.riemannianFiberNormSq_compRS_le_mul
        (I := I) (M := M) g 6 6 4 x (Tr4.toSection x) (S5.toSection x)
  have hp2pt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        ((pureTrace (I := I) (M := M) g gm 2).toSection x) ≤ Kp := by
    intro x
    rw [pureTrace, pureDoubleTraceField_eq_trace_fullRaised]
    calc
      _ ≤ riemannianFiberNormSq (I := I) (M := M) g 4 2 x (Tr2.toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g 4 4 x (S3.toSection x) :=
        hcomp2 x
      _ ≤ D2 * W3 := mul_le_mul (hTr2pt x) (hS3pt x)
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g 4 4 x _)
        hD2
      _ ≤ Kp := le_max_left _ _
  have hp4pt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 6 4 x
        ((pureTrace (I := I) (M := M) g gm 4).toSection x) ≤ Kp := by
    intro x
    rw [pureTrace, pureDoubleTraceField_eq_trace_fullRaised]
    calc
      _ ≤ riemannianFiberNormSq (I := I) (M := M) g 6 4 x (Tr4.toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g 6 6 x (S5.toSection x) :=
        hcomp4 x
      _ ≤ D4 * W5 := mul_le_mul (hTr4pt x) (hS5pt x)
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g 6 6 x _)
        hD4
      _ ≤ Kp := le_max_right _ _
  have happ2raw := happ2 g hEq Tr2 S3 (Real.sqrt D2) (Real.sqrt W3)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (fun x => by simpa only [Real.sq_sqrt hD2] using hTr2pt x)
    (fun x => by simpa only [Real.sq_sqrt hW3] using hS3pt x)
  have happ4raw := happ4 g hEq Tr4 S5 (Real.sqrt D4) (Real.sqrt W5)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (fun x => by simpa only [Real.sq_sqrt hD4] using hTr4pt x)
    (fun x => by simpa only [Real.sq_sqrt hW5] using hS5pt x)
  have hp2jet : (∑ j ∈ Finset.range 4,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 4 2 j
        (pureTrace (I := I) (M := M) g gm 2)‖ ^ 2) ≤
        K2 * (1 + N) ^ 2 := by
    rw [pureTrace, pureDoubleTraceField_eq_trace_fullRaised]
    refine happ2raw.trans ?_
    rw [Real.sq_sqrt hD2, Real.sq_sqrt hW3]
    have hone : 1 ≤ (1 + N) ^ 2 := by nlinarith only [hN, sq_nonneg N]
    calc
      Ca2 * (W3 * (∑ j ∈ Finset.range 4,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 4 2 j Tr2‖ ^ 2) +
          D2 * (∑ j ∈ Finset.range 4,
            ‖CovariantGradient.iteratedCovGrad (I := I) g 4 4 j S3‖ ^ 2)) ≤
        Ca2 * (W3 * (D2 * vol) + D2 *
          (n ^ 2 * (Cf * (1 + N)) ^ 2)) := by
            exact mul_le_mul_of_nonneg_left
              (add_le_add
                (mul_le_mul_of_nonneg_left hTr2jet hW3)
                (mul_le_mul_of_nonneg_left hS3jet hD2)) hCa2
      _ ≤ K2 * (1 + N) ^ 2 := by
        dsimp only [K2]
        conv_rhs => rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hCa2
        calc
          W3 * (D2 * vol) + D2 * (n ^ 2 * (Cf * (1 + N)) ^ 2) ≤
              (W3 * (D2 * vol)) * (1 + N) ^ 2 +
                D2 * (n ^ 2 * (Cf * (1 + N)) ^ 2) := by
            exact add_le_add
              (by simpa only [mul_one] using
                (mul_le_mul_of_nonneg_left hone
                  (mul_nonneg hW3 (mul_nonneg hD2 hvol)))) le_rfl
          _ = (W3 * (D2 * vol) + D2 * (n ^ 2 * Cf ^ 2)) *
              (1 + N) ^ 2 := by ring
  have hp4jet : (∑ j ∈ Finset.range 4,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 6 4 j
        (pureTrace (I := I) (M := M) g gm 4)‖ ^ 2) ≤
        K4 * (1 + N) ^ 2 := by
    rw [pureTrace, pureDoubleTraceField_eq_trace_fullRaised]
    refine happ4raw.trans ?_
    rw [Real.sq_sqrt hD4, Real.sq_sqrt hW5]
    have hone : 1 ≤ (1 + N) ^ 2 := by nlinarith only [hN, sq_nonneg N]
    calc
      Ca4 * (W5 * (∑ j ∈ Finset.range 4,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 6 4 j Tr4‖ ^ 2) +
          D4 * (∑ j ∈ Finset.range 4,
            ‖CovariantGradient.iteratedCovGrad (I := I) g 6 6 j S5‖ ^ 2)) ≤
        Ca4 * (W5 * (D4 * vol) + D4 *
          (n ^ 4 * (Cf * (1 + N)) ^ 2)) := by
            exact mul_le_mul_of_nonneg_left
              (add_le_add
                (mul_le_mul_of_nonneg_left hTr4jet hW5)
                (mul_le_mul_of_nonneg_left hS5jet hD4)) hCa4
      _ ≤ K4 * (1 + N) ^ 2 := by
        dsimp only [K4]
        conv_rhs => rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hCa4
        calc
          W5 * (D4 * vol) + D4 * (n ^ 4 * (Cf * (1 + N)) ^ 2) ≤
              (W5 * (D4 * vol)) * (1 + N) ^ 2 +
                D4 * (n ^ 4 * (Cf * (1 + N)) ^ 2) := by
            exact add_le_add
              (by simpa only [mul_one] using
                (mul_le_mul_of_nonneg_left hone
                  (mul_nonneg hW5 (mul_nonneg hD4 hvol)))) le_rfl
          _ = (W5 * (D4 * vol) + D4 * (n ^ 4 * Cf ^ 2)) *
              (1 + N) ^ 2 := by ring
  dsimp only
  refine ⟨?_, ?_⟩
  · intro x
    rw [Real.sq_sqrt hKp]
    exact hp2pt x
  · refine ⟨?_, ?_⟩
    · have hle : K2 ≤ Kj := le_max_left _ _
      calc
        _ ≤ K2 * (1 + N) ^ 2 := hp2jet
        _ ≤ Kj * (1 + N) ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        _ = (Real.sqrt Kj * (1 + N)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hKj]
    · refine ⟨?_, ?_⟩
      · intro x
        rw [Real.sq_sqrt hKp]
        exact hp4pt x
      · have hle : K4 ≤ Kj := le_max_right _ _
        calc
          _ ≤ K4 * (1 + N) ^ 2 := hp4jet
          _ ≤ Kj * (1 + N) ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
          _ = (Real.sqrt Kj * (1 + N)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hKj]

end Spectral
end Analysis
end DifferentialGeometry

end
