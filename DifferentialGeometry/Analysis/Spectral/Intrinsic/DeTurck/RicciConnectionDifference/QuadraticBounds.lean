module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.LowOrderDecomposition
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.FibreBounds.SectionComparison

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise tensorInnerPointwise_sq_le_mul)

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory DifferentialGeometry.Geometry.TensorField
open scoped BigOperators Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderZero
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace Real E

private local instance aaTensorRSModelNormedAddCommGroup (r s : ℕ) :
    NormedAddCommGroup (TensorRSModel r s ℝ E) :=
  DifferentialGeometry.Geometry.TensorField.tensorRSModelNormedAddCommGroup r s

private local instance aaTensorRSModelNormedSpace (r s : ℕ) :
    NormedSpace ℝ (TensorRSModel r s ℝ E) :=
  DifferentialGeometry.Geometry.TensorField.tensorRSModelNormedSpace r s

private local instance aaTensorRSTotalSpaceTopology (r s : ℕ) :
    TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x)) :=
  DifferentialGeometry.Geometry.TensorField.tensorRSBundleTopology r s

private local instance aaTensorRSFiberBundle (r s : ℕ) :
    FiberBundle (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x) :=
  DifferentialGeometry.Geometry.TensorField.tensorRSBundleFiber r s

private local instance aaTensorRSNormedAddCommGroupOfRiemannianBundle
    (r s : ℕ) [Bundle.RiemannianBundle (fun y : M => TensorRSSpace r s I y)] (x : M) :
    NormedAddCommGroup (TensorRSSpace r s I x) :=
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
    (E := fun y : M => TensorRSSpace r s I y) x

private def aaPerm3201 : Equiv.Perm (Fin 4) :=
  ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩

private def aaPerm2301 : Equiv.Perm (Fin 4) :=
  ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

private def aaPerm3102 : Equiv.Perm (Fin 4) :=
  ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩

private def aaPerm1302 : Equiv.Perm (Fin 4) :=
  ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩

private def aaPerm1203 : Equiv.Perm (Fin 4) :=
  ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩

private def aaPerm2103 : Equiv.Perm (Fin 4) :=
  ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩

private def aaPerm102 : Equiv.Perm (Fin 3) :=
  ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩

private def aaPerm120 : Equiv.Perm (Fin 3) :=
  ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

private def aaQuad0 (g gm : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 2 4 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 4 4
      (permCoeff (I := I) (M := M) g aaPerm3201)
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 4
      (RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm)
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 3
        (permCoeff (I := I) (M := M) g aaPerm102)
        (connectionDifferenceContrInsertionInnerField (I := I) g gm)))

private def aaQuad1 (g gm : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 2 4 :=
  DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 4 4
      (permCoeff (I := I) (M := M) g aaPerm2301)
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 4
        (RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm)
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 3
          (permCoeff (I := I) (M := M) g aaPerm102)
          (connectionDifferenceContrInsertionInnerField (I := I) g gm))))
    innerContractionSwapPerm

private def aaQuad2 (g gm : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 2 4 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 4 4
      (permCoeff (I := I) (M := M) g aaPerm3102)
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 4
      (RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm)
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 3
        (permCoeff (I := I) (M := M) g aaPerm120)
        (connectionDifferenceContrInsertionInnerField (I := I) g gm)))

private def aaQuad3 (g gm : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 2 4 :=
  DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 4 4
      (permCoeff (I := I) (M := M) g aaPerm1302)
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 4
        (RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm)
        (connectionDifferenceContrInsertionInnerField (I := I) g gm)))
    innerContractionSwapPerm

private def aaQuad4 (g gm : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 2 4 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 4 4
      (permCoeff (I := I) (M := M) g aaPerm1203)
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 4
      (RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm)
      (connectionDifferenceContrInsertionInnerField (I := I) g gm))

private def aaQuad5 (g gm : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 2 4 :=
  DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g 2 4
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 4 4
      (permCoeff (I := I) (M := M) g aaPerm2103)
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 4
        (RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm)
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 3
          (permCoeff (I := I) (M := M) g aaPerm120)
          (connectionDifferenceContrInsertionInnerField (I := I) g gm))))
    innerContractionSwapPerm

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [SigmaCompactSpace M] in
private theorem aaKer_split (g gm : SmoothRiemannianMetric I M) :
    ricciConnectionDifferenceQuadraticKernel (I := I) (M := M) g gm =
      aaQuad0 (I := I) (M := M) g gm +
        aaQuad1 (I := I) (M := M) g gm +
        aaQuad2 (I := I) (M := M) g gm +
        aaQuad3 (I := I) (M := M) g gm +
        aaQuad4 (I := I) (M := M) g gm +
        aaQuad5 (I := I) (M := M) g gm := rfl

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem aa_out_riemannianFiberNormSq
    (g : SmoothRiemannianMetric I M) {r d : Nat}
    (rho : Equiv.Perm (Fin d)) (Q : SmoothCcTensor g r d) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g r d x
        ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g r d d
          (permCoeff (I := I) (M := M) g rho) Q).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g r d x
        (Q.toSection x) := by
  have h := riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr
    (I := I) (M := M) g r d rho Q
    (OperatorField.ccOperatorFieldComp (I := I) (M := M) g r d d
      (permCoeff (I := I) (M := M) g rho) Q)
    (fun y q => by
      have hy : (show Tensor0SSpace r I y →L[Real] Tensor0SSpace d I y from
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g r d d
            (permCoeff (I := I) (M := M) g rho) Q).toSection y) q =
        Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM (I := I) rho y
          ((show Tensor0SSpace r I y →L[Real] Tensor0SSpace d I y from
            Q.toSection y) q) := rfl
      rw [hy, Parabolic.RicciLinearization.ConnectionDifference.slotPermCLM_apply, Tensor0SSpace.toModel_ofModel]) 0 x
  simpa only [CovariantGradient.iteratedCovGrad_zero, Nat.add_zero] using h

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem aa_in_riemannianFiberNormSq
    (g : SmoothRiemannianMetric I M) {r s : Nat}
    (Q : SmoothCcTensor g r s) (rho : Equiv.Perm (Fin r)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g r s x
        ((DifferentialGeometry.Geometry.Operator.Tensor.reindexCoefficientInputSlots (I := I) (M := M) g r s Q rho).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g r s x
        (Q.toSection x) := by
  simpa only [CovariantGradient.iteratedCovGrad_zero, Nat.add_zero] using
    riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq
      (I := I) (M := M) g r s Q rho 0 x

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem aa_inner_le
    (g gm : SmoothRiemannianMetric I M) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 2 3 x
        ((connectionDifferenceContrInsertionInnerField (I := I) g gm).toSection x) ≤
      (Module.finrank Real E : Real) *
        riemannianFiberNormSq (I := I) (M := M) g 1 2 x
          ((ConnectionDifference.connectionDifferenceSection (I := I) gm g).toSection x) := by
  let A := ConnectionDifference.connectionDifferenceSection (I := I) gm g
  have h0 :
      riemannianFiberNormSq (I := I) (M := M) g 2 3 x
          ((connectionDifferenceContrInsertionInnerField (I := I) g gm).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g 2 3 x
          ((OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2 A).toSection x) := by
    rw [connectionDifferenceContrInsertionInnerField_eq_reindex_slotExtend
      (I := I) (M := M) g gm]
    exact aa_in_riemannianFiberNormSq (I := I) (M := M) g
      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2 A) innerContractionSwapPerm x
  rw [h0]
  simpa only [A, CovariantGradient.iteratedCovGrad_zero, Nat.add_zero] using
    riemannianFiberNormSq_iteratedCovGrad_slotExtend_le
      (I := I) (M := M) g 1 2 A 0 x

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem riemannianFiberNormSq_connectionDifferenceContravariantInsertionField_le
    (g gm : SmoothRiemannianMetric I M) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 3 4 x
        ((RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm).toSection x) ≤
      (Module.finrank Real E : Real) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g 1 2 x
          ((ConnectionDifference.connectionDifferenceSection (I := I) gm g).toSection x) := by
  let A := ConnectionDifference.connectionDifferenceSection (I := I) gm g
  let B := OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 2 A
  have h0 :
      riemannianFiberNormSq (I := I) (M := M) g 3 4 x
          ((RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g 3 4 x
          ((OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 2 3 B).toSection x) := by
    rw [RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField_eq_reindex_slotExtend_two
      (I := I) (M := M) g gm]
    exact aa_in_riemannianFiberNormSq (I := I) (M := M) g
      (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 2 3 B)
        RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation x
  have hout := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le
    (I := I) (M := M) g 2 3 B 0 x
  have hin := riemannianFiberNormSq_iteratedCovGrad_slotExtend_le
    (I := I) (M := M) g 1 2 A 0 x
  simp only [CovariantGradient.iteratedCovGrad_zero, Nat.add_zero] at hout hin
  rw [h0]
  calc
    _ ≤ (Module.finrank Real E : Real) *
        riemannianFiberNormSq (I := I) (M := M) g 2 3 x
          (B.toSection x) := hout
    _ ≤ (Module.finrank Real E : Real) *
        ((Module.finrank Real E : Real) *
          riemannianFiberNormSq (I := I) (M := M) g 1 2 x
            (A.toSection x)) :=
      mul_le_mul_of_nonneg_left hin (Nat.cast_nonneg (Module.finrank Real E))
    _ = (Module.finrank Real E : Real) ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g 1 2 x
          ((ConnectionDifference.connectionDifferenceSection (I := I) gm g).toSection x) := by
      simp only [A]
      ring

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem aa_mid_le
    (g gm : SmoothRiemannianMetric I M)
    (Q : SmoothCcTensor g 2 3)
    (hQ : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 2 3 x
          (Q.toSection x) ≤
        (Module.finrank Real E : Real) *
          riemannianFiberNormSq (I := I) (M := M) g 1 2 x
            ((ConnectionDifference.connectionDifferenceSection (I := I) gm g).toSection x))
    (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 2 4 x
        ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 4
          (RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm) Q).toSection x) ≤
      (Module.finrank Real E : Real) ^ 3 *
        riemannianFiberNormSq (I := I) (M := M) g 1 2 x
            ((ConnectionDifference.connectionDifferenceSection (I := I) gm g).toSection x) ^ 2 := by
  let d : Real := Module.finrank Real E
  let A : Real := riemannianFiberNormSq (I := I) (M := M) g 1 2 x
    ((ConnectionDifference.connectionDifferenceSection (I := I) gm g).toSection x)
  have hA0 : 0 ≤ A := riemannianFiberNormSq_nonneg
    (I := I) (M := M) g 1 2 x _
  have hout : riemannianFiberNormSq (I := I) (M := M) g 3 4 x
      ((RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm).toSection x) ≤
      d ^ 2 * A := by
    simpa only [d, A] using riemannianFiberNormSq_connectionDifferenceContravariantInsertionField_le (I := I) (M := M) g gm x
  have hin : riemannianFiberNormSq (I := I) (M := M) g 2 3 x
      (Q.toSection x) ≤ d * A := by
    simpa only [d, A] using hQ x
  rw [OperatorField.operatorFieldComposition_toSection]
  calc
    _ ≤ riemannianFiberNormSq (I := I) (M := M) g 3 4 x
          ((RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm).toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g 2 3 x
          (Q.toSection x) :=
      OperatorField.riemannianFiberNormSq_compRS_le_mul
        (I := I) (M := M) g 2 3 4 x _ _
    _ ≤ (d ^ 2 * A) * (d * A) :=
      mul_le_mul hout hin
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g 2 3 x _)
        (mul_nonneg (sq_nonneg d) hA0)
    _ = (Module.finrank Real E : Real) ^ 3 *
        riemannianFiberNormSq (I := I) (M := M) g 1 2 x
            ((ConnectionDifference.connectionDifferenceSection (I := I) gm g).toSection x) ^ 2 := by
      simp only [d, A]
      ring

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem aa_quad_le
    (g gm : SmoothRiemannianMetric I M)
    (rho : Equiv.Perm (Fin 3)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 2 4 x
        ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 4
          (RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm)
          (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 3
            (permCoeff (I := I) (M := M) g rho)
            (connectionDifferenceContrInsertionInnerField (I := I) g gm))).toSection x) ≤
      (Module.finrank Real E : Real) ^ 3 *
        riemannianFiberNormSq (I := I) (M := M) g 1 2 x
            ((ConnectionDifference.connectionDifferenceSection (I := I) gm g).toSection x) ^ 2 := by
  apply aa_mid_le (I := I) (M := M) g gm _ _ x
  intro y
  rw [aa_out_riemannianFiberNormSq (I := I) (M := M) g rho
    (connectionDifferenceContrInsertionInnerField (I := I) g gm) y]
  exact aa_inner_le (I := I) (M := M) g gm y

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem ricciConnectionDifferenceQuadraticKernel_fiberNormSq_le
    (g gm : SmoothRiemannianMetric I M) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g 2 4 x
        ((ricciConnectionDifferenceQuadraticKernel (I := I) (M := M) g gm).toSection x) ≤
      94 * (Module.finrank Real E : Real) ^ 3 *
        riemannianFiberNormSq (I := I) (M := M) g 1 2 x
            ((ConnectionDifference.connectionDifferenceSection (I := I) gm g).toSection x) ^ 2 := by
  let Q : Real := (Module.finrank Real E : Real) ^ 3 *
    riemannianFiberNormSq (I := I) (M := M) g 1 2 x
      ((ConnectionDifference.connectionDifferenceSection (I := I) gm g).toSection x) ^ 2
  let A0 := (aaQuad0 (I := I) (M := M) g gm).toSection x
  let A1 := (aaQuad1 (I := I) (M := M) g gm).toSection x
  let A2 := (aaQuad2 (I := I) (M := M) g gm).toSection x
  let A3 := (aaQuad3 (I := I) (M := M) g gm).toSection x
  let A4 := (aaQuad4 (I := I) (M := M) g gm).toSection x
  let A5 := (aaQuad5 (I := I) (M := M) g gm).toSection x
  have hplain := aa_mid_le (I := I) (M := M) g gm
    (connectionDifferenceContrInsertionInnerField (I := I) g gm)
    (aa_inner_le (I := I) (M := M) g gm) x
  have h0 : riemannianFiberNormSq (I := I) (M := M) g 2 4 x A0 ≤ Q := by
    rw [show riemannianFiberNormSq (I := I) (M := M) g 2 4 x A0 =
        riemannianFiberNormSq (I := I) (M := M) g 2 4 x
          ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 4
            (RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm)
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 3
              (permCoeff (I := I) (M := M) g aaPerm102)
              (connectionDifferenceContrInsertionInnerField (I := I) g gm))).toSection x) by
          exact aa_out_riemannianFiberNormSq (I := I) (M := M) g aaPerm3201 _ x]
    simpa only [Q] using aa_quad_le (I := I) (M := M) g gm aaPerm102 x
  have h1 : riemannianFiberNormSq (I := I) (M := M) g 2 4 x A1 ≤ Q := by
    rw [show riemannianFiberNormSq (I := I) (M := M) g 2 4 x A1 =
        riemannianFiberNormSq (I := I) (M := M) g 2 4 x
          ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 4 4
            (permCoeff (I := I) (M := M) g aaPerm2301)
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 4
              (RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm)
              (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 3
                (permCoeff (I := I) (M := M) g aaPerm102)
                (connectionDifferenceContrInsertionInnerField (I := I) g gm)))).toSection x) by
          exact aa_in_riemannianFiberNormSq (I := I) (M := M) g _
            innerContractionSwapPerm x]
    rw [aa_out_riemannianFiberNormSq (I := I) (M := M) g aaPerm2301]
    simpa only [Q] using aa_quad_le (I := I) (M := M) g gm aaPerm102 x
  have h2 : riemannianFiberNormSq (I := I) (M := M) g 2 4 x A2 ≤ Q := by
    rw [show riemannianFiberNormSq (I := I) (M := M) g 2 4 x A2 =
        riemannianFiberNormSq (I := I) (M := M) g 2 4 x
          ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 4
            (RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm)
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 3
              (permCoeff (I := I) (M := M) g aaPerm120)
              (connectionDifferenceContrInsertionInnerField (I := I) g gm))).toSection x) by
          exact aa_out_riemannianFiberNormSq (I := I) (M := M) g aaPerm3102 _ x]
    simpa only [Q] using aa_quad_le (I := I) (M := M) g gm aaPerm120 x
  have h3 : riemannianFiberNormSq (I := I) (M := M) g 2 4 x A3 ≤ Q := by
    rw [show riemannianFiberNormSq (I := I) (M := M) g 2 4 x A3 =
        riemannianFiberNormSq (I := I) (M := M) g 2 4 x
          ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 4 4
            (permCoeff (I := I) (M := M) g aaPerm1302)
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 4
              (RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm)
              (connectionDifferenceContrInsertionInnerField (I := I) g gm))).toSection x) by
          exact aa_in_riemannianFiberNormSq (I := I) (M := M) g _
            innerContractionSwapPerm x]
    rw [aa_out_riemannianFiberNormSq (I := I) (M := M) g aaPerm1302]
    simpa only [Q] using hplain
  have h4 : riemannianFiberNormSq (I := I) (M := M) g 2 4 x A4 ≤ Q := by
    rw [show riemannianFiberNormSq (I := I) (M := M) g 2 4 x A4 =
        riemannianFiberNormSq (I := I) (M := M) g 2 4 x
          ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 4
            (RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm)
            (connectionDifferenceContrInsertionInnerField (I := I) g gm)).toSection x) by
          exact aa_out_riemannianFiberNormSq (I := I) (M := M) g aaPerm1203 _ x]
    simpa only [Q] using hplain
  have h5 : riemannianFiberNormSq (I := I) (M := M) g 2 4 x A5 ≤ Q := by
    rw [show riemannianFiberNormSq (I := I) (M := M) g 2 4 x A5 =
        riemannianFiberNormSq (I := I) (M := M) g 2 4 x
          ((OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 4 4
            (permCoeff (I := I) (M := M) g aaPerm2103)
            (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 4
              (RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceContravariantInsertionField (I := I) g gm)
              (OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 3 3
                (permCoeff (I := I) (M := M) g aaPerm120)
                (connectionDifferenceContrInsertionInnerField (I := I) g gm)))).toSection x) by
          exact aa_in_riemannianFiberNormSq (I := I) (M := M) g _
            innerContractionSwapPerm x]
    rw [aa_out_riemannianFiberNormSq (I := I) (M := M) g aaPerm2103]
    simpa only [Q] using aa_quad_le (I := I) (M := M) g gm aaPerm120 x
  have h01 := riemannianFiberNormSq_add_le
    (I := I) (M := M) g 2 4 x A0 A1
  have h012 := riemannianFiberNormSq_add_le
    (I := I) (M := M) g 2 4 x (A0 + A1) A2
  have h0123 := riemannianFiberNormSq_add_le
    (I := I) (M := M) g 2 4 x (A0 + A1 + A2) A3
  have h01234 := riemannianFiberNormSq_add_le
    (I := I) (M := M) g 2 4 x (A0 + A1 + A2 + A3) A4
  have h012345 := riemannianFiberNormSq_add_le
    (I := I) (M := M) g 2 4 x (A0 + A1 + A2 + A3 + A4) A5
  have hsum : riemannianFiberNormSq (I := I) (M := M) g 2 4 x
      (A0 + A1 + A2 + A3 + A4 + A5) ≤ 94 * Q := by
    have h01' : riemannianFiberNormSq (I := I) (M := M) g 2 4 x
        (A0 + A1) ≤ 4 * Q := by linarith only [h01, h0, h1]
    have h012' : riemannianFiberNormSq (I := I) (M := M) g 2 4 x
        (A0 + A1 + A2) ≤ 10 * Q := by linarith only [h012, h01', h2]
    have h0123' : riemannianFiberNormSq (I := I) (M := M) g 2 4 x
        (A0 + A1 + A2 + A3) ≤ 22 * Q := by linarith only [h0123, h012', h3]
    have h01234' : riemannianFiberNormSq (I := I) (M := M) g 2 4 x
        (A0 + A1 + A2 + A3 + A4) ≤ 46 * Q := by linarith only [h01234, h0123', h4]
    linarith only [h012345, h01234', h5]
  rw [aaKer_split (I := I) (M := M) g gm]
  change riemannianFiberNormSq (I := I) (M := M) g 2 4 x
      (A0 + A1 + A2 + A3 + A4 + A5) ≤ _
  simpa only [Q, mul_assoc] using hsum

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [I.Boundaryless] in
theorem ricciConnectionDifferenceQuadraticCoefficient_fiberNormSq_le (g : SmoothRiemannianMetric I M) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ (gm : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
        (_htie : ∀ (y : M) (u v : TangentSpace I y),
          gm.inner y u v = g.inner y u v +
            ccTensorBilinSymm (I := I) g P y u v)
        {delta : Real}, delta ≤ 1 / 2 → 0 ≤ delta →
        DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) delta →
        ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 2 2 x
              ((ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gm).toSection x) ≤
            C ^ 2 *
              riemannianFiberNormSq (I := I) (M := M) g 0 3 x
                ((CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 P).toSection x) ^ 2 := by
  classical
  obtain ⟨Ct, hCt0, htrace⟩ :=
    ricciCometricFourTraceCoefficient_fiberNormSq_jet_le_antidiagonalTupleGridSum
      (I := I) (M := M) g (show (1 / 2 : Real) < 1 by norm_num)
  obtain ⟨Ca, hCa0, hconn⟩ :=
    Tensor.CovGrad.ConnectionDifference.FibreBounds.connectionDifferenceSection_riemannianFiberNormSq_le_iteratedCovGrad_of_lt_one
      (I := I) (M := M) g (δ₀ := 1 / 2)
        (show (1 / 2 : Real) < 1 by norm_num)
  let d : Real := Module.finrank Real E
  let K : Real := Ct 0 * (94 * d ^ 3 * Ca ^ 4)
  have hK0 : 0 ≤ K := by
    dsimp only [K, d]
    exact mul_nonneg (hCt0 0)
      (mul_nonneg (mul_nonneg (by norm_num)
        (pow_nonneg (Nat.cast_nonneg (Module.finrank Real E)) 3)) (pow_nonneg hCa0 4))
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, ?_⟩
  intro gm P htie delta hdelta hdelta0 hPbound x
  let instTens : Bundle.RiemannianBundle
      (fun y : M => TensorRSSpace 0 3 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g 0 3
  let P1 : Real := riemannianFiberNormSq (I := I) (M := M) g 0 3 x
    ((CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 P).toSection x)
  let Ac : Real := riemannianFiberNormSq (I := I) (M := M) g 1 2 x
    ((ConnectionDifference.connectionDifferenceSection (I := I) gm g).toSection x)
  let Kr : Real := riemannianFiberNormSq (I := I) (M := M) g 2 4 x
    ((ricciConnectionDifferenceQuadraticKernel (I := I) (M := M) g gm).toSection x)
  let Tr : Real := riemannianFiberNormSq (I := I) (M := M) g 4 2 x
    ((RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient (I := I) g gm).toSection x)
  have hP10 : 0 ≤ P1 := riemannianFiberNormSq_nonneg
    (I := I) (M := M) g 0 3 x _
  have hAc0 : 0 ≤ Ac := riemannianFiberNormSq_nonneg
    (I := I) (M := M) g 1 2 x _
  have hAc : Ac ≤ Ca ^ 2 * P1 := by
    have hraw := hconn gm P hdelta hdelta0 htie hPbound x
    calc
      Ac ≤ Ca ^ 2 *
          ‖((CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 P).toSection x :
            TensorRSSpace 0 3 I x)‖ ^ 2 := by
        simpa only [Ac] using hraw
      _ = Ca ^ 2 * P1 := by
        have hn := riemannianFiberNormSq_eq_bundle_norm_sq
          (I := I) (M := M) g 0 3 x
          ((CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 P).toSection x)
        exact congrArg (fun z : Real => Ca ^ 2 * z) hn.symm
  have hAcSq : Ac ^ 2 ≤ (Ca ^ 2 * P1) ^ 2 :=
    (sq_le_sq₀ hAc0 (mul_nonneg (sq_nonneg Ca) hP10)).2 hAc
  have hKr : Kr ≤ 94 * d ^ 3 * Ac ^ 2 := by
    simpa only [Kr, Ac, d, mul_assoc] using
      ricciConnectionDifferenceQuadraticKernel_fiberNormSq_le (I := I) (M := M) g gm x
  have hTr : Tr ≤ Ct 0 := by
    have hraw := htrace gm P htie hdelta hdelta0 hPbound 0 x
    simpa only [Tr, CovariantGradient.iteratedCovGrad_zero, Nat.zero_add, Nat.add_zero,
      Finset.sum_range_one, Combinatorics.compositionGrid_zero,
      mul_one] using hraw
  have hcomp := OperatorField.riemannianFiberNormSq_compRS_le_mul
    (I := I) (M := M) g 2 4 2 x
    ((RicciDeTurck.ConnectionDifference.OrderOne.ricciCometricFourTraceCoefficient (I := I) g gm).toSection x)
    ((ricciConnectionDifferenceQuadraticKernel (I := I) (M := M) g gm).toSection x)
  rw [ricciConnectionDifferenceQuadraticTerm, OperatorField.operatorFieldComposition_toSection]
  calc
    _ ≤ Tr * Kr := by simpa only [Tr, Kr] using hcomp
    _ ≤ Tr * (94 * d ^ 3 * Ac ^ 2) :=
      mul_le_mul_of_nonneg_left hKr
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g 4 2 x _)
    _ ≤ (Ct 0) * (94 * d ^ 3 * Ac ^ 2) := by
      exact mul_le_mul_of_nonneg_right hTr
        (mul_nonneg (mul_nonneg (by norm_num)
          (pow_nonneg (Nat.cast_nonneg (Module.finrank Real E)) 3)) (sq_nonneg Ac))
    _ ≤ (Ct 0) * (94 * d ^ 3 * (Ca ^ 2 * P1) ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hAcSq
          (mul_nonneg (by norm_num)
            (pow_nonneg (Nat.cast_nonneg (Module.finrank Real E)) 3))) (hCt0 0)
    _ = K * P1 ^ 2 := by
      simp only [K]
      ring
    _ = (Real.sqrt K) ^ 2 * P1 ^ 2 := by rw [Real.sq_sqrt hK0]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [I.Boundaryless] in
private theorem aa_pair_point
    (g : SmoothRiemannianMetric I M)
    (W : SmoothCcTensor g 0 2) (F : SmoothCcTensor g 2 2)
    {C delta : Real} (hC0 : 0 ≤ C)
    (hW : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (W.toSection x) ≤
        (Module.finrank Real E : Real) ^ 2 * delta ^ 2)
    (hF : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 2 2 x
          (F.toSection x) ≤
        C ^ 2 *
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x
            ((CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W).toSection x) ^ 2)
    (x : M) :
    |tensorInnerPointwise (I := I) (M := M) g 0 2 x
        (W.toFun x)
        ((OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 F W).toFun x)| ≤
      (Module.finrank Real E : Real) ^ 2 * C * delta ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          ((CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W).toSection x) := by
  classical
  let S := W.toSection x
  let U := (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 F W).toSection x
  let d : Real := Module.finrank Real E
  let p : Real := riemannianFiberNormSq (I := I) (M := M) g 0 2 x S
  let q : Real := riemannianFiberNormSq (I := I) (M := M) g 0 3 x
    ((CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W).toSection x)
  let B : Real := d ^ 2 * delta ^ 2
  let R : Real := C ^ 2 * q ^ 2
  have hp0 : 0 ≤ p := riemannianFiberNormSq_nonneg
    (I := I) (M := M) g 0 2 x S
  have hq0 : 0 ≤ q := riemannianFiberNormSq_nonneg
    (I := I) (M := M) g 0 3 x _
  have hB0 : 0 ≤ B := by dsimp only [B]; exact mul_nonneg (sq_nonneg d) (sq_nonneg delta)
  have hR0 : 0 ≤ R := by dsimp only [R]; exact mul_nonneg (sq_nonneg C) (sq_nonneg q)
  have hp : p ≤ B := by simpa only [p, B, S, d] using hW x
  have hU : riemannianFiberNormSq (I := I) (M := M) g 0 2 x U ≤ R * p := by
    have happ : riemannianFiberNormSq (I := I) (M := M) g 0 2 x U ≤
        riemannianFiberNormSq (I := I) (M := M) g 2 2 x
          (F.toSection x) * p := by
      dsimp only [U, p]
      rw [OperatorField.Defs.Spectral.operatorFieldApplication_toSection]
      exact FunctionalAnalysis.TensorField.riemannianFiberNormSq_comp_le_mul
        (I := I) (M := M) g 2 2 x _ _
    calc
      _ ≤ riemannianFiberNormSq (I := I) (M := M) g 2 2 x
          (F.toSection x) * p := happ
      _ ≤ (C ^ 2 * q ^ 2) * p :=
        mul_le_mul_of_nonneg_right (by simpa only [q] using hF x) hp0
      _ = R * p := by rfl
  have hcs := tensorInnerPointwise_sq_le_mul
    (I := I) (M := M) g 0 2 x
      (TensorRSSpace.toModel S) (TensorRSSpace.toModel U)
  have hcs' :
      (tensorInnerPointwise (I := I) (M := M) g 0 2 x
        (TensorRSSpace.toModel S) (TensorRSSpace.toModel U)) ^ 2 ≤
          p * riemannianFiberNormSq (I := I) (M := M) g 0 2 x U := by
    simpa only [p, riemannianFiberNormSq_eq_tensorInnerPointwise] using hcs
  have hprod : p * riemannianFiberNormSq (I := I) (M := M) g 0 2 x U ≤
      (d ^ 2 * C * delta ^ 2 * q) ^ 2 := by
    calc
      _ ≤ p * (R * p) := mul_le_mul_of_nonneg_left hU hp0
      _ ≤ B * (R * B) :=
        mul_le_mul hp (mul_le_mul_of_nonneg_left hp hR0)
          (mul_nonneg hR0 hp0) hB0
      _ = (d ^ 2 * C * delta ^ 2 * q) ^ 2 := by
        simp only [B, R]
        ring
  have hsq := hcs'.trans hprod
  have hrhs0 : 0 ≤ d ^ 2 * C * delta ^ 2 * q :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg d) hC0) (sq_nonneg delta)) hq0
  change |tensorInnerPointwise (I := I) (M := M) g 0 2 x
      (TensorRSSpace.toModel S) (TensorRSSpace.toModel U)| ≤
    d ^ 2 * C * delta ^ 2 * q
  exact (sq_le_sq₀ (abs_nonneg _) hrhs0).mp
    (by simpa only [sq_abs] using hsq)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma metricCauchySchwarzBound_ccTensorBilinSymm_mono
    (g : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2)
    {a b : Real} (hab : a ≤ b)
    (ha : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g W) a) :
    DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g W) b := by
  intro x u v
  exact (ha x u v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _))

private lemma aa_pairing_budget {a b eta q : Real}
    (habs : |a| ≤ b * q) (hsmall : 2 * b ≤ eta) (hq : 0 ≤ q) :
    (-2 : Real) * a ≤ eta * q := by
  calc
    (-2 : Real) * a = 2 * (-a) := by ring
    _ ≤ 2 * |a| := mul_le_mul_of_nonneg_left (neg_le_abs a) (by norm_num)
    _ ≤ 2 * (b * q) := mul_le_mul_of_nonneg_left habs (by norm_num)
    _ = (2 * b) * q := (mul_assoc 2 b q).symm
    _ ≤ eta * q := mul_le_mul_of_nonneg_right hsmall hq

omit [I.Boundaryless] in
theorem ricciConnectionDifferenceQuadratic_path_pairing_le (g : SmoothRiemannianMetric I M)
    {eta : Real} (heta : 0 < eta) :
    ∃ delta0 : Real, 0 < delta0 ∧ delta0 < 1 / 2 ∧
      ∀ (W : SmoothCcTensor g 0 2)
        (_hWsymm : ∀ (x : M) (u v : TangentSpace I x),
          Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g W x u v =
            Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g W x v u)
        {delta s : Real}, 0 ≤ delta → delta ≤ delta0 →
        (hWbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g W) delta) →
        s ∈ Set.Icc (0 : Real) 1 →
        (-2 : Real) * Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 W.toFun
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
              (ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g
                (metricPerturbationPathFromZero (I := I) (M := M) g W hWbound s)) W).toFun ≤
          eta * ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W‖ ^ 2 := by
  classical
  obtain ⟨C0, hC00, hcoeff⟩ := ricciConnectionDifferenceQuadraticCoefficient_fiberNormSq_le (I := I) (M := M) g
  let d : Real := Module.finrank Real E
  let C : Real := d ^ 2 * C0
  let den : Real := 4 * (1 + eta) * (1 + C)
  let delta0 : Real := eta / den
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg d) hC00
  have hden : 0 < den := by
    dsimp only [den]
    exact mul_pos (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (le_of_lt heta)))
      (add_pos_of_pos_of_nonneg zero_lt_one hC)
  have hdelta0 : 0 < delta0 := by
    dsimp only [delta0]
    exact div_pos heta hden
  have hdelta0half : delta0 < 1 / 2 := by
    dsimp only [delta0]
    apply (div_lt_iff₀ hden).2
    dsimp only [den]
    nlinarith only [heta, hC, mul_nonneg (le_of_lt heta) hC]
  have htwoC : 2 * C ≤ den := by
    dsimp only [den]
    nlinarith only [heta, hC, mul_nonneg (le_of_lt heta) hC]
  have hbudget0 : 2 * C * delta0 ≤ eta := by
    dsimp only [delta0]
    rw [show 2 * C * (eta / den) = (2 * C * eta) / den by ring]
    apply (div_le_iff₀ hden).2
    calc
      2 * C * eta ≤ den * eta :=
        mul_le_mul_of_nonneg_right htwoC (le_of_lt heta)
      _ = eta * den := by rw [mul_comm]
  refine ⟨delta0, hdelta0, hdelta0half, ?_⟩
  intro W hWsymm delta s hdelta0' hdeltaCap hWbound hs
  let P : SmoothCcTensor g 0 2 := s • W
  let gm : SmoothRiemannianMetric I M :=
    metricPerturbationPathFromZero (I := I) (M := M) g W hWbound s
  let D : SmoothCcTensor g 0 3 :=
    CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W
  let F : SmoothCcTensor g 2 2 := ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gm
  let U : SmoothCcTensor g 0 2 :=
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 F W
  let mu := riemannianVolumeMeasure (I := I) (M := M) g
  have hdeltaHalf : delta ≤ 1 / 2 :=
    hdeltaCap.trans hdelta0half.le
  have hdeltaLt : delta < 1 :=
    lt_of_le_of_lt hdeltaHalf (by norm_num)
  have hsSmall : s ∈ metricPerturbationPathDomain (δ := delta) (δ' := 0) :=
    Icc_subset_metricPerturbationPathDomain hdeltaLt (by norm_num) hs
  have htie : ∀ (y : M) (u v : TangentSpace I y),
      gm.inner y u v = g.inner y u v +
        ccTensorBilinSymm (I := I) g P y u v := by
    intro y u v
    have hpath := metricPerturbationPath_inner_of_mem (I := I) (M := M)
      g W 0 hWbound (Intrinsic.MetricRealization.Reconstruction.gFibreOpBound_ccTensorBilinSymm_zero (I := I) (M := M) g)
      hsSmall y u v
    simpa only [gm, metricPerturbationPathFromZero, P, convexPerturbation, smul_zero,
      zero_add] using hpath
  have hsabs : |s| ≤ 1 := by
    rw [abs_of_nonneg hs.1]
    exact hs.2
  have hs2 : s ^ 2 ≤ 1 := by
    have hprod : 0 ≤ (1 - s) * (1 + s) :=
      mul_nonneg (sub_nonneg.mpr hs.2) (by linarith only [hs.1])
    nlinarith only [hprod]
  have hPraw := Intrinsic.MetricRealization.Reconstruction.gFibreOpBound_ccTensorBilinSymm_smul
    (I := I) (M := M) g s W hWbound
  have hrad : |s| * delta ≤ delta :=
    mul_le_of_le_one_left hdelta0' hsabs
  have hPbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) delta :=
    metricCauchySchwarzBound_ccTensorBilinSymm_mono (I := I) (M := M) g P hrad
      (by simpa only [P] using hPraw)
  have hgrad : ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 3 y
          ((CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 P).toSection y) ≤
        riemannianFiberNormSq (I := I) (M := M) g 0 3 y
          (D.toSection y) := by
    intro y
    rw [show CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 P = s • D from by
      simp only [P, D, iteratedCovGrad_smul]]
    rw [SmoothCcTensor.toSection_smul]
    change riemannianFiberNormSq (I := I) (M := M) g 0 3 y
        (s • D.toSection y) ≤
      riemannianFiberNormSq (I := I) (M := M) g 0 3 y (D.toSection y)
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_smul]
    exact mul_le_of_le_one_left
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 3 y _) hs2
  have hFraw := hcoeff gm P htie hdeltaHalf hdelta0' hPbound
  have hF : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 2 2 x
          (F.toSection x) ≤
        C0 ^ 2 *
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x
            (D.toSection x) ^ 2 := by
    intro x
    let qP : Real := riemannianFiberNormSq (I := I) (M := M) g 0 3 x
      ((CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 P).toSection x)
    let qD : Real := riemannianFiberNormSq (I := I) (M := M) g 0 3 x
      (D.toSection x)
    have hqP0 : 0 ≤ qP := riemannianFiberNormSq_nonneg
      (I := I) (M := M) g 0 3 x _
    have hqD0 : 0 ≤ qD := riemannianFiberNormSq_nonneg
      (I := I) (M := M) g 0 3 x _
    have hq : qP ≤ qD := by simpa only [qP, qD] using hgrad x
    have hq2 : qP ^ 2 ≤ qD ^ 2 := (sq_le_sq₀ hqP0 hqD0).2 hq
    calc
      _ ≤ C0 ^ 2 * qP ^ 2 := by
        simpa only [F, gm, qP] using hFraw x
      _ ≤ C0 ^ 2 * qD ^ 2 :=
        mul_le_mul_of_nonneg_left hq2 (sq_nonneg C0)
      _ = C0 ^ 2 *
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x
            (D.toSection x) ^ 2 := by rfl
  have hWfix : Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g W = W :=
    ccTensor02Symm_eq_self (I := I) (M := M) g W hWsymm
  have hWpt := riemannianFiberNormSq_ccTensor02Symm_zero_le_deTurckLieConnectionDifferenceDerivative
    (I := I) (M := M) g W hdelta0' hWbound
  rw [hWfix] at hWpt
  have hpt : ∀ x : M,
      |tensorInnerPointwise (I := I) (M := M) g 0 2 x
        (W.toFun x) (U.toFun x)| ≤
      C * delta ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          (D.toSection x) := by
    intro x
    have h := aa_pair_point (I := I) (M := M) g W F hC00
      hWpt hF x
    simpa only [U, D, C, d, mul_assoc] using h
  have hcross :=
    DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.integrable_inner_cross
      (I := I) (M := M) W U
  have hsqint := Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
    (I := I) (M := M) g 0 3 D
  have hrhsint : Integrable
      (fun x => C * delta ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          (D.toSection x)) mu := hsqint.const_mul (C * delta ^ 2)
  have habs :
      |Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 W.toFun U.toFun| ≤
        C * delta ^ 2 * ‖D‖ ^ 2 := by
    unfold Integration.L2.Pairing.tensorL2Inner
    calc
      |∫ x, tensorInnerPointwise (I := I) (M := M) g 0 2 x
          (W.toFun x) (U.toFun x) ∂mu| ≤
        ∫ x, |tensorInnerPointwise (I := I) (M := M) g 0 2 x
          (W.toFun x) (U.toFun x)| ∂mu := abs_integral_le_integral_abs
      _ ≤ ∫ x, C * delta ^ 2 *
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x
            (D.toSection x) ∂mu := integral_mono hcross.abs hrhsint hpt
      _ = C * delta ^ 2 * ∫ x,
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x
            (D.toSection x) ∂mu := by rw [integral_const_mul]
      _ = C * delta ^ 2 * ‖D‖ ^ 2 := by
        have hnorm :=
          Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
            (I := I) (M := M) g 0 3 D
        simpa only [SmoothCcTensor.norm_def] using
          congrArg (fun z : Real => C * delta ^ 2 * z) hnorm.symm
  have hdeltaOne : delta ≤ 1 :=
    hdeltaHalf.trans (by norm_num)
  have hdeltaSq : delta ^ 2 ≤ delta := by
    nlinarith only [mul_nonneg hdelta0' (sub_nonneg.mpr hdeltaOne)]
  have hsmall : 2 * C * delta ^ 2 ≤ eta := by
    calc
      2 * C * delta ^ 2 ≤ 2 * C * delta :=
        mul_le_mul_of_nonneg_left hdeltaSq (mul_nonneg (by norm_num) hC)
      _ ≤ 2 * C * delta0 :=
        mul_le_mul_of_nonneg_left hdeltaCap (mul_nonneg (by norm_num) hC)
      _ ≤ eta := hbudget0
  change (-2 : Real) * Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 W.toFun U.toFun ≤
    eta * ‖D‖ ^ 2
  exact aa_pairing_budget habs (by simpa only [mul_assoc] using hsmall) (sq_nonneg _)

end Spectral
end Analysis
end DifferentialGeometry

end
