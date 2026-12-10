module

public import Mathlib.MeasureTheory.Function.L2Space
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.FaithfulH1Embedding
public import DifferentialGeometry.Geometry.Connection.Laplacian.RankZero
public import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Archimedean.Real.Hom
import all Mathlib.Algebra.Ring.Commute
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.InnerProductSpace.Completion
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.Finset.BooleanAlgebra
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.MeasureTheory.Function.L2Space
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
public import DifferentialGeometry.Geometry.TensorField.RankZero

@[expose] public section

open DifferentialGeometry.Geometry.Metric.PointwiseInner (lowerAllUpperIndices_apply separableFormAt
  separableFormAt_apply tensorInnerPointwise tensorInnerPointwise_0s_zero_arity)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Heat.Smoothing.Scalar



variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma real_inner_eq_mul' (a b : ℝ) : ⟪a, b⟫_ℝ = a * b := by
  change RCLike.re ⟪a, b⟫_ℝ = a * b
  have h := RCLike.inner_apply a b
  have hrw : RCLike.re ⟪a, b⟫_ℝ = RCLike.re (b * (starRingEnd ℝ) a) := congrArg RCLike.re h
  rw [hrw]
  simp
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem smoothToLp_inner_eq_integral_mul
    (g : SmoothRiemannianMetric I M) (f h : Regularity.SmoothScalar g) :
    ⟪smoothToLp (I := I) (M := M) g f, smoothToLp (I := I) (M := M) g h⟫_ℝ =
      ∫ x, f.toFun x * h.toFun x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (p := (2 : ℝ≥0∞))
      (μ := riemannianVolumeMeasure (I := I) (M := M) g) f.memLp_two,
    MemLp.coeFn_toLp (p := (2 : ℝ≥0∞))
      (μ := riemannianVolumeMeasure (I := I) (M := M) g) h.memLp_two] with x hx₁ hx₂
  rw [smoothToLp_apply, smoothToLp_apply]
  rw [hx₁, hx₂]
  exact real_inner_eq_mul' (f.toFun x) (h.toFun x)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] [CompactSpace M] in
private lemma tensorEval_zero_zero_scalar0
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 0) (x : M) :
    ((S.toFun x) (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E)
      (1 : ℝ))) Fin.elim0 =
      TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection x := by
  unfold TensorRSField.scalar0 TensorRSField.rs0
  simp only [SmoothCcTensor.toFun_apply, Tensor0SField.toScalarField]
  rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] [CompactSpace M] in
private lemma separableForm_zero_apply
    (g : SmoothRiemannianMetric I M) (x : M) (v : Fin 0 → E) (w : Fin 0 → E) :
    (separableFormAt (I := I) (M := M) g x 0) v w = 1 := by
  rw [separableFormAt_apply]
  simp

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] [CompactSpace M] in
private lemma tensorInnerPointwise_smooth_zero_zero
    (g : SmoothRiemannianMetric I M) (S T : SmoothCcTensor g 0 0) (x : M) :
    tensorInnerPointwise (I := I) (M := M) g 0 0 x (S.toFun x) (T.toFun x) =
      TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection x *
        TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) T.toSection x := by
  unfold tensorInnerPointwise
  rw [tensorInnerPointwise_0s_zero_arity]
  rw [lowerAllUpperIndices_apply]
  rw [lowerAllUpperIndices_apply]
  have hS : (separableFormAt (I := I) (M := M) g x 0
        (fun i : Fin 0 => (Fin.elim0 : Fin 0 → E) (Fin.castAdd 0 i))) =
      ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ) := by
    apply ContinuousMultilinearMap.ext
    intro w
    exact separableForm_zero_apply (I := I) (M := M) g x
      (fun i : Fin 0 => (Fin.elim0 : Fin 0 → E) (Fin.castAdd 0 i)) w
  rw [hS]
  change ((S.toFun x) (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E)
    (1 : ℝ))) Fin.elim0 *
      ((T.toFun x) (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E)
        (1 : ℝ))) Fin.elim0 =
    TensorRSField.scalar0 S.toSection x * TensorRSField.scalar0 T.toSection x
  rw [tensorEval_zero_zero_scalar0 (I := I) (M := M) g S x]
  rw [tensorEval_zero_zero_scalar0 (I := I) (M := M) g T x]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M] in
theorem tensorL2Inner_zero_zero_eq_integral_scalar0_mul
    (g : SmoothRiemannianMetric I M) (S T : SmoothCcTensor g 0 0) :
    Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 0 S.toFun T.toFun =
      ∫ x,
        TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection x *
          TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) T.toSection x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  unfold Integration.L2.Pairing.tensorL2Inner
  apply integral_congr_ae
  filter_upwards with x
  exact tensorInnerPointwise_smooth_zero_zero (I := I) (M := M) g S T x

abbrev ScalarTensorEigenIdx (g : SmoothRiemannianMetric I M) :=
  Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 0

theorem eigenvectorSmooth_scalar_eq_basis
    (g : SmoothRiemannianMetric I M) (j : ScalarTensorEigenIdx g) :
    (eigenvectorSmooth g 0 0 j : Integration.L2.Hilbert.TensorL2 0 0 g) =
      Tensor.Spectrum.tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0) j := by
  calc
    (eigenvectorSmooth g 0 0 j : Integration.L2.Hilbert.TensorL2 0 0 g)
        = Tensor.Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0) j :=
      eigenvectorSmooth_toL2 (I := I) (M := M) g 0 0 j
    _ = Tensor.Spectrum.tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0) j :=
      (Tensor.Spectrum.tensorResolventHilbertEigenbasisSigma_apply (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0) j).symm

theorem tensorL2Coeff_eigenvectorSmooth_scalar
    (g : SmoothRiemannianMetric I M) [DecidableEq (ScalarTensorEigenIdx g)]
    (i j : ScalarTensorEigenIdx g) :
    Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0)
        ((eigenvectorSmooth g 0 0 j : Integration.L2.Hilbert.TensorL2 0 0 g)) i =
      (if i = j then (1 : ℝ) else 0) := by
  classical
  set hc := tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0 with hc_def
  set b := Tensor.Spectrum.tensorResolventHilbertEigenbasisSigma (I := I) (M := M) hc with hb_def
  change (b.repr (eigenvectorSmooth g 0 0 j : Integration.L2.Hilbert.TensorL2 0 0 g) i) =
    if i = j then (1 : ℝ) else 0
  have hbj : (eigenvectorSmooth g 0 0 j : Integration.L2.Hilbert.TensorL2 0 0 g) = b j := by
    calc
      (eigenvectorSmooth g 0 0 j : Integration.L2.Hilbert.TensorL2 0 0 g)
          = Tensor.Spectrum.tensorResolventEigenbasisVec (I := I) (M := M) hc j :=
        eigenvectorSmooth_toL2 (I := I) (M := M) g 0 0 j
      _ = b j := by
        rw [hb_def]
        exact (Tensor.Spectrum.tensorResolventHilbertEigenbasisSigma_apply (I := I) (M := M) hc j).symm
  rw [hbj]
  rw [HilbertBasis.repr_apply_apply]
  rw [real_inner_comm]
  have horth := orthonormal_iff_ite.mp b.orthonormal
  by_cases hji : j = i
  · subst hji
    rw [ite_eq_left rfl]
    simpa using horth j j
  · have hne : i ≠ j := fun hij => hji hij.symm
    rw [ite_eq_right hne]
    exact Orthonormal.inner_eq_zero b.orthonormal hji

theorem rawTensorConnLap_scalarEigenvector_eq
    (g : SmoothRiemannianMetric I M) (i : ScalarTensorEigenIdx g) :
    SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth g 0 0 (eigenvectorSmooth g 0 0 i)) =
      (- Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) •
        SmoothCcTensor.toL2 (eigenvectorSmooth g 0 0 i) := by
  classical
  set hc := tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0 with hc_def
  set b := Tensor.Spectrum.tensorResolventHilbertEigenbasisSigma (I := I) (M := M) hc with hb_def
  apply b.repr.injective
  ext j
  change Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) hc
      (SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth g 0 0 (eigenvectorSmooth g 0 0 i))) j =
    Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) hc
      ((- Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) •
        SmoothCcTensor.toL2 (eigenvectorSmooth g 0 0 i)) j
  rw [rawLap_coeff (I := I) (M := M) g 0 hc (eigenvectorSmooth g 0 0 i) j]
  rw [Tensor.SobolevScale.tensorL2Coeff_smul (I := I) (M := M) hc
    (- Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i)
    (SmoothCcTensor.toL2 (eigenvectorSmooth g 0 0 i)) j]
  let _ : DecidableEq (ScalarTensorEigenIdx g) := Classical.decEq _
  have hcoeff := tensorL2Coeff_eigenvectorSmooth_scalar (I := I) (M := M) g j i
  rw [← SmoothCcTensor.toL2_apply] at hcoeff
  rw [hcoeff]
  by_cases hji : j = i
  · subst hji
    simp
  · simp [hji]

omit [I.Boundaryless] [SigmaCompactSpace M] [CompactSpace M] in
private lemma rawLapSection_eq_toRS0 (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 0) (x : M) :
    rawTensorConnLap g 0 0 (fun y : M => S.toSection y) x =
      ((DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x).symm (laplacian (leviCivitaConnection g) g
        (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection) x)).toTensorRSSpace := by
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection) :=
    TensorRSField.scalar0_smooth (n := (∞ : WithTop ℕ∞)) S.toSection
  have hraw := rawLap_scalar (I := I) (M := M) g hf x
  have hlift := TensorRSField.lift_scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection
  rw [hlift] at hraw
  exact hraw

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M] in
private lemma laplacian_scalar0_smooth (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 0) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (laplacian (I := I) (leviCivitaConnection (I := I) g) g
      (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection)) := by
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection) :=
    TensorRSField.scalar0_smooth (n := (∞ : WithTop ℕ∞)) S.toSection
  refine (Δ_g_contMDiff (I := I) g ⟨_, hf⟩).congr ?_
  intro x
  exact laplacian_levi_eq (I := I) g hf x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] [CompactSpace M] in
private lemma tensor0Iso_fromScalarField
    (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (y : M) :
    DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M y (Tensor0SField.fromScalarField ∞ f hf y) = f y := by
  unfold Tensor0SField.fromScalarField DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso
  change (continuousMultilinearCurryFin0 ℝ E ℝ)
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (ContinuousMultilinearMap.constOfIsEmpty ℝ
        (fun _ : Fin 0 => TangentSpace I y) (f y))) = f y
  rfl

omit [SigmaCompactSpace M] [CompactSpace M] in
theorem scalar0_rawLap_eq_scalarLap
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 0) (x : M) :
    TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞))
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth g 0 0 S).toSection x =
      laplacian (I := I) (leviCivitaConnection (I := I) g) g
        (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection) x := by
  change Tensor0SField.toScalarField ∞ (TensorRSField.rs0 (n := (∞ : WithTop ℕ∞))
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth g 0 0 S).toSection) x =
    laplacian (I := I) (leviCivitaConnection (I := I) g) g
      (Tensor0SField.toScalarField ∞ (TensorRSField.rs0 (n := (∞ : WithTop ℕ∞)) S.toSection)) x
  have hpt : (TensorRSField.rs0 (n := (∞ : WithTop ℕ∞))
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth g 0 0 S).toSection) x =
      Tensor0SField.fromScalarField ∞
        (laplacian (I := I) (leviCivitaConnection (I := I) g) g
          (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection))
        (laplacian_scalar0_smooth (I := I) (M := M) g S) x := by
    rw [TensorRSField.rs0_apply]
    rw [DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth_toSection_apply]
    rw [rawLapSection_eq_toRS0 (I := I) (M := M) g S x]
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toRS0_apply]
    have hone : (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x)
        (Tensor0SField.one0 (n := (∞ : WithTop ℕ∞))
          (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) x) = 1 := by
      change DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Tensor0SField.one0 (n := (∞ : WithTop ℕ∞))
        (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) x) Fin.elim0 = 1
      exact Tensor0SField.one0_apply (𝕜 := ℝ) (E := E) (H := H)
        (I := I) (M := M) (∞ : WithTop ℕ∞) x Fin.elim0
    rw [hone, one_smul]
    symm
    apply (DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact tensor0Iso_fromScalarField
      (laplacian (I := I) (leviCivitaConnection (I := I) g) g
        (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection))
      (laplacian_scalar0_smooth (I := I) (M := M) g S) x
  rw [show Tensor0SField.toScalarField ∞ (TensorRSField.rs0 (n := (∞ : WithTop ℕ∞))
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth g 0 0 S).toSection) x =
      Tensor0SField.toScalarField ∞ (Tensor0SField.fromScalarField ∞
        (laplacian (I := I) (leviCivitaConnection (I := I) g) g
          (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection))
        (laplacian_scalar0_smooth (I := I) (M := M) g S)) x by
    unfold Tensor0SField.toScalarField
    rw [hpt]]
  rw [Tensor0SField.toScalarField_fromScalarField]
  rfl

theorem laplacian_scalarEigenvector_eq
    (g : SmoothRiemannianMetric I M) (i : ScalarTensorEigenIdx g) (x : M) :
    laplacian (I := I) (leviCivitaConnection (I := I) g) g
        (TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞))
          (eigenvectorSmooth g 0 0 i).toSection) x =
      - Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i *
        TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞))
          (eigenvectorSmooth g 0 0 i).toSection x := by
  rw [← scalar0_rawLap_eq_scalarLap g (eigenvectorSmooth g 0 0 i) x]
  have hcc : DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth g 0 0 (eigenvectorSmooth g 0 0 i) =
      (- Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) •
        eigenvectorSmooth g 0 0 i := by
    exact Integration.L2.SmoothSections.SmoothCcTensor.smoothCcTensor_eq_of_toL2_eq
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth g 0 0 (eigenvectorSmooth g 0 0 i))
      ((- Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) • eigenvectorSmooth g 0 0 i)
      (by
        rw [map_smul]
        exact rawTensorConnLap_scalarEigenvector_eq (I := I) (M := M) g i)
  calc
    TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞))
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth g 0 0 (eigenvectorSmooth g 0 0 i)).toSection x
        = TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞))
            ((- Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) •
              eigenvectorSmooth g 0 0 i).toSection x := by
          rw [hcc]
    _ = - Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i *
        TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞))
          (eigenvectorSmooth g 0 0 i).toSection x := by
          simp



end DifferentialGeometry.Analysis.Heat.Smoothing.Scalar

end
