module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.CovariantTensor.Lowering
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Spectrum.SobolevScaleSummability
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.Basic
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.EigenIdxPos
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.InnerProductSpace.Completion
import all Mathlib.Analysis.InnerProductSpace.Continuous
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Abel
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Analysis.Elliptic

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Spectral.Tensor.Variational.H1Compl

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

omit [BoundarylessManifold I M] in
theorem oneMinusConnLapSmooth_toL2_inner_eq_h1
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (hint : LoweringIntertwiner (I := I) (M := M) g s)
    (T v : SmoothCcTensor g 0 s) :
    ⟪((oneMinusConnLapSmooth (I := I) g 0 s T : SmoothCcTensor g 0 s) :
          Integration.L2.Hilbert.TensorL2 0 s g),
        (v : Integration.L2.Hilbert.TensorL2 0 s g)⟫_ℝ =
      ⟪smoothToTensorH1Compl (I := I) (M := M) g 0 s ⟨T⟩,
        smoothToTensorH1Compl (I := I) (M := M) g 0 s ⟨v⟩⟫_ℝ := by
  have h_rhs :
      ⟪smoothToTensorH1Compl (I := I) (M := M) g 0 s ⟨T⟩,
          smoothToTensorH1Compl (I := I) (M := M) g 0 s ⟨v⟩⟫_ℝ =
        ⟪(T : Integration.L2.Hilbert.TensorL2 0 s g), (v : Integration.L2.Hilbert.TensorL2 0 s g)⟫_ℝ +
          ∫ x, Tensor.Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g 0 s T v x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [Tensor.Variational.smoothToTensorH1Compl_apply, Tensor.Variational.smoothToTensorH1Compl_apply,
      UniformSpace.Completion.inner_coe, Tensor.Variational.SmoothCcTensorH1.inner_def,
      Tensor.Variational.tensorH1Inner_def]
    rw [show Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 s
            (⟨T⟩ : Tensor.Variational.SmoothCcTensorH1 g 0 s).toCcTensor.toFun
            (⟨v⟩ : Tensor.Variational.SmoothCcTensorH1 g 0 s).toCcTensor.toFun =
          ⟪(T : Integration.L2.Hilbert.TensorL2 0 s g), (v : Integration.L2.Hilbert.TensorL2 0 s g)⟫_ℝ by
        rw [UniformSpace.Completion.inner_coe]
        exact (SmoothCcTensor.inner_def _ _).symm]
  rw [h_rhs]
  have h_dir :
      ∫ x, Tensor.Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g 0 s T v x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 (s + 1)
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g 0 s T).toFun
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g 0 s v).toFun :=
    (tensorL2Inner_covGrad_eq_integral_tensorCovDerivPointwiseInner
      (I := I) (M := M) g 0 s T v).symm
  have h_green :
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 (s + 1)
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g 0 s T).toFun
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g 0 s v).toFun =
        - Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 s
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s T).toFun v.toFun :=
    tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawConnLap
      (I := I) (M := M) g s hint T v
  have h_lhs :
      ⟪((oneMinusConnLapSmooth (I := I) g 0 s T : SmoothCcTensor g 0 s) :
            Integration.L2.Hilbert.TensorL2 0 s g),
          (v : Integration.L2.Hilbert.TensorL2 0 s g)⟫_ℝ =
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 s
            (oneMinusConnLapSmooth (I := I) g 0 s T).toFun v.toFun := by
    rw [UniformSpace.Completion.inner_coe]
    exact SmoothCcTensor.inner_def _ _
  have h_l2_Tv :
      ⟪(T : Integration.L2.Hilbert.TensorL2 0 s g), (v : Integration.L2.Hilbert.TensorL2 0 s g)⟫_ℝ =
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 s T.toFun v.toFun := by
    rw [UniformSpace.Completion.inner_coe]
    exact SmoothCcTensor.inner_def _ _
  have h_split :
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 s
          (oneMinusConnLapSmooth (I := I) g 0 s T).toFun v.toFun =
        Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 s T.toFun v.toFun -
          Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 s
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s T).toFun v.toFun := by
    have h_coe :
        ⟪((oneMinusConnLapSmooth (I := I) g 0 s T : SmoothCcTensor g 0 s) :
              Integration.L2.Hilbert.TensorL2 0 s g),
            (v : Integration.L2.Hilbert.TensorL2 0 s g)⟫_ℝ =
          ⟪(T : Integration.L2.Hilbert.TensorL2 0 s g), (v : Integration.L2.Hilbert.TensorL2 0 s g)⟫_ℝ -
            ⟪((DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s T : SmoothCcTensor g 0 s) :
                Integration.L2.Hilbert.TensorL2 0 s g),
              (v : Integration.L2.Hilbert.TensorL2 0 s g)⟫_ℝ := by
      rw [show (oneMinusConnLapSmooth (I := I) g 0 s T : SmoothCcTensor g 0 s) =
            T - DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s T from rfl,
        UniformSpace.Completion.coe_sub, inner_sub_left]
    rw [← h_lhs, h_coe]
    rw [show ⟪(T : Integration.L2.Hilbert.TensorL2 0 s g), (v : Integration.L2.Hilbert.TensorL2 0 s g)⟫_ℝ =
          Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 s T.toFun v.toFun by
        rw [UniformSpace.Completion.inner_coe]; exact SmoothCcTensor.inner_def _ _]
    rw [show ⟪((DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s T : SmoothCcTensor g 0 s) :
            Integration.L2.Hilbert.TensorL2 0 s g), (v : Integration.L2.Hilbert.TensorL2 0 s g)⟫_ℝ =
          Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 s
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s T).toFun v.toFun by
        rw [UniformSpace.Completion.inner_coe]; exact SmoothCcTensor.inner_def _ _]
  rw [h_lhs, h_split, h_l2_Tv, h_dir, h_green]
  ring

omit [BoundarylessManifold I M] in
theorem inner_smoothToTensorH1Compl_eq_l2_oneMinusConnLap_of_green
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (hint : LoweringIntertwiner (I := I) (M := M) g s)
    (T : SmoothCcTensor g 0 s) (w : TensorH1Compl g 0 s) :
    ⟪smoothToTensorH1Compl (I := I) (M := M) g 0 s ⟨T⟩, w⟫_ℝ =
      ⟪((oneMinusConnLapSmooth (I := I) g 0 s T : SmoothCcTensor g 0 s) :
          Integration.L2.Hilbert.TensorL2 0 s g),
        TensorH1ComplToTensorL2 (I := I) (M := M) g 0 s w⟫_ℝ := by
  set A : TensorH1Compl g 0 s → ℝ :=
    fun w => ⟪smoothToTensorH1Compl (I := I) (M := M) g 0 s ⟨T⟩, w⟫_ℝ with hA
  set B : TensorH1Compl g 0 s → ℝ :=
    fun w => ⟪((oneMinusConnLapSmooth (I := I) g 0 s T : SmoothCcTensor g 0 s) :
          Integration.L2.Hilbert.TensorL2 0 s g),
        TensorH1ComplToTensorL2 (I := I) (M := M) g 0 s w⟫_ℝ with hB
  have hA_cont : Continuous A := by
    rw [hA]
    exact (innerSL ℝ
      (smoothToTensorH1Compl (I := I) (M := M) g 0 s ⟨T⟩)).continuous
  have hB_cont : Continuous B := by
    rw [hB]
    exact ((innerSL ℝ
        ((oneMinusConnLapSmooth (I := I) g 0 s T : SmoothCcTensor g 0 s) :
          Integration.L2.Hilbert.TensorL2 0 s g)).comp
      (TensorH1ComplToTensorL2 (I := I) (M := M) g 0 s)).continuous
  have h_eq_on :
      A ∘ ((↑) : Tensor.Variational.SmoothCcTensorH1 g 0 s → TensorH1Compl g 0 s) =
        B ∘ ((↑) : Tensor.Variational.SmoothCcTensorH1 g 0 s → TensorH1Compl g 0 s) := by
    funext V
    have hcoe : (V : TensorH1Compl g 0 s) =
        smoothToTensorH1Compl (I := I) (M := M) g 0 s V := rfl
    simp only [Function.comp_apply, hA, hB, hcoe]
    have hV : V = (⟨V.toCcTensor⟩ : Tensor.Variational.SmoothCcTensorH1 g 0 s) := by
      cases V; rfl
    rw [hV]
    rw [Tensor.Variational.TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe]
    rw [← oneMinusConnLapSmooth_toL2_inner_eq_h1
      (I := I) (M := M) g s hint T V.toCcTensor]
  have h_dense :
      DenseRange ((↑) : Tensor.Variational.SmoothCcTensorH1 g 0 s → TensorH1Compl g 0 s) :=
    UniformSpace.Completion.denseRange_coe
  have h_AB : A = B := h_dense.equalizer hA_cont hB_cont h_eq_on
  exact congr_fun h_AB w

omit [BoundarylessManifold I M] in
theorem TensorH1ComplToTensorL2_injective_of_green
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (hint : LoweringIntertwiner (I := I) (M := M) g s) :
    Function.Injective (TensorH1ComplToTensorL2 (I := I) (M := M) g 0 s) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  refine ext_inner_left ℝ ?_
  intro v
  rw [inner_zero_right]
  set A : TensorH1Compl g 0 s → ℝ := fun v => ⟪v, w⟫_ℝ with hA
  have hA_cont : Continuous A := by
    rw [hA]
    exact Continuous.inner continuous_id continuous_const
  have h_eq_on :
      A ∘ ((↑) : Tensor.Variational.SmoothCcTensorH1 g 0 s → TensorH1Compl g 0 s) =
        (fun _ : Tensor.Variational.SmoothCcTensorH1 g 0 s => (0 : ℝ)) := by
    funext V
    simp only [Function.comp_apply, hA]
    have hcoe : (V : TensorH1Compl g 0 s) =
        smoothToTensorH1Compl (I := I) (M := M) g 0 s V := rfl
    rw [hcoe]
    have hV : V = (⟨V.toCcTensor⟩ : Tensor.Variational.SmoothCcTensorH1 g 0 s) := by cases V; rfl
    rw [hV]
    rw [inner_smoothToTensorH1Compl_eq_l2_oneMinusConnLap_of_green
      (I := I) (M := M) g s hint V.toCcTensor w]
    rw [hw, inner_zero_right]
  have h_dense :
      DenseRange ((↑) : Tensor.Variational.SmoothCcTensorH1 g 0 s → TensorH1Compl g 0 s) :=
    UniformSpace.Completion.denseRange_coe
  have h_eq :
      A = (fun _ : TensorH1Compl g 0 s => (0 : ℝ)) :=
    h_dense.equalizer hA_cont continuous_const h_eq_on
  have := congr_fun h_eq v
  rw [hA] at this
  exact this

omit [BoundarylessManifold I M] in
theorem TensorH1ComplToTensorL2_injective_two
    (g : SmoothRiemannianMetric I M) :
    Function.Injective (TensorH1ComplToTensorL2 (I := I) (M := M) g 0 2) :=
  TensorH1ComplToTensorL2_injective_of_green (I := I) (M := M) g 2
    (loweringIntertwiner_two (I := I) (M := M) g)

omit [BoundarylessManifold I M] in
theorem TensorH1ComplToTensorL2_injective_three
    (g : SmoothRiemannianMetric I M) :
    Function.Injective (TensorH1ComplToTensorL2 (I := I) (M := M) g 0 3) :=
  TensorH1ComplToTensorL2_injective_of_green (I := I) (M := M) g 3
    (loweringIntertwiner_three (I := I) (M := M) g)

omit [BoundarylessManifold I M] in
theorem smoothEigen_h1_eq
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
      (I := I) (M := M) g 0 s) :
    smoothToTensorH1Compl (I := I) (M := M) g 0 s
        ⟨Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g 0 s i⟩ =
      (i.fst.val)⁻¹ •
        Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.eigenvectorResolvent (I := I) (M := M) g 0 s i := by
  apply TensorH1ComplToTensorL2_injective_of_green (I := I) (M := M) g s
    (loweringIntertwiner (I := I) (M := M) g s)
  rw [Tensor.Variational.TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe]
  change (Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g 0 s i :
        Integration.L2.Hilbert.TensorL2 0 s g) =
      TensorH1ComplToTensorL2 (I := I) (M := M) g 0 s
        ((i.fst.val)⁻¹ •
          Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.eigenvectorResolvent (I := I) (M := M) g 0 s i)
  rw [Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth_toL2 (I := I) (M := M) g 0 s i,
    map_smul]
  exact Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.eigenvector_eq_resolvent_smul (I := I) (M := M) g 0 s i

omit [BoundarylessManifold I M] in
theorem smoothToTensorH1Compl_eigenvectorSmooth_eq
    (g : SmoothRiemannianMetric I M)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
      (I := I) (M := M) g 0 2) :
    smoothToTensorH1Compl (I := I) (M := M) g 0 2
        ⟨Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g 0 2 i⟩ =
      (i.fst.val)⁻¹ •
        Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.eigenvectorResolvent (I := I) (M := M) g 0 2 i := by
  exact smoothEigen_h1_eq (I := I) (M := M) g 2 i

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem one_add_lambda_eq_inv_val
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
      (I := I) (M := M) g r s) :
    1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
        (I := I) (M := M) i = (i.fst.val)⁻¹ := by
  have hpos : 0 < i.fst.val := Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.tensorEigenIdx_val_pos (I := I) (M := M) i
  change 1 + Scalar.Spectrum.laplacianEigenvalueOf i.fst.val = (i.fst.val)⁻¹
  rw [Scalar.Spectrum.laplacianEigenvalueOf]
  field_simp
  ring

omit [BoundarylessManifold I M] in
theorem oneMinus_coeff
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (h_compact : IsCompactOperator (Tensor.Spectrum.tensorResolventL2 (I := I) (M := M) g 0 s))
    (T : SmoothCcTensor g 0 s)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
      (I := I) (M := M) g 0 s) :
    Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact
        (SmoothCcTensor.toL2 (oneMinusConnLapSmooth (I := I) g 0 s T)) i =
      (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
          (I := I) (M := M) i) *
        Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact
          (SmoothCcTensor.toL2 T) i := by
  classical
  have hb :
      Tensor.Spectrum.tensorResolventHilbertEigenbasisSigma (I := I) (M := M) h_compact i =
        (Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g 0 s i :
          Integration.L2.Hilbert.TensorL2 0 s g) := by
    rw [Tensor.Spectrum.tensorResolventHilbertEigenbasisSigma_apply,
      Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth_toL2 (I := I) (M := M) g 0 s i]
  rw [Tensor.SobolevScale.tensorL2Coeff_eq_inner, Tensor.SobolevScale.tensorL2Coeff_eq_inner, hb,
    SmoothCcTensor.toL2_apply, SmoothCcTensor.toL2_apply]
  rw [real_inner_comm
    ((oneMinusConnLapSmooth (I := I) g 0 s T : SmoothCcTensor g 0 s) :
      Integration.L2.Hilbert.TensorL2 0 s g)
    (Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g 0 s i : Integration.L2.Hilbert.TensorL2 0 s g),
    oneMinusConnLapSmooth_toL2_inner_eq_h1 (I := I) (M := M) g s
      (loweringIntertwiner (I := I) (M := M) g s) T
      (Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g 0 s i)]
  rw [smoothEigen_h1_eq (I := I) (M := M) g s i,
    inner_smul_right]
  rw [real_inner_comm
    (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.eigenvectorResolvent (I := I) (M := M) g 0 s i)
    (smoothToTensorH1Compl (I := I) (M := M) g 0 s ⟨T⟩),
    Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth_weak_eigen (I := I) (M := M) g 0 s i ⟨T⟩]
  rw [show ((⟨T⟩ : Tensor.Variational.SmoothCcTensorH1 g 0 s).toCcTensor : Integration.L2.Hilbert.TensorL2 0 s g) =
        (T : Integration.L2.Hilbert.TensorL2 0 s g) from rfl,
    real_inner_comm
      (Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g 0 s i : Integration.L2.Hilbert.TensorL2 0 s g)
      (T : Integration.L2.Hilbert.TensorL2 0 s g),
    one_add_lambda_eq_inv_val (I := I) (M := M) i]

omit [BoundarylessManifold I M] in
theorem rawLap_coeff
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (h_compact : IsCompactOperator (Tensor.Spectrum.tensorResolventL2 (I := I) (M := M) g 0 s))
    (T : SmoothCcTensor g 0 s)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
      (I := I) (M := M) g 0 s) :
    Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact
        (SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s T)) i =
      (- Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
          (I := I) (M := M) i) *
        Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact
          (SmoothCcTensor.toL2 T) i := by
  have h_split :
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s T =
        T - oneMinusConnLapSmooth (I := I) g 0 s T := by
    rw [show oneMinusConnLapSmooth (I := I) g 0 s T =
          T - DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 s T from rfl]
    abel
  rw [h_split, map_sub, Tensor.SobolevScale.tensorL2Coeff_eq_inner, inner_sub_right,
    ← Tensor.SobolevScale.tensorL2Coeff_eq_inner, ← Tensor.SobolevScale.tensorL2Coeff_eq_inner,
    oneMinus_coeff (I := I) (M := M) g s h_compact T i]
  ring

omit [BoundarylessManifold I M] in
theorem tensorL2Coeff_ofCompact_oneMinusConnLapSmooth
    (g : SmoothRiemannianMetric I M)
    (h_compact : IsCompactOperator (Tensor.Spectrum.tensorResolventL2 (I := I) (M := M) g 0 2))
    (T : SmoothCcTensor g 0 2)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
      (I := I) (M := M) g 0 2) :
    Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact
        (SmoothCcTensor.toL2 (oneMinusConnLapSmooth (I := I) g 0 2 T)) i =
      (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
          (I := I) (M := M) i) *
        Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact
          (SmoothCcTensor.toL2 T) i := by
  exact oneMinus_coeff (I := I) (M := M) g 2 h_compact T i

omit [BoundarylessManifold I M] in
theorem tensorL2Coeff_ofCompact_oneMinusConnLapSmoothIter
    (g : SmoothRiemannianMetric I M)
    (h_compact : IsCompactOperator (Tensor.Spectrum.tensorResolventL2 (I := I) (M := M) g 0 2))
    (T : SmoothCcTensor g 0 2)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
      (I := I) (M := M) g 0 2) (k : ℕ) :
    Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact
        (SmoothCcTensor.toL2 (oneMinusConnLapSmoothIter (I := I) g 0 2 k T)) i =
      (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda
          (I := I) (M := M) i) ^ k *
        Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact
          (SmoothCcTensor.toL2 T) i := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [oneMinusConnLapSmoothIter_succ,
        tensorL2Coeff_ofCompact_oneMinusConnLapSmooth
          (I := I) (M := M) g h_compact (oneMinusConnLapSmoothIter (I := I) g 0 2 k T) i,
        ih, pow_succ]
      ring

omit [BoundarylessManifold I M] in
theorem smoothCcTensor_tensorL2Coeff_weighted_summable
    (g : SmoothRiemannianMetric I M) (a : ℝ) (T : SmoothCcTensor g 0 2)
    (h_compact : IsCompactOperator (Tensor.Spectrum.tensorResolventL2 (I := I) (M := M) g 0 2)) :
    Summable (fun i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
        (I := I) (M := M) g 0 2 =>
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i a *
        (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact
          (SmoothCcTensor.toL2 T) i) ^ 2) := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_ge (a / 2)
  have hak : a ≤ (2 * k : ℕ) := by
    have : a / 2 ≤ (k : ℝ) := hk
    push_cast
    linarith
  apply summable_tensorSobolevWeight_of_even
    (I := I) (M := M)
    (fun i => Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact
      (SmoothCcTensor.toL2 T) i) hak
  have h_term :
      (fun i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
          (I := I) (M := M) g 0 2 =>
        Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (2 * k : ℕ) *
          (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact
            (SmoothCcTensor.toL2 T) i) ^ 2) =
        fun i => (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact
          (SmoothCcTensor.toL2
            (oneMinusConnLapSmoothIter (I := I) g 0 2 k T)) i) ^ 2 := by
    funext i
    rw [tensorL2Coeff_ofCompact_oneMinusConnLapSmoothIter
      (I := I) (M := M) g h_compact T i k]
    rw [mul_pow]
    congr 1
    unfold Tensor.SobolevScale.tensorSobolevWeight
    rw [Real.rpow_natCast, mul_comm 2 k, pow_mul, sq]
  rw [h_term]
  exact Tensor.SobolevScale.tensorL2Coeff_summable_sq (I := I) (M := M) h_compact
    (SmoothCcTensor.toL2 (oneMinusConnLapSmoothIter (I := I) g 0 2 k T))

omit [BoundarylessManifold I M] in
theorem smoothCcTensor_tensorL2Coeff_weighted_summable_even
    (g : SmoothRiemannianMetric I M) (k : ℕ) (T : SmoothCcTensor g 0 2)
    (h_compact : IsCompactOperator (Tensor.Spectrum.tensorResolventL2 (I := I) (M := M) g 0 2)) :
    Summable (fun i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
        (I := I) (M := M) g 0 2 =>
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i (2 * k : ℕ) *
        (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) h_compact
          (SmoothCcTensor.toL2 T) i) ^ 2) := by
  exact smoothCcTensor_tensorL2Coeff_weighted_summable
    (I := I) (M := M) g ((2 * k : ℕ) : ℝ) T h_compact

end Spectral
end Analysis
end DifferentialGeometry

end
