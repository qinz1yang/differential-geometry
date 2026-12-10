module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.FaithfulH1Embedding
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.InnerProductSpace.Completion
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Abel
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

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

variable (g : SmoothRiemannianMetric I M)

abbrev eigenSmooth
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
      SmoothCcTensor g 0 2 :=
  Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth (I := I) (M := M) g 0 2 i

def finiteEigenCombo
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ) :
      SmoothCcTensor g 0 2 :=
  ∑ i ∈ F, c i • eigenSmooth (I := I) (M := M) g i

omit [BoundarylessManifold I M] in
lemma finiteEigenCombo_eq
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ) :
    finiteEigenCombo (I := I) (M := M) g F c =
      ∑ i ∈ F, c i • eigenSmooth (I := I) (M := M) g i := rfl

omit [BoundarylessManifold I M] in
theorem finiteEigenCombo_contMDiff
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E)) ∞
      (fun x : M =>
        TotalSpace.mk' (TensorRSModel 0 2 ℝ E) x
          ((finiteEigenCombo (I := I) (M := M) g F c).toSection x)) :=
  (finiteEigenCombo (I := I) (M := M) g F c).toSection.contMDiff

omit [BoundarylessManifold I M] in
lemma hCompact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g 0 2) :=
  tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2

omit [BoundarylessManifold I M] in
theorem finiteEigenCombo_toL2
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ) :
    (finiteEigenCombo (I := I) (M := M) g F c : Integration.L2.Hilbert.TensorL2 0 2 g) =
      ∑ i ∈ F, c i •
        tensorResolventEigenbasisVec (I := I) (M := M)
          (hCompact (I := I) (M := M) g) i := by
  rw [← SmoothCcTensor.toL2_apply, finiteEigenCombo_eq, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, SmoothCcTensor.toL2_apply,
    Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth_toL2 (I := I) (M := M) g 0 2 i]

open scoped Classical in
omit [BoundarylessManifold I M] in
theorem tensorL2Coeff_ofCompact_eigenSmooth
    (i j : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
    Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g)
        ((eigenSmooth (I := I) (M := M) g j : Integration.L2.Hilbert.TensorL2 0 2 g)) i =
      (if i = j then (1 : ℝ) else 0) := by
  classical
  set b := tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
    (hCompact (I := I) (M := M) g) with hb_def
  have hbj : (eigenSmooth (I := I) (M := M) g j : Integration.L2.Hilbert.TensorL2 0 2 g) = b j := by
    rw [hb_def, tensorResolventHilbertEigenbasisSigma_apply
      (I := I) (M := M) (hCompact (I := I) (M := M) g) j,
      Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth_toL2 (I := I) (M := M) g 0 2 j]
  rw [Tensor.SobolevScale.tensorL2Coeff_eq_inner, hbj]
  have horth := b.orthonormal
  rw [orthonormal_iff_ite] at horth
  exact horth i j

open scoped Classical in
omit [BoundarylessManifold I M] in
theorem finiteEigenCombo_tensorL2Coeff
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
    Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g)
        ((finiteEigenCombo (I := I) (M := M) g F c : Integration.L2.Hilbert.TensorL2 0 2 g)) i =
      (if i ∈ F then c i else 0) := by
  rw [Tensor.SobolevScale.tensorL2Coeff_eq_inner, finiteEigenCombo_toL2]
  simpa only [tensorResolventHilbertEigenbasisSigma_apply] using
    HilbertBasis.inner_finite_sum
      (tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
        (hCompact (I := I) (M := M) g)) F c i

omit [BoundarylessManifold I M] in
theorem finiteEigenCombo_weakSolution
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ)
    (v : SmoothCcTensor g 0 2) :
    ∫ x, Tensor.Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g 0 2
        (finiteEigenCombo (I := I) (M := M) g F c) v x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2
        (- DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2
            (finiteEigenCombo (I := I) (M := M) g F c)).toFun v.toFun := by
  set u : SmoothCcTensor g 0 2 := finiteEigenCombo (I := I) (M := M) g F c with hu
  rw [(tensorL2Inner_covGrad_eq_integral_tensorCovDerivPointwiseInner
        (I := I) (M := M) g 0 2 u v).symm]
  rw [green_first_covGrad_l2Inner_eq_neg_rawTensorConnLap_of_closed
    (I := I) (M := M) g u v]
  rw [show (- DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 u).toFun =
        (-1 : ℝ) • (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 u).toFun by
      funext x
      rw [Pi.smul_apply, SmoothCcTensor.toFun_apply, SmoothCcTensor.toFun_apply,
        SmoothCcTensor.toSection_neg, ContMDiffSection.coe_neg, Pi.neg_apply,
        TensorRSSpace.toModel_neg, neg_one_smul]]
  rw [Integration.L2.Pairing.tensorL2Inner_smul_left]
  ring

omit [BoundarylessManifold I M] in
theorem rawConnLapSmooth_tensorL2Coeff
    (T : SmoothCcTensor g 0 2)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
    Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g)
        (SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T)) i =
      (- Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) *
        Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g)
          (SmoothCcTensor.toL2 T) i := by
  have h_split :
      DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T =
        T - oneMinusConnLapSmooth (I := I) g 0 2 T := by
    rw [show oneMinusConnLapSmooth (I := I) g 0 2 T =
          T - DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 T from rfl]
    abel
  rw [h_split, map_sub, Tensor.SobolevScale.tensorL2Coeff_eq_inner, inner_sub_right,
    ← Tensor.SobolevScale.tensorL2Coeff_eq_inner, ← Tensor.SobolevScale.tensorL2Coeff_eq_inner,
    tensorL2Coeff_ofCompact_oneMinusConnLapSmooth
      (I := I) (M := M) g (hCompact (I := I) (M := M) g) T i]
  ring

omit [BoundarylessManifold I M] in
theorem rawConnLapIter_tensorL2Coeff
    (T : SmoothCcTensor g 0 2)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) (j : ℕ) :
    Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g)
        (SmoothCcTensor.toL2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 j T)) i =
      (- Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ j *
        Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g)
          (SmoothCcTensor.toL2 T) i := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter_succ,
        rawConnLapSmooth_tensorL2Coeff (I := I) (M := M) g
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 j T) i, ih, pow_succ]
      ring

open scoped Classical in
omit [BoundarylessManifold I M] in
private lemma finiteEigenCombo_iterRawConnLap_tensorL2Coeff
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ) (j : ℕ)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
    Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g)
        (SmoothCcTensor.toL2
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 j
            (finiteEigenCombo (I := I) (M := M) g F c))) i =
      (if i ∈ F then (- Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ j * c i
        else 0) := by
  rw [rawConnLapIter_tensorL2Coeff (I := I) (M := M) g
    (finiteEigenCombo (I := I) (M := M) g F c) i j,
    show SmoothCcTensor.toL2 (finiteEigenCombo (I := I) (M := M) g F c) =
        (finiteEigenCombo (I := I) (M := M) g F c : Integration.L2.Hilbert.TensorL2 0 2 g) from
      SmoothCcTensor.toL2_apply _,
    finiteEigenCombo_tensorL2Coeff (I := I) (M := M) g F c i]
  by_cases h : i ∈ F <;> simp [h]

omit [BoundarylessManifold I M] in
theorem finiteEigenCombo_iteratedRawConnectionLaplacian_l2NormSq_eq_sum
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ) (j : ℕ) :
    ‖SmoothCcTensor.toL2
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 j
          (finiteEigenCombo (I := I) (M := M) g F c))‖ ^ 2 =
      ∑ i ∈ F,
        (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) * (c i) ^ 2 := by
  classical
  rw [← tensorParseval_l2Coeff_ofCompact_sq (I := I) (M := M)
    (hCompact (I := I) (M := M) g)]
  rw [tsum_eq_sum (s := F) (f := fun i =>
      (Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g)
        (SmoothCcTensor.toL2
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapIter (I := I) g 0 2 j
            (finiteEigenCombo (I := I) (M := M) g F c))) i) ^ 2) ?_]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [finiteEigenCombo_iterRawConnLap_tensorL2Coeff (I := I) (M := M) g F c j i,
      ite_eq_left hi, mul_pow, ← pow_mul, mul_comm j 2]
    rw [(even_two_mul j).neg_pow (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i)]
  · intro b hb
    simp only [finiteEigenCombo_iterRawConnLap_tensorL2Coeff
      (I := I) (M := M) g F c j b]
    rw [ite_eq_right hb]
    ring

theorem finiteEigenCombo_l2NormSq
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ) :
    ‖(finiteEigenCombo (I := I) (M := M) g F c : Integration.L2.Hilbert.TensorL2 0 2 g)‖ ^ 2 =
      ∑ i ∈ F, (c i) ^ 2 := by
  have hbd : BoundarylessManifold I M := ‹BoundarylessManifold I M›
  rw [finiteEigenCombo_toL2 (I := I) (M := M) g F c]
  simpa only [tensorResolventHilbertEigenbasisSigma_apply] using
    norm_sq_finite_eigenCombination
      (tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
        (hCompact (I := I) (M := M) g)) F c

open scoped Classical in
def finiteEigenComboHs
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ) (σ : ℝ) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ where
  coeff i := if i ∈ F then c i else 0
  weighted_summable := by
    classical
    refine summable_of_ne_finset_zero (s := F) ?_
    intro i hiF
    rw [ite_eq_right hiF]
    ring

open scoped Classical in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma finiteEigenComboHs_coeff
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ) (σ : ℝ)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
    (finiteEigenComboHs (I := I) (M := M) g F c σ).coeff i =
      (if i ∈ F then c i else 0) := by
  let _ : I.Boundaryless := inferInstance
  rfl

omit [BoundarylessManifold I M] in
lemma finiteEigenComboHs_coeff_eq
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ) (σ : ℝ)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
    (finiteEigenComboHs (I := I) (M := M) g F c σ).coeff i =
      Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g)
        ((finiteEigenCombo (I := I) (M := M) g F c : Integration.L2.Hilbert.TensorL2 0 2 g)) i := by
  rw [finiteEigenCombo_tensorL2Coeff (I := I) (M := M) g F c i]
  rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem finiteEigenCombo_spectral_normSq
    (F : Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2))
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ) (σ : ℝ) :
    ‖finiteEigenComboHs (I := I) (M := M) g F c σ‖ ^ 2 =
      ∑ i ∈ F,
        (1 + Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i) ^ σ * (c i) ^ 2 := by
  classical
  rw [Tensor.SobolevScale.TensorHs.norm_sq_eq_tsum (I := I) (M := M)]
  rw [tsum_eq_sum (s := F) (f := fun i =>
      Tensor.SobolevScale.tensorSobolevWeight (I := I) (M := M) i σ *
        ((finiteEigenComboHs (I := I) (M := M) g F c σ).coeff i) ^ 2) ?_]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [finiteEigenComboHs_coeff, ite_eq_left hi]
    unfold Tensor.SobolevScale.tensorSobolevWeight
    rfl
  · intro b hb
    simp only [finiteEigenComboHs_coeff]
    rw [ite_eq_right hb]
    ring

end Spectral
end Analysis
end DifferentialGeometry

end
